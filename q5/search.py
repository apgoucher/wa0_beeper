"""Bounded SAT search for the 24-state binary machine in README.md. Outputs DIMACS CNF."""

import argparse
from itertools import combinations, product
from pathlib import Path
import sys

# Each instruction specifies write, direction and destination. A question
# mark leaves one field for the solver. Keep this order for reproducible
# variable numbering, then sort the rows alphabetically when decoding.
TEMPLATE = {
    "A": ("???", "???"),
    "B": ("1LB", "1LD"),
    "C": ("0R-", "1LI"),
    "D": ("1LD", "0LN"),
    "E": ("?RA", "1RE"),
    "F": ("???", "1RP"),
    "G": ("0RG", "0RQ"),
    "H": ("0RH", "1RQ"),
    "I": ("???", "???"),
    "J": ("1LM", "1LJ"),
    "K": ("1LF", "1RK"),
    "L": ("0LD", "???"),
    "M": ("?LT", "?LT"),
    "N": ("0LJ", "1LN"),
    "O": ("0RW", "0RE"),
    "P": ("1LL", "0RP"),
    "Q": ("?RC", "1LU"),
    "R": ("1RG", "1RH"),
    "S": ("0RK", "1RS"),
    "T": ("0R?", "0R?"),
    "U": ("0LU", "0LR"),
    "W": ("0LB", "0RO"),
    "X": ("???", "???"),
    "V": ("???", "???"),
}


class Formula:
    def __init__(self):
        self.count = 0
        self.true = self.new()
        self.clauses = [(self.true,)]

    def new(self):
        self.count += 1
        return self.count

    def add(self, *lits):
        if self.true not in lits:
            self.clauses.append(tuple(x for x in lits if x != -self.true))

    def exactly_one(self, choices):
        values = {key: self.new() for key in choices}
        self.add(*values.values())
        for x, y in combinations(values.values(), 2):
            self.add(-x, -y)
        return values

    def equal_if(self, a, b, *conditions):
        guard = [-c for c in conditions]
        self.add(*guard, -a, b)
        self.add(*guard, a, -b)

    def write(self, f):
        print("p cnf", self.count, len(self.clauses), file=f)
        for clause in self.clauses:
            print(*clause, 0, file=f)


def lit(var, value):
    return var if int(value) else -var


def windows(extra):
    """Yield start state, head, tape, allowed exits, step bound. Positions start at 0."""
    yield "E", 0, "011", [("Q", 3, "111")], 3 + extra
    yield "E", 0, "00", [("K", 0, "01")], 4 + extra
    yield "F", 0, "0110", [("K", i, "1111") for i in range(5)], 5 + extra
    yield "F", 0, "01011", [("K", 4, "11110"), ("P", 4, "11111")], 6 + extra
    # Q after counting 1, 2, 3 or 4 cells of the new operand.
    yield "F", 1, "10111", [("Q", 2, "11111"), ("Q", 3, "10111"),
                            ("Q", 4, "11001"), ("Q", 5, "10001")], 10 + extra
    # The seed sees arbitrary old cells. Subsequent extensions have one
    # clean cell left over from the preceding extension.
    for x, y, b in product("01", repeat=3):
        if b == "1" and y == "1":
            continue
        out = "001" + b
        goals = [("S", 2, out), ("S", 3, out), ("K" if b == "0" else "S", 4, out)]
        yield "J", 2, x+y+"0"+b, goals, 6 + extra


class Search(Formula):
    def __init__(self, extra):
        super().__init__()
        self.states = tuple(TEMPLATE)
        self.template = {(s, b): code for s, row in TEMPLATE.items() for b, code in enumerate(row)}
        self.windows = tuple(windows(extra))
        self.edges = {}
        for key, (write, move, target) in self.template.items():
            if target == "-":
                continue
            w, d, nxt = self.new(), self.new(), self.exactly_one(self.states)
            self.edges[key] = w, d, nxt
            if write != "?":
                self.add(lit(w, write))
            if move != "?":
                self.add(lit(d, move == "R"))
            if target != "?":
                self.add(nxt[target])
        # Either value can be written on the separator. I must restore it.
        separator = self.edges['Q', 0][0]
        for b in (0, 1):
            w, d, nxt = self.edges['I', b]
            for requirement in [-w, -d, nxt['W']]:
                self.add(-lit(separator, b), requirement)
        for window in self.windows:
            self.path(*window)

    def path(self, start, pos, word, goals, limit):
        # Include both outside positions, so arriving just beyond the window
        # is permitted exactly when that step matches a goal.
        cells = range(len(word))
        positions = range(-1, len(word)+1)
        tape = [lit(self.true, b) for b in word]
        head = {i: lit(self.true, i == pos) for i in positions}
        state = {s: lit(self.true, s == start) for s in self.states}
        successes = []
        for t in range(limit+1):
            for s, h, final in goals:
                if abs(h-pos) > t or (h-pos-t) % 2:
                    continue
                ok = self.new()
                self.add(-ok, state[s])
                self.add(-ok, head[h])
                for x, b in zip(tape, final, strict=True):
                    self.add(-ok, lit(x, b))
                successes.append(ok)
            if t == limit:
                break
            self.add(*successes, *(head[i] for i in cells))
            read, write, right = self.new(), self.new(), self.new()
            nxt = self.exactly_one(self.states)
            for i in cells:
                self.equal_if(read, tape[i], head[i])
            for s, b in self.template:
                guard = [state[s], lit(read, b)]
                if (s, b) not in self.edges:
                    self.add(*successes, -guard[0], -guard[1])
                    continue
                w, d, dest = self.edges[s, b]
                self.equal_if(write, w, *guard)
                self.equal_if(right, d, *guard)
                for j in self.states:
                    self.equal_if(nxt[j], dest[j], *guard)
            moved = {i: self.new() for i in positions}
            updated = [self.new() for _ in cells]
            for i in cells:
                self.equal_if(updated[i], tape[i], -head[i])
                self.equal_if(updated[i], write, head[i])
            for i in positions:
                self.equal_if(moved[i], head.get(i-1, -self.true), right)
                self.equal_if(moved[i], head.get(i+1, -self.true), -right)
            tape, head, state = updated, moved, nxt
        self.add(*successes)

    def decode(self, model):
        values = {int(x) for line in model.splitlines() if line.startswith("v ")
                  for x in line.split()[1:] if int(x) > 0}
        if not all(any((abs(x) in values) == (x > 0) for x in c) for c in self.clauses):
            raise ValueError("Expected a satisfying DIMACS model for these options")
        codes = self.template.copy()
        for key, (w, d, nxt) in self.edges.items():
            dest, = [s for s, v in nxt.items() if v in values]
            codes[key] = str(int(w in values)) + ("R" if d in values else "L") + dest
        for window in self.windows:
            replay(codes, *window)
        for s in sorted(self.states):
            print(s, codes[s, 0], codes[s, 1])


def replay(codes, state, head, word, goals, limit):
    for t in range(limit+1):
        if (state, head, word) in goals:
            return
        if t == limit or not 0 <= head < len(word) or state == "-":
            raise AssertionError((state, head, word))
        w, d, state = codes[state, int(word[head])]
        word = word[:head] + w + word[head+1:]
        head += 1 if d == "R" else -1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extra", type=int, default=2, help="additional steps per window")
    parser.add_argument("--decode", type=Path, help="check and print a SAT solver's model")
    args = parser.parse_args()
    if args.extra < 0:
        parser.error("negative step allowance")
    search = Search(args.extra)
    if args.decode:
        search.decode(args.decode.read_text())
    else:
        search.write(sys.stdout)


if __name__ == "__main__":
    main()
