"""Independent bounded checks of the 24-state machine. Requires Python 3.10+."""

from itertools import product
from pathlib import Path
import re
from string import ascii_uppercase


def read_machine():
    table = {}
    for line in Path(__file__).with_name("transitions.txt").read_text().splitlines():
        state, *codes = line.split()
        assert state not in table and len(codes) == 2
        table[state] = []
        for code in codes:
            bit, move, dest = re.fullmatch(r"([01])([LR])([A-X-])", code).groups()
            table[state].append((int(bit), 1 if move == "R" else -1, dest))
    assert set(table) == set(ascii_uppercase[:24])
    assert all(dest == "-" or dest in table for pair in table.values() for _, _, dest in pair)
    assert [(s, b) for s in table for b in (0, 1) if table[s][b][2] == "-"] == [("C", 0)]
    return table


def runs(*sizes, start=0):
    ones = set()
    for size in sizes:
        assert size >= 0
        ones.update(range(start, start + size))
        start += size + 1
    return ones


class Machine:
    table = read_machine()

    def __init__(self, state="E", head=0, ones=()):
        self.state, self.head, self.ones = state, head, set(ones)
        self.steps = 0

    def step(self):
        bit, direction, self.state = self.table[self.state][self.head in self.ones]
        if bit:
            self.ones.add(self.head)
        else:
            self.ones.discard(self.head)
        self.head += direction
        self.steps += 1

    def until(self, state, head=None, limit=1_000_000):
        stop = self.steps + limit
        while self.state != state or (head is not None and self.head != head):
            assert self.steps < stop and self.state != "-", (self.state, self.head, self.steps)
            self.step()

    def live(self, start):
        """Compare from two cells before the active data through the whole suffix."""
        return {i for i in self.ones if i >= start-2}

    def at_f(self, a, m, *tail):
        start = self.head-a
        return self.state == "F" and self.live(start) == runs(a, m, *tail, start=start)


def forward(w):
    """Direct successor recurrence with positive representatives and zero column at index 0."""
    rows = {w: [w, *range(1, w)]}
    for a in range(w-1, 0, -1):
        row = [w, a+1]
        while len(row) < w:
            row.append(rows[row[-1]][(a+1) % w])
        rows[a] = row
    return rows


def period(rows, a):
    w = len(rows)
    return next((i for i in range(1, w) if rows[a][i] == w), w)


def check_compact():
    # Check the alternate start-state convention printed in the proof.
    compact = Path(__file__).with_name("README.md").read_text().split("```text\n")[1].splitlines()[0]
    swap = str.maketrans("AE", "EA")
    codes = {}
    for state, pair in Machine.table.items():
        codes[state.translate(swap)] = "".join(
            "---" if nxt == "-" else f"{b}{'R' if d > 0 else 'L'}{nxt.translate(swap)}"
            for b, d, nxt in pair)
    assert compact == "_".join(codes[s] for s in sorted(codes))


def check_widths():
    # The four nonzero values needed for the valuation calculation.
    small = forward(32)
    assert [small[1][1], small[1][2], small[1][4], small[3][2]] == [2, 12, 16, 8]
    for n in range(3, 11):
        width = 1 << n
        rows = forward(width)
        assert (rows[5][8 % width] == width) == (rows[1][16 % width] == width)
        k = width // 4
        if k < 8:
            continue
        assert period(rows, k) == 2*k
        assert rows[k][1:2*k+1] == [*range(k+1, 2*k+1), *range(3*k+1, 4*k+1)]
        t = 3*k-8
        col = (1 << (t-1).bit_length()) - t
        z = forward(2*k)[5][8]
        assert rows[k+5][col] == rows[k][z]
        if k >= 16:
            check_work(rows, k)


def check_work(rows, k):
    # The trial reaches the diagonal by taking the first branch three times.
    assert 2*k < 3*k-8 < 3*k-5 < 4*k
    copies = 1
    for r in range(k-5, 1, -1):
        p = 2*k+r
        b = 4*k-p
        row = rows[4*k-p]
        band = 1 << ((r+1).bit_length()-1)
        # At each selected j, x_j = 0 and x_(j+1) = p-1. Computing
        # x_(j+2) therefore includes a fresh copy of Z(p-1,p-1).
        indices = range(0, 2*k, 2*band)
        for j in indices:
            assert j+2 <= b
            assert row[j] == 4*k and 4*k-row[j+1] == p-1
        assert len(indices) == k // band
        copies *= len(indices)
    assert copies * 16*k**3 == 1 << (2*k)
    p = 2*k+1
    assert 2*p*p+4*k*p >= 16*k**2
    assert (4*k-p)*16*k**2 > 16*k**3


def check_extensions():
    for first, second, length in product((0, 1), (0, 1), range(6)):
        # J is on zero, followed by the separator if this is a seed.
        old = {i for i, b in [(-1, first), (-2, second)] if b}
        outside = {-4, -3} | runs(length, 3, 1, start=1)
        m = Machine("J", 0, old | outside)
        m.until("S", 0, limit=6)
        assert m.ones == outside | {0}
        assert m.steps == 4 + 2*second


def check_copies():
    count = 0
    for seed, s, middle, right in product((0, 1), range(10), range(8), range(3)):
        if not s and not seed:
            # Zero-length unseeded copy is checked at blank startup.
            continue
        for dirt in (set(), set(range(-24, -2)), set(range(-24, -2, 2))):
            m = Machine("N" if seed else "K", s-1 if seed else s,
                         dirt | runs(s, middle, right, 2, 1))
            m.until("F", -1)
            assert m.at_f(s+seed, middle+1, s+right, 2, 1)
            if seed:
                assert m.steps >= 2*s*s + 2*s*middle
            count += 1
    return count


def check_counter_and_stack():
    dirt = set(range(-30, -2))
    for p, t in product((1, 2, 7), range(1, 66)):
        m = Machine("E", 0, dirt | runs(p-1, t+1, 1, 1, 3))
        for i in range(1, t+1):
            m.until("Q", p+1+i)
            mark = (1 << i.bit_length()) - i
            suffix = runs(t-i, 1, 1, 3, start=p+1+i)
            assert m.ones == dirt | set(range(p+1)) | {p+mark} | suffix
        if t & (t-1):
            m.until("F", -1)
            assert m.at_f(p+1, t, p, 1, 1, 3)
        else:
            start = p+t+2 + 4 + 2  # two singletons, then two cells of the triple
            m.until("E", start)
            assert m.live(start) == {start}


def check_products():
    rows = forward(32)
    zeros = positives = 0
    for p, t, spare in product(range(1, 11), range(1, 17), (3, 8)):
        col = (1 << (t-1).bit_length()) - t
        x = 32-rows[32-p][col]
        dirt = set(range(-32, -2))
        m = Machine("E", 0, dirt | runs(p-1, t+1, spare))
        start = p+t+2
        if x:
            m.until("-")
            mark = (1 << (spare-1).bit_length()) - (spare-1)
            assert m.head == start+spare+2
            assert m.live(start-x) == set(range(start-x, start+1)) | {start+mark}
            positives += 1
        else:
            m.until("E", start+2)
            assert m.live(start+2) == set(range(start+2, start+spare))
            zeros += 1
    return zeros, positives


def check_trials():
    m = Machine()
    for step, blocks in [(3, (0, 2, 0)), (86, (4, 1, 4)), (337, (8, 3, 8)),
                         (2_827, (20, 15, 20)), (15_365, (44, 39, 44))]:
        while m.steps < step:
            m.step()
        assert m.at_f(*blocks)
        print(f"After {step:,} steps from blank, F{blocks}")
    for w in (1, 2, 3, 6, 7, 11, 18, 42, 50):
        m = Machine(ones=set(range(w)) | set(range(-200, -2)))
        v = 2*w+4
        for blocks in [(w, 2, w), (v, 1, v), (v+4, v-1, v+4)]:
            while not m.at_f(*blocks):
                assert m.steps < 200_000
                m.step()
    # A different input exercises a positive trial and the unique halt.
    assert 32-forward(32)[32-13][16-10] == 8
    m = Machine(ones=range(3))
    m.until("-")
    assert (m.steps, len(m.ones)) == (130_883, 142)
    print(f"From three ones, halted after {m.steps:,} steps with {len(m.ones)} ones.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_compact()
    check_widths()
    check_extensions()
    copies = check_copies()
    check_counter_and_stack()
    print(f"24 states, two symbols. Widths, extensions, {copies} copies and stack checks passed.")
    zero, positive = check_products()
    print(f"Checked {zero} zero and {positive} positive products against forward tables.")
    check_trials()
