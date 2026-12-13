"""Print the 26-state beeper's T and F checkpoints with cumulative TM steps."""

import argparse
from itertools import islice
import signal


def gap(n):
    """Distance from n to the least power of two at least n, for n >= 1."""
    return (1 << (n - 1).bit_length()) - n


def tau(n):
    g = gap(n)
    return 2 * (n*n - n*g + g*g - 1) // 3 + 3*(n-1)


def advance(state, runs):
    """Return the next state, run lengths, intervening TM steps and beeps."""
    match state, runs:
        case "T", (s,):
            return "F", (s-1, 1, s-1), 2*s*s + 4*s - 1, 0
        case "T", (1, *rest):
            return "T", tuple(rest), 2, 0
        case "T", (u, s):
            b = gap(s+1)
            if b == 0:
                return "T", (s,), tau(s-1) + 3*u + s + 7, s-1
            steps = tau(s-1) + 2*u*(u+2) + (2*u-4)*b + s - 3
            return "F", (u-1, b+1, u-2, s-b), steps, s-b-1
        case "T", (u, q, *tail):
            if gap(q-1) == 0:
                return "T", tuple(tail), tau(q-1) + 3*u + 2*q + 6, 0
            steps = tau(q-1) + 2*u*(u+q+2) - q + 5
            return "F", (u, q-1, u-1, *tail), steps, 0
        case "F", (a, 1, 1):
            return "F", (a+2, 1), 2*a + 13, 0
        case "F", (a, 1, r):
            return "F", (a+2, 1, r-1), 2*a + 13, 0
        case "F", (a, 1):
            return "F", (a+1, 2), 5, 0
        case "F", (a, 2):
            return "F", (a+2, 2, a+2), 2*a*a + 17*a + 35, 0
        case "F", (a, 2, r) if r == a:
            return "F", (a+2, a+2, a+2), 4*a*a + 21*a + 35, 0
        case "F", (a, m, r, *tail) if m >= 3:
            if gap(m+1) == 0:
                return "T", (r, *tail), tau(m+1) + 2*(a+m+1), 0
            steps = tau(m+1) + (2*a+2*m+7)*a - m - 5
            return "F", (a, m+1, a-1, r, *tail), steps, 0
    raise ValueError(f"Unknown checkpoint: {state} {runs}")


def checkpoints():
    steps, state, runs, beeps = 7, "F", (1, 2), 0
    while True:
        yield steps, state, runs, beeps
        state, runs, elapsed, beeps = advance(state, runs)
        steps += elapsed


def emit(trace, description):
    """Print a checkpoint iterator using the trace format shared by both scripts."""
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--count", type=int, metavar="N",
                        help="stop after N checkpoints (default: continue until interrupted)")
    args = parser.parse_args()
    if args.count is not None and args.count < 0:
        parser.error("--count must be nonnegative")
    if hasattr(signal, "SIGPIPE"):
        signal.signal(signal.SIGPIPE, signal.SIG_DFL)

    try:
        for steps, state, runs, beeps in islice(trace, args.count):
            lengths = ",".join(map(str, runs))
            if state == "F":
                lengths = lengths.replace(",", ";", 1)
            suffix = f" ** {beeps} beeps **" if beeps else ""
            print(f"{steps}: {state}({lengths}){suffix}", flush=True)
    except KeyboardInterrupt:
        raise SystemExit(130)


def main():
    emit(checkpoints(), __doc__)


if __name__ == "__main__":
    main()
