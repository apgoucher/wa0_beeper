"""Print the 26-state beeper's T checkpoints with cumulative TM steps."""

from emit_checkpoints import emit, gap, tau


def operand_steps(a, n):
    """TM steps for the ordinary operand rule beginning with T(a,n+1,...,s)."""
    k = gap(n)
    power = n + k
    return ((k+1)*tau(power) + 3*a + 2*power + 8
            + k*(a*(2*a + 2*power + 5) - power - 4)
            - k*(k+1)*(a + power + 1) + k*(k+1)*(2*k+1)//3)


def advance(runs):
    """Return the next T run lengths, intervening TM steps and beeps."""
    match runs:
        case (s,):
            size = 3*(s+1)
            next_runs = (size-2,) * gap(size) + (size-1,)
            steps = 60*s*s + 94*s + 31 + operand_steps(size-1, size)
            return next_runs, steps, 0
        case (1, *rest):
            return tuple(rest), 2, 0
        case (u, s):
            b = gap(s+1)
            spare = s-b
            next_runs = (u-2,) * gap(b+1) + (spare,)
            steps = operand_steps(u-1, b+1) + tau(s-1) - tau(b+1) + spare
            return next_runs, steps, spare-1
        case (u, q, *tail):
            return (u-1,) * gap(q-1) + tuple(tail), operand_steps(u, q-1), 0
    raise ValueError(f"Unknown T checkpoint: {runs}")


def checkpoints():
    steps, runs, beeps = 622, (4, 4, 5), 0
    while True:
        yield steps, "T", runs, beeps
        runs, elapsed, beeps = advance(runs)
        steps += elapsed


if __name__ == "__main__":
    emit(checkpoints(), __doc__)
