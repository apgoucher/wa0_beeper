An undecidable 26-state 2-symbol beeping Turing machine
=======================================================

This repository contains a 26-state 2-symbol Turing machine with
a distinguished 'beep' transition. Beginning with an initially
blank tape, it beeps infinitely many times if and only if the
theory `ZFC + WA_0` is 1-consistent -- that is to say, that every
`Sigma^0_1` arithmetic existential statement proved by the theory
is true in the natural numbers.

The 1-consistency of a theory is a `Pi^0_2` statement, and the
general problem of whether an n-state 2-symbol Turing machine with
a distinguished transition beeps infinitely many times from a blank
tape is `Pi^0_2`-complete, so it is already known that some Turing
machine exists with this property; the main contribution of this
work is showing that it can be done in just 26 states. By comparison,
a naive translation of the 1-consistency of `ZFC + WA_0` would
likely involve many hundreds if not thousands of states.

`WA_0` is one of Corazza's wholeness axioms, a very strong large
cardinal axiom. It augments the language of ZFC with a unary function
symbol **j**, endowed with axioms stating that **j** is a nontrivial
amenable elementary embedding from V to itself. By not including **j**
in the axiom schema for replacement, it avoids the trap of Kunen's
inconsistency theorem. [Hamkins](https://arxiv.org/abs/math/9902079)
provides a great introduction and also proves interesting properties
about the theory `ZFC + WA_0`. In particular, it is finitely
axiomatisable and is equiconsistent with `ZFC + WA_0 + (V = HOD)`.

By Gödel's incompleteness theorem, if `ZFC + WA_0` is consistent then
it cannot prove its own consistency, much less its own 1-consistency,
so is incapable of proving that the machine beeps infinitely many
times; this is why we describe the machine as undecidable.

Conversely, `ZFC + I3` (an even stronger large cardinal axiom) is able
to prove this. [Jeon](https://arxiv.org/abs/2308.03649) shows that
`ZFC + WA_1` proves the _consistency_ of `ZFC + WA_0`; if this can be
strengthened to prove 1-consistency, this would establish a much weaker
assumption than `I3` that suffices to show that the machine beeps
infinitely many times.

The 26-state beeper builds on
[hzyhhzy's busy beaver constructions](https://github.com/hzyhhzy/laver-table-results/tree/main/busy-beaver).
The same contributor also constructed
a 26-state busy beaver that halts in a number of steps lower-bounded
by q(q(q(16))), where q(n) is the lowest index of a Laver table with
first-row period >= 2^n.

This 26-state beeper was discovered with the help of GPT-6.2 Astra.

For a halting variant, see the [24-state binary machine for q(5)](./q5/README.md).
It halts from a blank tape exactly when some finite Laver table has
first-row period at least 32. If it halts, it takes more than `2^(2^q(5))`
steps and leaves at least `2^q(5) + 2` ones on the tape. The
[Lean proof](./lean/WA0Beeper/Q5.lean) establishes both Busy Beaver bounds.
This machine was discovered by GPT-6.3 Astra together with Kissat.

Transition table
----------------

We label the 26 states by the majuscule letters of the alphabet.
The machine begins on an initially blank (identically zero) tape in
State A. Amongst the 52 possible transitions, one of those (State C,
reading 0) is a distinguished 'beeping transition'; the remaining 51
transitions are silent.

| State |   Reading 0   | Reading 1 |   | State | Reading 0 | Reading 1 |
|:------|:-------------:|:---------:|---|:------|:---------:|:---------:|
| **A** |   (0, ←, K)   | (1, →, H) |   | **N** | (0, ←, J) | (1, ←, N) |
| **B** |   (1, ←, B)   | (1, ←, D) |   | **O** | (0, →, T) | (0, →, E) |
| **C** | **(1, ←, C)** | (1, ←, I) |   | **P** | (1, ←, L) | (0, →, P) |
| **D** |   (1, ←, D)   | (0, ←, N) |   | **Q** | (0, →, C) | (1, ←, U) |
| **E** |   (1, →, A)   | (1, →, E) |   | **R** | (1, →, G) | (1, →, H) |
| **F** |   (1, →, L)   | (1, →, P) |   | **S** | (0, →, K) | (1, →, S) |
| **G** |   (0, →, G)   | (0, →, Q) |   | **T** | (0, →, T) | (0, →, O) |
| **H** |   (0, →, H)   | (1, →, Q) |   | **U** | (0, ←, U) | (0, ←, R) |
| **I** |   (0, ←, W)   | (0, ←, E) |   | **V** | (0, →, T) | (0, ←, V) |
| **J** |   (1, →, S)   | (1, ←, J) |   | **W** | (0, ←, B) | (0, ←, M) |
| **K** |   (1, ←, F)   | (1, →, K) |   | **X** | (0, →, Z) | (1, →, Y) |
| **L** |   (0, ←, D)   | (0, →, X) |   | **Y** | (1, ←, I) | (1, ←, G) |
| **M** |   (0, ←, M)   | (0, ←, V) |   | **Z** | (1, ←, K) | (0, ←, F) |

The state transition diagram is depicted below, with a planar
embedding that highlights the different logical groupings of states:

![The 26 states grouped by subroutine. Solid arrows read 1, dotted arrows read 0, and the red self-loop at C emits a beep.](./docs/state_graph.svg)

We choose the start state to be A, but any of the nine states
{A, E, F, J, K, N, S, X, Z} converge to the same configuration
T(11), meaning a tape with eleven '1' symbols with the reading
head on the leftmost symbol in state T:

    [1]1111111111
     T

As such, we could choose the start state to be any of these nine
states and prove the same theorem that it beeps infinitely many
times if and only if `ZFC + WA_0` is 1-consistent. The other 17
possible starting states result in trivial 'translated cycler'
behaviour.

From an initially blank tape, state E takes the longest to reach
this configuration (24419 steps, of which 12 are beeps) and state
J takes the shortest (1413 steps, of which 4 are beeps). We can
draw a directed graph where each vertex represents a distinct
configuration of the Turing machine and each edge represents a
single transition. The beeps are marked, as are 'checkpoint states'
(whose definition will follow shortly):

![Nine blank-tape starts converge at T(11). Blue squares mark F checkpoints, green circles mark T checkpoints, and red labels count the beeps in each burst.](./docs/start_state_confluence.svg)

Before analysing the machine's behaviour, we shall firstly describe
the strategy for proving that it beeps infinitely often if and only
if `ZFC + WA_0` is 1-consistent.

Proof outline
-------------

The [Lean project](./lean/README.md), developed with considerable help from
GPT-6.3 Astra, proves the equivalence of all five `Pi^0_2` statements.

1. The 26-state machine tabulated above beeps infinitely many times.
2. Laver tables have unbounded first-row periods.
3. `ZF + WA_0` is 1-consistent.
4. `ZFC + WA_0` is 1-consistent.
5. `A^∞` is the free left-distributive algebra with one generator.

The theorem [`WA0Beeper.beepsForever_iff_zfcWA0OneConsistent`](./lean/WA0Beeper/Implications.lean)
gives 1 ↔ 4 without any hypotheses. Starting from the machine, the proof
goes through 1 ⇒ 2 ⇒ 3 ⇒ 4. The converse uses 4 ⇒ 3 ⇒ 2 ⇒ 1.

Assuming Lean is consistent, it cannot prove any of these
individual statements by Gödel's incompleteness theorem -- the
1-consistency of `ZFC + WA_0` is much stronger than the consistency
of Lean -- so their equivalence is actually nontrivial.

We conjecture that this equivalence can be proved in a much weaker
base theory, such as Peano arithmetic. This would prove Woodin's
[Conjecture 7.12](https://d-nb.info/1371338450/34) as a corollary.
For now this remains a conjecture, as arithmetising the proof is an
arduous task, but the same equivalence holding in a stronger base
theory does at least provide a soupçon of evidence for the
conjecture where previously there was none:

> There is no actual evidence for Conjecture 7.12
> which we formulate only to make a point, and which
> we do not actually believe.

The equivalence 1 <==> 2 is pretty direct, and is outlined in this
README file. The Turing machine can be regarded as testing certain
Laver table entries to see whether they're nonzero, beeping a
nonzero finite number of times in the event of success, where the
sequence of tests has the property that we eventually fail forever
if and only if the Laver table periods are bounded.

The implication 4 ==> 2 follows as a corollary of the work of
[Dougherty-Jech](https://arxiv.org/abs/math/9209202), as `ZFC + WA_0`
proves, for any given n, the existence of an n-huge cardinal. The
same authors also show the equivalence 2 <==> 5.
The [formal proof](./lean/WA0Beeper/Reflection.lean) obtains 3 ==> 2
directly. For each positive integer K, it proves in `ZF + WA_0` that
some finite table has a nonzero first-row entry in column K.
This is a `Sigma^0_1` sentence, so 1-consistency gives an actual finite
table for each K.

For [2 ⇒ 3](./lean/README.md#from-unbounded-periods-to-1-consistency),
take a proof in `ZF + WA_0` of a `Sigma^0_1` arithmetic sentence.
First extract a finite derivation about numbers, raw set names and
classes. A [typed compiler](./lean/WA0Beeper/Compiler.lean) turns that
derivation into a program and gives a threshold for the first-row
period. Any table meeting the threshold suffices to establish the
truth of the conclusion in the standard natural numbers. Unboundedness
supplies such a table for each proof. The compiler adapts ideas from
the [|Z2| ≤ |BM4| proof](https://github.com/apgoucher/z2_eq_bm4).

The equivalence 3 <==> 4 follows from a stronger result that the
theories `ZF + WA_0` and `ZFC + WA_0` prove the same arithmetic
statements. The [informal proof](./docs/choice.md) by GPT-6.2 Astra
uses Woodin's forcing. The [Lean proof](./lean/README.md#adding-choice)
uses a variant of the forcing and finite towers of elementary embeddings.

How this was found
------------------

After the [|Z2| = |BM4|](https://github.com/apgoucher/z2_eq_bm4) proof,
it followed from [hzyhhzy](https://github.com/hzyhhzy/laver-table-results)
that the unboundedness of Laver table periods was unprovable in
second-order arithmetic. Given that there appeared to be a big gap
between Laver tables and the Bashicu matrix system, I asked GPT-6.2
Astra to try successively strengthening the theory. It relatively
quickly managed higher-order arithmetic and then Zermelo set theory
(and it appears that hzyhhzy managed to do the same!).

Supporting choice directly in the compiler was daunting, and I suspected
unnecessary. Indeed, GPT-6.2 Astra was able to establish an informal
argument that `ZF + WA_0` proves the same arithmetic statements as
`ZFC + WA_0`, and GPT-6.3 Astra succeeded in formalising the argument
(3 <==> 4). This reduced the final leg of the full bidirectional
implication to trying to strengthen the compiler to handle `ZF + WA_0`
and establish 2 ==> 3.

The final leg was completed by GPT-6.3 Astra.

Analysis of Turing machine behaviour
------------------------------------

Here is an image of the first 1000 steps of execution. It beeps twice
during this period. Also, certain 'checkpoint states' are highlighted
together with the run-lengths of tape marks; these are useful for
understanding the high-level behaviour of the machine.

![The first 1,000 steps of the 26-state beeper, with T-checkpoints in green, F-checkpoints in blue, and beeps at steps 775 and 776 in red.](./docs/first_1000_steps.png)

We distinguish certain configurations of the machine and tape, and
represent them according to run-lengths. In particular, we use the
notation:

    T(n_0, n_1, ..., n_k)

where each `n_i >= 1` to denote the configuration:

    [1]1^(n_0-1) 0 1^(n_1) 0 ... 1^(n_k)
     T

where the machine is in state T reading the leftmost `1` on the tape,
and similarly use the notation:

    F(n_0; n_1, ..., n_k)

where each `n_i >= 1` to denote the configuration:

    1^(n_0) [0] 1^(n_1) 0 ... 1^(n_k)
             F

where the machine is in the state F reading the '0' between the first
two runs of ones.

Starting in A on a blank tape, the machine reaches its first checkpoint
`F(1;2)` after seven transitions and zero beeps.

If we 'checkpoint' the Turing machine at each configuration of either
of the above forms, the intervening transitions can be collapsed into
the following higher-level rules, where we take the first rule that
matches. An ellipsis can match any number of runs, including zero.
In these patterns, `k` ranges over the nonnegative integers.
Here, `g(x) := 2^ceil(log2(x)) - x` is the gap from `x` to the
least power of two at least `x`. In the two-run T-rules, write
`b = g(s+1)`.

The last column counts TM transitions from the current checkpoint to the
next, including beeps. The counter takes `τ(n)` steps to advance from
one counted bit to `n` counted bits. An `∞` in the last column means
the machine runs forever without another checkpoint. In that case the
beep count covers the entire remaining run. For every `n ≥ 1`, define:

    τ(n) = (2/3)(n^2 - n g(n) + g(n)^2 - 1) + 3(n-1)

| Current configuration |  Next configuration      |   Beeps    |     TM steps                         |
|:---------------------:|:------------------------:|:----------:|:-------------------------------------|
| T(1)                  | none (T scans right)     |     0      | ∞                                    |
| T(s)                  | F(s-1;1,s-1)             |     0      | `2 s^2 + 4 s - 1`                    |
| T(1,...,s)            | T(...,s)                 |     0      | `2`                                  |
| T(u,1)                | none (H scans right)     |     0      | ∞                                    |
| T(u,1,r,...)          | as for T(u,r+2,...)      |    same    | 4 fewer steps than for T(u,r+2,...)  |
| T(u,2)                | T(3)                     |     4      | `3u + 26`                            |
| T(u,s), s = 2^k       | F(u;s-1,u-1,3)           |    s+2     | `τ(s-1) + τ(s) + 2u(u+s+2) + 14`     |
| T(u,2^k-1)            | T(2^k-1)                 |   2^k-2    | `τ(2^k-2) + 3u + 2^k + 6`            |
| T(2,s), b = 1         | F(3;2,s+2)               |    s-2     | `τ(s-1) + s + 67`                    |
| T(2,s), b+3 = 2^k     | F(1;s+5,1)               |    s+2     | `τ(s-1) + τ(b+2) + 3s + b + 35`      |
| T(2,s)                | none (M or D scans left) | s+2-g(b+3) | ∞                                    |
| T(u,s)                | F(u-1;b+1,u-2,s-b)       |   s-b-1    | `τ(s-1) + 2u(u+2) + (2u-4)b + s - 3` |
| T(u,2^k+1,...,s)      | T(...,s)                 |     0      | `τ(2^k) + 3u + 2^(k+1) + 8`          |
| T(u,q,...,s)          | F(u;q-1,u-1,...,s)       |     0      | `τ(q-1) + 2u(u+q+2) - q + 5`         |
| F(a;1,1)              | F(a+2;1)                 |     0      | `2a + 13`                            |
| F(a;1,1,s,...)        | F(a+3;s+2,...)           |     0      | `2a + 18`                            |
| F(a;1,r,...)          | F(a+2;1,r-1,...)         |     0      | `2a + 13`                            |
| F(a;1)                | F(a+1;2)                 |     0      | `5`                                  |
| F(a;2)                | F(a+2;2,a+2)             |     0      | `2a^2 + 17a + 35`                    |
| F(a;2,r)              | F(a+2;r+2,a+2)           |     0      | `2a^2 + 17a + 35 + 2(a+2)r`          |
| F(a;2,r,s,...)        | F(a+2;r+2,a+2+s,...)     |     0      | `2a^2 + 17a + 35 + 2(a+2)r`          |
| F(a;2^k-1,r,...)      | T(r,...)                 |     0      | `τ(2^k) + 2(a+2^k)`                  |
| F(a;m,r,...)          | F(a;m+1,a-1,r,...)       |     0      | `τ(m+1) + (2a+2m+7)a - m - 5`        |

For example, from `T(3,8)` the machine beeps eight times, then twice
more, reaching `F(3;7,2,3)` after 201 steps. In general, when `s` is
a power of two and `u,s ≥ 2`, the first `s` beeps put the counter on
the same path as in `T(u+1,s+1)`.

The separate `T(2,s)` rows account for the two adjacent zeros left
when the copier has no marks to put in the `u-2` run. In the row
with an infinite leftward scan, the machine reaches M if `g(b+3) = 1`
and D if `g(b+3) ≥ 2`.

The earlier rows exhaust the cases `m = 1` and `m = 2`, so the final
row needs no separate test on `m`. On the run from A, its output
run `a-1` is always positive.

Run `python3 scripts/emit_checkpoints.py --count 30` to reproduce the first 30
checkpoints from blank with [this script](./scripts/emit_checkpoints.py).
Each line starts with the cumulative number of TM steps. A beep count
gives the number of beeps since the previous checkpoint.

    7: F(1;2)
    61: F(3;2,3)
    195: F(5;5,5)
    353: F(5;6,4,5)
    533: F(5;7,4,4,5)
    622: T(4,4,5)
    713: F(4;3,3,5)
    748: T(3,5)
    803: F(2;3,1,3) ** 2 beeps **
    834: T(1,3)
    836: T(3)
    865: F(2;1,2)
    882: F(4;1,1)
    903: F(6;1)
    908: F(7;2)
    1160: F(9;2,9)
    1708: F(11;11,11)
    2360: F(11;12,10,11)
    3054: F(11;13,10,10,11)
    3794: F(11;14,10,10,10,11)
    4584: F(11;15,10,10,10,10,11)
    4853: T(10,10,10,10,11)
    5356: F(10;9,9,10,10,11)
    5869: F(10;10,9,9,10,10,11)
    6414: F(10;11,9,9,9,10,10,11)
    6995: F(10;12,9,9,9,9,10,10,11)
    7616: F(10;13,9,9,9,9,9,10,10,11)
    8281: F(10;14,9,9,9,9,9,9,10,10,11)
    8994: F(10;15,9,9,9,9,9,9,9,10,10,11)
    9261: T(9,9,9,9,9,9,9,10,10,11)

For the run from A on a blank tape, we can skip over the
F-configurations and consider only the T-configurations. We end up
with fewer rules, but the individual rules are more complex as they
can create a variadic number of runs.

Write `[a]^j` for `j` consecutive runs of length `a`, with `[a]^0`
contributing no runs. As before, take the first matching rule. In the
two-run rule, put `b = g(s+1)` and `t = s-b`, the length of the new
final run.

| Current configuration | Next configuration       | Beeps |            TM steps                |
|:---------------------:|:------------------------:|:-----:|:-----------------------------------|
| `T(s)`                | `T([3s+1]^g(3s+3),3s+2)` |   0   | `60s^2 + 94s + 31 + E(3s+2,3s+3)`  |
| `T(1,...,s)`          | `T(...,s)`               |   0   | `2`                                |
| `T(u,s)`              | `T([u-2]^g(b+1),t)`      |  t-1  | `E(u-1,b+1) + τ(s-1) - τ(b+1) + t` |
| `T(u,q,...,s)`        | `T([u-1]^g(q-1),...,s)`  |   0   | `E(u,q-1)`                         |

The last rule tests successive lengths starting at `n = q-1`, saving
one run of length `u-1` for each failed test. It stops at the first
power of two, so it saves exactly `g(n)` runs. For a leading run of
length `a`, the total time for these tests is `E(a,n)`. Putting
`k = g(n)` and `D = n+k` gives:

    E(a,n) = (k+1)τ(D) + 3a + 2D + 8
             + k(a(2a+2D+5) - D - 4)
             - k(k+1)(a+D+1) + k(k+1)(2k+1)/3

For example, `T(3,5)` has `b = g(6) = 2` and `t = 3`. It emits two
beeps and reaches `T(1,3)` after 86 steps. When `b = 0`, the same
rule emits `s-1` beeps and goes straight to `T(s)` because `g(1) = 0`.

Run `python3 scripts/emit_t_checkpoints.py --count 20` to reproduce the
first 20 T-configurations from an initially blank tape with
[this script](./scripts/emit_t_checkpoints.py). Each beep count covers
the interval since the previous printed T-configuration.

    622: T(4,4,5)
    748: T(3,5)
    834: T(1,3) ** 2 beeps **
    836: T(3)
    4853: T(10,10,10,10,11)
    9261: T(9,9,9,9,9,9,9,10,10,11)
    9375: T(9,9,9,9,9,10,10,11)
    9489: T(9,9,9,10,10,11)
    9603: T(9,10,10,11)
    13539: T(8,8,8,8,8,8,8,10,11)
    13965: T(7,8,8,8,8,8,10,11)
    14339: T(6,8,8,8,8,10,11)
    14665: T(5,8,8,8,10,11)
    14947: T(4,8,8,10,11)
    15189: T(3,8,10,11)
    15395: T(2,10,11)
    16811: T(1,1,1,1,1,1,1,11)
    16813: T(1,1,1,1,1,1,11)
    16815: T(1,1,1,1,1,11)
    16817: T(1,1,1,1,11)

In order to simulate this over even longer timescales, we seek a
method to skip over more checkpoints. Indeed, by defining an auxiliary
binary operator we see that it's possible to skip directly to the next
T-configuration with at most 2 runs, skipping over all configurations
with 3 or more runs.

The binary operator
-------------------

Define `a @ b` for positive run lengths `a ≤ b`. Read a product of
nondecreasing run lengths `n_1 @ n_2 @ ... @ n_k` from left to right.
Write `ε` for the empty expression. To evaluate the product, replace
its first two terms according to these rules.

    1 @ n           → n
    (1 + m) @ n     → g(n-1) copies of m joined by @

Zero copies give `ε`, so remove both terms and continue with whatever
follows. For example, `3 @ 3` reduces to `ε` because `g(2) = 0`.
The product `2 @ 4` leaves a single 1 because `g(3) = 1`.
A right operand of 1 occurs only in `1 @ 1`, which
uses the first rule.

We can show that every evaluation terminates with zero or one term.
For a **nondecreasing** expression, the rules cause the expression to
remain nondecreasing and the associated ordinal:

    omega^(n_k) + ... + omega^(n_1)

decreases with each rule application. This must eventually reach a point
where we can no longer apply any rules, meaning that we have at most one
term remaining.

We define the numerical value `a @ b` to be the remaining integer, or
1 if the product is empty. This agrees with continuing the reduction,
since an empty prefix disappears and `1 @ n = n`. The first rule
returns `b` and the second leaves only terms smaller than `a`, so the
value is at most `b`. Thus, by induction on length, each successive pair
in the left-associated product of a nondecreasing sequence is in the
domain of `@`.

Now let us look at the rules for determining the next T-configuration.
In `T(n_1,...,n_k,s)` the final run `s` is considered separate from the
"working runs" `n_1,...,n_k`. Reducing only the working runs by `@`
applies exactly the second and fourth T-rules above. Stop as soon as
the working expression is empty or has one term. Write `T(ε,s)` as
`T(s)`. A surviving term of length 1 gives `T(1,s)`, which is a separate
checkpoint two steps before `T(s)`.

Using `@`, we can form **accelerated rules** for jumping between
successive T-configurations of at most two runs. The first from blank
is `T(3,5)` at step 748. As above, put `b = g(s+1)` and `t = s-b`. For
the beep rule put `k = g(b+1)` and choose a power of two `D ≥ u+2k`,
for example `D = u+2k+g(u+2k)`. Inside `T` we keep the tape result `ε`
when all the working runs disappear.

| Current configuration | Next configuration        | Beeps |
|:---------------------:|:-------------------------:|:-----:|
| `T(s)`                | `T((3s+2) @ (3s+4),3s+2)` |   0   |
| `T(1,s)`              | `T(s)`                    |   0   |
| `T(u,s)`, `u > 1`     | `T((u-1) @ (D-k+1),t)`    |  t-1  |

Given that `(u-1) @ (D-k+1) <= u-2 < u`, repeated iteration of the
beeping rule must eventually reach one of the silent rules in finitely
many applications. We call successive applications of the beeping rule
a 'meta-burst'.

We'll now look at the behaviour of the machine under these accelerated
rules. We can elide the one-run configurations, as they will soon evolve
into a two-run configuration. Observing just the T-configurations with
exactly two runs, our sequence of steps is:

    T(3, 5)
    T(1, 3) ** 2 beeps **
    T(1, 11)
    T(1, 35)
    T(1, 107)
    T(1, 323)
    T(1, 971)
    T(1, 2915)
    T(1, 8747)
    T(1, 26243)
    T(1, 78731)
    T(1, 4 × 3^10 − 1)
    T(1, 4 × 3^11 − 1)
    T(1, 4 × 3^12 − 1)
    T(1, 4 × 3^13 − 1)

    [...1181 configurations omitted...]

    T(1, 4 × 3^1195 − 1)
    T(1, 4 × 3^1196 − 1)
    T(1, 4 × 3^1197 − 1)
    T(1, 4 × 3^1198 − 1)
    T(1, 4 × 3^1199 − 1)
    T(65537, 4 × 3^1200 − 1)
    T(65523, 8 × 3^1200 − 2^1904 − 1)        ** 8 × 3^1200 − 2^1904 − 2 beeps **
    T(65425, 16 × 3^1200 − 3 × 2^1904 − 1)   ** 16 × 3^1200 − 3 × 2^1904 − 2 beeps **
    T(3, 32 × 3^1200 − 7 × 2^1904 − 1)       ** 32 × 3^1200 − 7 × 2^1904 − 2 beeps **
    T(1, 64 × 3^1200 − 15 × 2^1904 − 1)      ** 64 × 3^1200 − 15 × 2^1904 − 2 beeps **
    T(1, 3   × (64 × 3^1200 − 15 × 2^1904) − 1)
    T(1, 3^2 × (64 × 3^1200 − 15 × 2^1904) − 1)
    T(1, 3^3 × (64 × 3^1200 − 15 × 2^1904) − 1)
    T(1, 3^4 × (64 × 3^1200 − 15 × 2^1904) − 1)
    T(1, 3^5 × (64 × 3^1200 − 15 × 2^1904) − 1)

We have a single burst of 2 beeps, and then a much longer meta-burst
consisting of four individual bursts considerably later. These are the
last beeps that this machine produces for a **very** long time, though
assuming ZFC + I3 it can be shown that it produces infinitely many beeps.
A lower bound on the raw number of Turing machine steps to reach the
next beep is `4^q(5)`, where `q(5)` is the index of the first Laver
table with first-row period >= 32.

Let's look at what happens to the final run, known as the 'spare',
when applying these rules. It's convenient to reparametrise using
`N = s + 1`, in which case we get the following:

 - silent rule: `N → 3N`
 - beeping rule: `N → N - g(N)`

The silent rule preserves the 2-adic valuation `v_2(N)`, i.e. the
number of trailing zeroes of `N` when written in binary. When `N`
is not a power of two, `N` and `g(N)` have the same valuation,
so their positive difference has strictly higher valuation. When
`N` is a power of two, `g(N) = 0` and the beeping rule preserves
`N`, leaving just `T(N-1)` and ending the meta-burst.

Every meta-burst increases the valuation overall. Its first beep
follows a successful fresh trial, whose size cannot be a power of
two. At such a size, `(N-1) @ (N+1)` expands to `g(N) = 0`
copies and has numerical value 1. Thus the first beep strictly
increases the valuation, and subsequent beeps never decrease it.

When the machine applies a silent rule, tripling `N`, it will continue
doing this until `(N-1) @ (N+1)` returns a result unequal to 1.

Connection to Laver tables
--------------------------

For the nondecreasing working runs, `@` is the usual Laver product
with the table numbered backwards and the run lengths shifted by one.
Let `⋆_W` denote the product in the Laver table of size `W = 2^n`,
numbered from 1 to `W`. In this convention `x ⋆_W 1` is the cyclic
successor of `x`, and the product is left-distributive. For any
`1 ≤ a ≤ b ≤ W` the numerical value of the run-length product is

    a @ b = W+1 − ((W+1−a) ⋆_W (W+1−b)).

Biane's backwards notation makes this independent of the table size.
For nonnegative `p,q`, choose any power of two `W > max(p,q)` and put

    p ∗ q = W − ((W−p) ⋆_W (W−q)).

Doubling `W` gives the same value. Row 0 is the identity. For `p > 0`,
row `p` starts at 0 and increases to `p−1` over one period. Its period
is a power of two at most `p`, so we can also read negative column
numbers by periodicity. [Biane, *Laver tables and combinatorics*, §§3.4–3.5](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=7)

In these coordinates one formula covers the whole domain of `@`.

    a @ b = 1 + ((a−1) ∗ (b−1))            for 1 ≤ a ≤ b.

So, using Biane's more conventional notation `*` instead of our `@`,
the machine keeps tripling `N` until `(N-2) * N` returns a nonzero
result. **Remember this, because this is important.**

We can now prove that the machine beeps infinitely often exactly when
the first-row periods are unbounded. Write `π_W(a)` for the period of
forward row `a` in the table of width `W`, and `v_2(n)` for the exponent
of 2 dividing a positive integer `n`. Throughout the proof, row and
column numbers are read modulo the table width, with 0 represented by
the width itself.

We use three properties of finite Laver tables:

 - Every row has a power-of-two period, with distinct entries in one
   period and the width as its last entry;
 - Reduction modulo a smaller power of two preserves products;
 - The last row is the identity, and every row sends the width to itself.

In particular, row periods divide their periods in
larger tables, and `a ⋆_W c = W` exactly when `π_W(a)` divides `c`.
[Biane, §3.1](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=5)

For a fresh trial, let `W` be the least power of two at least `N`
and put `d = W-N`. Translating its backwards product gives

    (N-2) ∗ N = W − ((d+2) ⋆_W d).

This also holds when `N = W`, since both sides are zero. A trial
succeeds exactly when `π_W(d+2)` does not divide `d`.

Suppose the first-row periods are bounded, with maximum `P = 2^m ≥ 2`.
Put `t = π_P(1) < P`, and choose a width `L = 2^ℓ` whose first-row
period is `P`. Then `c = 1 ⋆_L t < L`, while projection to width
`P` gives `c ≡ 0 (mod P)`. Hence `j = v_2(c)` satisfies
`m ≤ j < ℓ`.

We claim that every fresh trial with `k = v_2(N) > ℓ` fails.
The case `d = 0` follows immediately from the trial identity.
Otherwise, `2^k` divides `d`, and projection to width `2^k`
gives `d ⋆_W P ≡ P (mod 2^k)`. This entry has valuation `m`.
Since `π_W(1)` divides `P`, left distributivity gives

    (d+1) ⋆_W (d ⋆_W P) = d ⋆_W (1 ⋆_W P) = W.

Thus the power-of-two period `π_W(d+1)` divides an integer of
valuation `m`, so it divides `P`. Also, `1 ⋆_W t` is a multiple
of `P` by projection to width `P`. Applying left distributivity again,

    (d+2) ⋆_W ((d+1) ⋆_W t) = (d+1) ⋆_W (1 ⋆_W t) = W.

The entry `(d+1) ⋆_W t` projects to `1 ⋆_L t = c`, since `L`
divides `d`, so its valuation is exactly `j`. Therefore
`π_W(d+2)` divides `2^j`, which divides `d`, proving the claim.
Every meta-burst raises the valuation, and each contains finitely
many beeps. Since fresh trials with valuation greater than `ℓ`
cannot start another meta-burst, only finitely many beeps occur.

Now let us prove the opposite direction. Suppose that the first-row
Laver table periods are unbounded; we want to show that the machine
will beep again as the tripling map sends `N → 3N → 9N → 27N → ...`.
We first show that the periods of every fixed positive forward row
are unbounded. For the induction step, suppose row `a` has period
`Q = 2^h` at width `W > a+1`. Its distinct entries distinguish all
residues modulo `Q`. Left distributivity gives

    (a+1) ⋆_W (a ⋆_W z) = a ⋆_W (1 ⋆_W z).

As `z` varies, the inner entries `1 ⋆_W z` have exactly
`π_Q(1)` different residues modulo `Q`, by projection to that
table. The right-hand side therefore has that many distinct values,
all of which occur in row `a+1`. Hence

    π_W(a+1) ≥ π_Q(1).

If the periods of row `a` are unbounded, so is `Q`, and the
nondecreasing first-row periods `π_Q(1)` are unbounded. Starting
with `a = 1` proves the claim for every fixed row.

Fix a fresh trial size `N₀`, and suppose the machine keeps retrying.
Its trial sizes are `N₀, 3N₀, 3²N₀, ...`, all of valuation
`k = v_2(N₀)`. Put `r = 7N₀`. By the fixed-row result, choose
a width `L = 2^ℓ > r+2` where row `r+2` has period greater
than `2^k`. Since `v_2(r) = k`, that period cannot divide `r`,
and therefore

    (r+2) ⋆_L r < L.

The retries eventually test an entry projecting to this one. To see
why, successive squaring gives

    v_2(9^(2^j) − 1) = j+3            for j ≥ 0.

Indeed the case `j = 0` is `9−1 = 8`, and each squaring
multiplies by `9^(2^j)+1`, which has valuation 1. Thus 9 has order
`2^(ℓ−3)` modulo `2^ℓ`. Its powers run through all residues
congruent to 1 modulo 8, including `−7`. We can choose arbitrarily
large `i` with `9^i ≡ −7 (mod L)`.

Choose such an `i` with `N = 3^(2i)N₀ > L`. At this retry the
least power of two `W ≥ N` is a multiple of `L`, so

    d = W−N ≡ −9^i N₀ ≡ 7N₀ = r       (mod L).

Projection sends its trial entry `(d+2) ⋆_W d` to
`(r+2) ⋆_L r < L`. The trial entry is consequently less than
`W`, so the trial succeeds. Every sequence of retries therefore
finds a success after finitely many trials. Each success emits
beeps and eventually starts another fresh trial, to which the same
argument applies. The machine beeps infinitely often.

