# A 24-state binary machine for q(5)

Start the [transition table](transitions.txt) in **E** on a two-way
infinite tape of zeros. The columns are the state, the instruction on 0
and the instruction on 1. For instance, `1LK` writes 1, moves left and
enters K. There are 24 working states A through X. The sole halt is
`0R-` in C on 0.

**Theorem.** The machine halts if and only if the first row of some
finite Laver table has period at least 32. Write $q(5)$ for the least
such order, so the table has width $2^{q(5)}$. If the machine halts,
it takes more than $2^{2^{q(5)}}$ steps and leaves at least
$2^{q(5)}+2$ ones on the tape.

Let $S(24)$ be the maximum halting time and $\Sigma(24)$ the maximum
number of ones left by a halting 24-state binary machine. Counting the
final instruction and its write, the existence of $q(5)$ implies

$$
S(24)\ge\Sigma(24)\ge 2^{q(5)}+2,\qquad S(24)>2^{2^{q(5)}}.
$$

Unbounded first-row periods suffice. The [Lean proof](../lean/WA0Beeper/Q5.lean)
derives both bounds from the same run. See the
[proof guide](../lean/README.md#the-24-state-machine-for-q5) for the definitions
and theorem names.

Here is the same machine in compact notation with **A** as the start
state. This swaps the labels A and E throughout and uses `---` for halt.

```text
0RE1RA_1LB1LD_---1LI_1LD0LN_1LK0LF_1RX1RP_0RG0RQ_0RH1RQ_0LW0RS_1LM1LJ_1LF1RK_0LD1LQ_1LT1LT_0LJ1LN_0RW0RA_1LL0RP_0RC1LU_1RG1RH_0RK1RS_0RI0RM_0LU0LR_1RF1RE_0LB0RO_1RH1RV
```

All state names below refer to the table starting in **E**.

## How the machine works

Each trial evaluates a Laver table product using a stack of unary
numbers. A zero result doubles the trial parameter. A positive result
halts the machine. The trials use the row-5 test from
[hzyhhzy's construction](https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/q5-27/proof.md).
Our second argument to $Z$ is one less than in that construction.

The machine keeps **two clean cells immediately before the active data**.
Older marks to the left can remain on the tape. The copier clears the
two cells it needs each time it extends the left copy. State I handles
both this operation and part of the halt test. State W recognizes
powers of two and starts popping an operand.

## What a trial computes

Use the positive representatives $1,\ldots,W$ for a table of width
$W=2^n$, with $W$ representing zero. Write $\star_W$ for its product
and $\pi_W(a)$ for the period of row $a$. We use the following
[finite-table properties](../README.md#connection-to-laver-tables).
Projection preserves products. Periods are powers of two and stay
fixed or double at each lift. An entry is zero exactly when the period
divides the column. The last row is the identity. Values in row $a<W$
exceed $a$, and $\pi_W(a)\le W-a$.

Let $C(t)$ be the least power of two at least $t>0$. The stack computes

$$
Z(0,t)=t,\qquad
Z(p,t)=
\begin{cases}
0 & t=C(t),\\
Z(Z(p,t+1),p-1) & t<C(t)
\end{cases}
\quad(p,t>0).
$$

The first clause allows $t=0$. For $0<p<W$ and $1\le t\le W$,

$$
Z(p,t)=W-\big((W-p)\star_W(C(t)-t)\big)<p. \tag{1}
$$

Induct lexicographically on $(p,C(t)-t)$. Column zero gives the base case.
Otherwise write $b=C(t)-t$. The inner call decreases $b$ by one and
returns $z<p$. For $z>0$ the period of row $W-z$ is at most $z\le p-1$,
so it divides $C(p-1)$. In the outer call the induction hypothesis then
allows the column to be read as $W-p+1$. For $z=0$ the same formula
returns $p-1$ by the identity row. Thus

$$
Z(z,p-1)=W-\big((W-z)\star_W(W-p+1)\big).
$$

This gives (1) by the successor recurrence
$a\star_W b=(a\star_W(b-1))\star_W(a+1)$. It proves termination too.
This argument allows $t<p$, which happens on every fresh trial.

## Tape conventions

The tape contains runs of ones separated by single zeros. At E a positive
active value $p$ occupies $p-1$ ones, possibly none. A pending argument
$t$ occupies $t+1$ ones. There is a final nonempty spare run. At entry to
E the head starts at the active run, or on its separator for $p=1$.
Every active prefix has two zeros immediately before it. No condition is
imposed further left.

Write $F(a,m,r,\ldots)$ when F is on the separator after the first run,
whose length is $a$. The following lengths are $m,r,\ldots$.

## Copying over old marks

For a source of length $s$, middle of length $L$ and existing right run
of length $u$, the copier implements

$$
1^s\,0\,1^L\,0\,1^u
\quad\longrightarrow\quad F(s+e,L+1,s+u,\ldots).
$$

The right endpoint and the suffix beyond it are fixed. For $e=1$ enter
N on the last source bit or on the zero to its left for $s=0$. For $e=0$
enter K on the separator after the source. K can also start anywhere
in a nonempty source since it simply crosses ones to the right.

* N scans left over the source, crosses its left separator and enters
  J. J crosses the current left copy and finds a zero. For the first
  extension N and J find the two zeros preceding the source.
* If J finds its zero at $j$, it writes 1 there. M writes 1 at $j-1$
  regardless of the old bit. At $j-2$, T on 1 erases it and goes back
  to M, so T now sees 0. On 0 it steps right into I. I sees the 1 left
  by M, clears it and enters S at $j$. **The three cells now read
  `001`**, independently of both old bits. S crosses the extended copy
  and its separator into K.
* After $i$ source bits have moved, the lengths are
  $i+e,s-i,L,u+i$. K fills the separator after the remaining source
  and steps left into F. With source remaining, F reads 1 and P erases
  the just-filled bit and the middle. P fills the right separator and
  turns left. L sees a just-erased zero, even for $L=0$. It keeps this
  new separator blank. D restores the middle and clears the last
  source bit, entering N for the next extension.

When the source is exhausted, K's write extends the middle and F sees
zero. This proves the formula together with the two-zero invariant.
The only unseeded copy with $s=0$ is the very first one on the blank
tape. Its left margin is already clean.

## The recursion on the tape

In the arithmetic case $m\ge3$, number the first middle cell 0, so F
starts at $-1$. The path F X V A F P L Q fills $-1$, temporarily clears
cell 2, restores it and leaves Q on cell 0. The bit at $-1$ is the first
counted bit. This represents $p=a-1$ and $t=m+1$.

For an ordinary call from E with $t\ge1$, E crosses the active run.
On its separator the path E A F X H Q fills that separator and leaves
the first pending bit set. These are the two guards. H processes the
next bit as the first counted bit. Thus both entries give $p+1$ ones
followed by the counted region.

After $i\ge1$ bits Q reads the next cell, and only position
$2^{1+\lfloor\log_2 i\rfloor}-i$ in the processed region is marked,
numbering from 1. On another 1, Q moves left into U, which scans the
zeros and erases the mark. R then reads the cell to its left. On 0,
R moves the mark one place left and G clears the new bit. On the
guard 1, R preserves the guard and H leaves the new bit marked.
These are precisely the two updates of the position formula, so the
last counted bit is marked exactly at powers of two.

At the right separator Q goes right to C. A genuine operand has another
run after it. C reads its first 1, and I on the separator returns left
to W on the last counted bit.

* On 0, W leaves a new separator. B and D restore the other $t-1$
  bits and D clears the last guard. N now copies $s=p,L=t-1,u=0$
  with $e=1$, producing $F(p+1,t,p,\ldots)$. Since $t\ge3$ the
  arithmetic exit applies. It evaluates $Z(p,t+1)$ with $p-1$
  saved, exactly the recursive clause.
* On 1, W erases the mark and moves right to O. **O on the separator
  enters W on the first bit of the next run.** W erases that bit too.
  For a singleton, O again sees a separator and the process repeats.
  Otherwise O erases the second bit and enters E with two clean
  preceding cells. A saved run of length $u+1$ now gives active
  value $u$, as required after a zero.

A singleton is saved only when $p=1$, in which case (1) forces the
inner result to be zero. Thus a singleton is always popped by W and O.
The induction proving (1) now also proves that each call returns in
finite time. A positive result at the root treats the spare as an
operand. C then sees zero beyond its separator and halts. A zero result
pops the spare and begins the next trial.

## Trial preparation

Start in E with $w$ ones and no more live data, initially $w=0$.
All three preparation copies use $e=0$.

1. On the first blank, E steps right and A writes 1 and returns left
   to K. This copies $s=w,L=1,u=0$, giving $F(w,2,w)$.
2. For middle length 2, F X V A K fills both separators. K crosses
   the remaining ones of the joined run of length $v=2w+4$. Copying
   with $L=u=0$ gives $F(v,1,v)$.
3. For middle length 1, F X V F fills both separators and reaches F
   on the first bit of the right run. This is precisely the position
   **just after K filled the separator** for $s=v+4,L=v-2,u=0$.
   In the numbering above, the separator filled by K would have been
   cell 3, the second bit of the right run. Both bits exist since
   $v\ge4$. The output is $F(v+4,v-1,v+4)$.

Consequently each trial computes $Z(v+3,v)$ with spare length $v+4$.
Failure gives $w'=v+2=2w+6$. Hence $2w+12=3k$ doubles from 12 and

$$
k=4,8,16,\ldots,\qquad p=3k-5,\quad t=3k-8,\quad
\text{spare length}=3k-4.
$$

## The first success and the time bound

### Row 5, column 8

At width $W=2^n\ge32$ write $F_a(r)=v_2(a\star_W 2^r)$ for $0\le r\le n$,
taking $v_2(W)=n$. The valuation of $a\star_W y$ is $F_a(v_2(y))$ for
positive representatives $y$. Indeed, divisibility by each $2^j$ is
a zero test in the projected table and depends only on the valuation
of $y$. Applying left distributivity to
$a\star_W(1\star_W 2^r)=(a+1)\star_W(a\star_W 2^r)$ gives

$$
F_{a+1}(F_a(r))=F_a(F_1(r)).
$$

At width 32 the entries in row 1 at columns 1, 2, 4 are 2, 12, 16,
and row 3 at column 2 gives 8. Their valuations persist by projection.
Write $b=F_1(4)$. Applying the identity successively gives

| $a$ | Inputs $r$ | Consequences |
|---|---|---|
| 1 | 0, 1, 2 | $F_2(1)=2,\ F_2(2)=4,\ F_2(4)=b$ |
| 2 | 1, 2 | $F_3(2)=4,\ F_3(4)=b$ |
| 3 | 0, 2 | $F_4(2)=3,\ F_4(4)=b$ |
| 4 | 2 | $F_5(3)=b$ |

Here $F_3(0)=2$ by the successor rule. Thus $5\star_W8$ vanishes iff
$1\star_W16$ vanishes. Both vanish at width 16 by the row-length bound
and at smaller widths by projection. Since periods are powers of two,
the first nonzero order for either test is exactly $q(5)$ if it exists.

### Which width the machine tests

The first two $t$ values are 4 and 16, so both trials return zero.
For $k\ge16$, $C(t)=4k$. By (1) the trial tests whether
$(k+5)\star_{4k}(k+8)$ is nonzero.

Put $f(y)=k\star_{4k}y$. Its first period consists of two segments

$$
f(s)=k+s,\qquad f(k+s)=3k+s\qquad(1\le s\le k).
$$

Indeed, for $1\le s<k$ the period of row $k+s$ at width $2k$ is
at most $k-s$, hence at most $k/2$. On lifting to width $4k$ it
divides $k$. Starting with $f(1)=k+1$, the successor recurrence can
therefore read column $k+1$ as column 1 until $f(k)=2k$. Row $2k$
starts with $2k+1,\ldots,4k$ by the same recurrence, since each
intermediate row has period dividing $2k$. Thus $f(k+1)=3k+1$.
The rows $3k+s$ for $1\le s<k$ have periods dividing $k$, which
gives the second segment. The first zero occurs at $2k$.

Left distributivity and projection now give

$$
(k+5)\star_{4k}(k+8)
=f(5)\star_{4k} f(8)
=f(5\star_{4k}8)
=f(5\star_{2k}8).
$$

The last value vanishes exactly when $5\star_{2k}8$ vanishes. By the
[row-5 identity](#row-5-column-8), this is equivalent to
$1\star_{2k}16$ vanishing, or the first-row period being at most 16.
At widths through 16 this always holds. We test every larger power
of two, so halting is equivalent to the existence of $q(5)$.

On first success $2k=2^{q(5)}$. The row-5 entry projects to zero
at width $k$ and is nonzero at width $2k$, so it equals $k$. Thus
the active result is $4k-f(k)=2k$. When E starts counting the spare,
the active prefix has $2k-1$ ones. The two guards and one counter mark
bring the total to $2k+2$. Q crosses the separator and C halts on
the following zero, leaving all these ones in place. Older marks
further left can only increase the total.

During the final preparation copy of $s=3k-4$ source bits, J and S
each cross at least $i-1$ earlier bits on pass $i$, for $1\le i\le s$.
These scans alone take at least $s(s-1)>(2k)^2=4^{q(5)}$ steps.

### Counting repeated calls

We can get a much stronger bound from the successful trial. A small
row period forces the machine to evaluate the **same smaller call**
many times. The recursion on tape recomputes each occurrence.

Write $k=2^\ell$. Consider the diagonal calls $Z(p,p)$ for
$p=2k+r$ and $2\le r\le k-5$. At the root $p=3k-5$, the trial
starts at $Z(p,p-3)$. Since $2k<p-3<p<4k$, following the first
branch three times reaches $Z(p,p)$. Put $b=4k-p=2k-r$ and write

$$
x_j=Z(p,4k-j)\quad(0\le j\le b).
$$

Following the first recursive calls from $x_b$ reaches $x_0$.
On the way back, $x_{j+1}=Z(x_j,p-1)$. By (1), $x_j=0$ whenever
$j$ is a multiple of the period $\pi$ of row $2k-r$ at width $4k$.
Then $x_{j+1}=p-1$, so computing $x_{j+2}$ requires a call to
$Z(p-1,p-1)$. For distinct multiples $0\le j\le b-2$ these are
disjoint evaluations, each in the second branch at a different level
of the first-call chain.

Let $R=2^{\lfloor\log_2(r+1)\rfloor}$. At width $2k$ this row has
period at most $r$, hence at most $R$ since the period is a power of
two and $r+1<2R$. Lifting gives $\pi\mid 2R$. We can therefore take
$j=0,2R,\ldots,2k-2R$. These $k/R$ choices all leave room for the
two calls after $x_j$, since

$$
2k-2R\le 2k-r-2=b-2.
$$

Each child $Z(p-1,p-1)$ is again on the diagonal. Iterating down
through $r=2$ and reindexing by $u=r+1$ gives at least

$$
\prod_{u=3}^{k-4}\frac{k}{2^{\lfloor\log_2 u\rfloor}}
=2^{2k-3\ell-4}
=\frac{2^{2k}}{16k^3}
$$

disjoint evaluations of $Z(2k+1,2k+1)$. Indeed, over $1\le u<k$
the sum of the binary logarithms of the factors is
$\sum_{a=1}^{\ell}(2^a-1)=2k-2-\ell$. Removing the first two terms
subtracts $2\ell-1$ and removing the last three subtracts 3.

In each such evaluation, put $p=2k+1$. Increasing the second argument
from $2k+1$ to $4k$ takes $2k-1$ pushes. Every push makes a seeded
copy with source $p$ and middle length at least $2k$. On pass $i$
for $1\le i\le p$, N and K each cross $p-i+1$ source cells and
J and S each cross the $i-1$ cells already copied to the left.
P and D each scan the length of the middle. This costs at least
$2p^2+4kp\ge16k^2$ steps per push. Hence each evaluation takes at least

$$
(2k-1)\cdot16k^2>16k^3
$$

steps. Multiplication by the number of evaluations gives the claimed
strict bound $2^{2k}=2^{2^{q(5)}}$.

## Checking and reproducing the search

From this directory run `python3 verify.py`. It checks the table and
the two-cell extension, exercises 1,368 copies with different left
prefixes and compares 320 products against direct finite tables.
The first three blank-tape trials reach the following configurations.

| Steps | First run | Middle | Spare | Call |
|---:|---:|---:|---:|---|
| 337 | 8 | 3 | 8 | $Z(7,4)$ |
| 2,827 | 20 | 15 | 20 | $Z(19,16)$ |
| 15,365 | 44 | 39 | 44 | $Z(43,40)$ |

A separate test starts E on the first of three ones. This exercises
the real halt after 130,883 steps, with 142 ones including old marks.
The blank-tape conclusion rests on the proof above.

[The search](search.py) fixes the long scans and asks a SAT solver
to connect them by short paths on specified tape windows. Its default
instance has 4,539 variables and 226,005 clauses. With Kissat on the
path, run the following commands from this directory.

```sh
python3 search.py > search.cnf
kissat -q search.cnf > model.txt
python3 search.py --decode model.txt
```

Kissat returns exit code 10 for a satisfying assignment. The decoder
checks the clauses, replays the windows and prints a transition table.
The supplied table is one solution. Different solver choices may
return other solutions. The option `--extra` sets the number of extra
steps allowed per window. Use the same value for generation and decoding.
