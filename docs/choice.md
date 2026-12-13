# Adding Choice does not change the arithmetic consequences of WA₀

**Theorem.** For every sentence $\varphi$ of first-order arithmetic,

$$
\mathrm{ZF}+\mathrm{WA}_0\vdash\varphi
\quad\Longleftrightarrow\quad
\mathrm{ZFC}+\mathrm{WA}_0\vdash\varphi.
$$

In particular, the two theories are equiconsistent, answering the last
part of [Jeon's Question 7.3](https://arxiv.org/pdf/2101.07455#page=15).
They also prove exactly the same $\Sigma^0_1$ sentences. Thus either
both theories are **1-consistent** (all their $\Sigma^0_1$ theorems
are true in the standard natural numbers) or neither is.

Jeon points out a difficulty with extending the embedding $j$ to
a model in which Woodin's forcing has added Choice. At a limit
stage, the image of the filter may be too large for the available
closure. We use a **finite sequence of overlapping lifts**. Each new
source stage lies strictly below the previous target stage, so the
image we need to accommodate is small enough. The number of lifts
depends on the particular arithmetic proof we start with.

## 1. Reduction to a finite problem

Here $\mathrm{WA}_0$ adds a function symbol $j$ to the language of set
theory. It asserts that $j:V\to V$ is elementary for formulas in the
ordinary language of set theory, that it has a critical point

$$
\kappa=\min\{\alpha\in\mathrm{Ord}:j(\alpha)\ne\alpha\},
$$

and that bounded Separation holds in the expanded language. The
ordinary ZF schemes of Separation and Replacement apply to formulas
without $j$.

We will use bounded Separation in its equivalent form of
**amenability**. For every set $A$, the restriction
$j\mathbin{\upharpoonright}A$ is a set. Indeed, its graph can be
separated from $A\times j(A)$ by the bounded formula $y=j(x)$.
Conversely, for any fixed bounded formula, we can bound the arguments
at which it evaluates $j$ by sets, working from the outside in through
the bounded quantifiers. Replacing those uses of $j$ by set
restrictions then allows ordinary Separation.

Write $H_n$ for the assertion that an $n$-huge cardinal exists, and put

$$
\mathcal H=\mathrm{ZFC}+\{H_n:n=1,2,3,\ldots\}.
$$

Taranovsky's conservativity theorem and the note following it imply
that every arithmetic theorem of $\mathrm{ZFC}+\mathrm{WA}_0$ is a
theorem of $\mathcal H$. The result applies to $\Sigma_2$ sentences
in the set-theoretic Lévy hierarchy. This covers **all** arithmetic
sentences. We can existentially quantify over $\omega$ and the graphs
of addition and multiplication, specify $\omega$ as the least
nonzero limit ordinal and the operations by their recursion equations,
and bound every arithmetic quantifier by $\omega$.
See [Taranovsky, Theorem 6.4 and the following note](https://taranovsky.github.io/BTEE.html).

A proof in $\mathcal H$ uses only finitely many $H_k$. Taking $n$ at
least as large as their indices suffices, since $n$-hugeness implies
$k$-hugeness for $1\leq k\leq n$. Thus for each arithmetic theorem
$\varphi$ of $\mathrm{ZFC}+\mathrm{WA}_0$ there is a positive standard
integer $n$ such that

$$
\mathrm{ZFC}+H_n\vdash\varphi.
$$

It therefore suffices to prove the following claim.

> **Finite claim.** Given a countable model
> $(M,j)\models\mathrm{ZF}+\mathrm{WA}_0$ and a positive standard
> integer $n$, there is a model $N\models\mathrm{ZFC}+H_n$ whose
> arithmetic structure is isomorphic to that of $M$.

The models can be externally ill-founded and their natural numbers
can be nonstandard. Ranks, cardinalities and forcing relations are
computed inside the indicated model. We use *standard* for integers
of the external metatheory.

## 2. A smaller ground model with many supercompact cardinals

Fix $(M,j)$ and $n$ as in the claim. For externally standard integers
$i\geq 0$, put

$$
\kappa_0=\kappa,\qquad \kappa_{i+1}=j(\kappa_i),
\qquad
W=\bigcup_{i<\omega}V_{\kappa_i}^{M}.
$$

We take this union externally. This lets us work in a model in which
every ordinal lies below some $\kappa_i$, without using Replacement
for $j$ to collect the critical sequence into a set.

**The first rank.** The critical point is above $\omega^M$. Indeed,
$j$ fixes $\omega^M$ by definability, and the least moved ordinal
can be neither zero nor a successor. In particular $j$ fixes every
element of $\omega^M$, including the nonstandard ones.

In fact $j$ fixes $V_\kappa^M$ pointwise. Otherwise bounded
Separation collects the moved sets in this rank, and $M$ can choose
one of least rank, say $x$. Then $j(x)$ has the same rank as $x$.
Every possible member of either set has smaller rank and is fixed,
so elementarity gives $x=j(x)$.

Since $j$ preserves order and fixes all smaller ordinals, we have
$j(\kappa)>\kappa$. For $\alpha<\kappa$ there cannot be a cofinal map
$f:V_\alpha\to\kappa$ in $M$. Its image $j(f)$ would have the same
domain and the same values as $f$, yet be cofinal in
$j(\kappa)>\kappa$. This is the choiceless inaccessibility property
of $\kappa$. In particular, $V_\kappa^M\models\mathrm{ZF}$. To see
Replacement, compute the ranks of the outputs in $M$, relativizing
the defining formula to $V_\kappa$. If they were unbounded in
$\kappa$, extending the rank function by zero to some $V_\alpha$
containing the domain would give just such a cofinal map.
Elementarity gives the corresponding facts for every $\kappa_i$.

**The elementary chain.** For parameters in $V_\kappa$, applying $j$
to the assertion that a formula holds in $V_\kappa$ gives the same
assertion about $V_{\kappa_1}$ with the same parameters. Thus
$V_\kappa^M\prec V_{\kappa_1}^M$.

Here and below we can express elementarity between set structures
*inside* the model. Satisfaction for a set structure is defined by
a single formula of ordinary set theory. Applying $j$ to this formula
fixes every internal formula code, since these are natural numbers.
For a parameter tuple $t$ of any internally finite length $\ell$,
$j(\ell)=\ell$ and

$$
j(t)(i)=j(t)(j(i))=j(t(i))\qquad(i<\ell).
$$

This works even for nonstandard $\ell$. Hence $M$ itself sees the
first inclusion as elementary. Applying $j$ repeatedly to that
assertion and using the elementary chain theorem gives

$$
V_{\kappa_0}^M\prec V_{\kappa_1}^M
\prec V_{\kappa_2}^M\prec\cdots\prec W.
$$

Consequently $W\models\mathrm{ZF}$. On each rank in the chain, $j$
maps elementarily into the next, so its restriction to $W$ is an
elementary self-embedding. It remains amenable, since for $A\in W$
the graph of $j\mathbin{\upharpoonright}A$ belongs to $M$ and is
contained in $A\times j(A)$, a set of bounded rank in $W$.
Already $V_\kappa^M$ contains the entire arithmetic structure of $M$.

**Finding the forcing stages.** In $W$, the cardinal $\kappa$ is
extendible. Given $\alpha>\kappa$ in $W$, choose a standard $t$ with
$j^t(\kappa)>\alpha$. The required elementary embedding is

$$
j^t\mathbin{\upharpoonright}V_{\alpha+1}:
V_{\alpha+1}\longrightarrow V_{j^t(\alpha)+1}.
$$

Its critical point is $\kappa$. Composing finitely many set
restrictions supplied by amenability puts its graph in $W$, and
the satisfaction argument above gives internal elementarity.
This is the argument of [Jeon's Lemma 6.11](https://arxiv.org/pdf/2101.07455#page=14).

By elementarity every $\kappa_i$ is extendible in $W$. Extendibility
implies supercompactness in Woodin's choiceless sense. See
[Aguilera, Bagaria and Lücke, Definition 6.4 and the discussion following it](https://www.math.uni-hamburg.de/home/luecke/publications/exacting.pdf#page=35).

Since the $\kappa_i$ are externally cofinal, $W$ satisfies that
supercompact cardinals are unbounded. In fact, for every
$\kappa\leq\beta<\kappa_1$, the assertion that there is a supercompact
above $\beta$ reflects to $V_{\kappa_1}^M\prec W$. Its witness is
supercompact in $W$ by the same elementarity. This gives us as many
supercompact stages **between** $\kappa$ and $\kappa_1$ as we need.

If $W$ satisfies Choice, take $N=W$ and skip to Section 6. For
Sections 3–5 assume $W\models\neg\mathrm{AC}$.

## 3. Woodin's forcing and the lifting criterion

Let $\rho$ be the least infinite cardinal at which dependent choice
fails in $W$. Here $\mathrm{DC}_\eta$ allows successive dependent
choices for $\eta$ steps, with each choice allowed to depend on the
whole preceding sequence. Over ZF, Choice is equivalent to
$\mathrm{DC}_\eta$ for every infinite cardinal $\eta$.

Since $\rho$ is definable without parameters in $W$, we have
$j(\rho)=\rho$. If $\rho\geq\kappa$, then $\rho\geq\kappa_i$ for
every standard $i$, contradicting the definition of $W$. Hence
$\rho<\kappa$.

**Forcing facts.** We use Woodin's iteration up to supercompact
stages above $\rho$. Write $Q_s$ for the forcing up to stage $s$,
$G_s$ for a generic filter over $W$, and $G_r$ for its restriction
to an earlier stage $r$. For supercompact stages $\rho<s<t$ we
use the following properties.

* The iteration is defined uniformly, with $Q_s\subseteq V_s^W$.
  We identify earlier conditions with their trivial extensions.
  By elementarity $j(Q_s)=Q_{j(s)}$, and $j$ carries the restriction
  maps to the corresponding restriction maps.
* $V_s^{W[G_s]}\models\mathrm{ZFC}$. Every ground-model supercompact
  below $s$ remains supercompact in this rank.
* The iteration factors at $s$ as $Q_t\cong Q_s\ast\dot D_{s,t}$.
  The tail $D_{s,t}$ is $<s$-directed-closed in $W[G_s]$.
* Continuing to stage $t$ preserves the earlier rank, so
  $V_s^{W[G_t]}=V_s^{W[G_s]}$.

In Spoerl's notation the cardinal assigned by the iteration to a
supercompact stage $s$ is $s$ itself. Thus Theorem 44(iii) applies
at these stages and gives the factorization, directed closure and
rank preservation. See [Spoerl, Definition 43 and Theorem 44](https://diposit.ub.edu/server/api/core/bitstreams/7cf6497e-0aef-4e41-bc1c-a84ef0aa63f0/content#page=24).

For the presentation $Q_s\subseteq V_s^W$ and preservation of
supercompactness, see [Aguilera, Bagaria and Lücke, Theorem 6.6(i)–(iii) and its proof](https://www.math.uni-hamburg.de/home/luecke/publications/exacting.pdf#page=36).

We write $p\leq q$ when $p$ is stronger than $q$. A set of conditions
is **directed** if any two have a common stronger member of that set.
A forcing is **$<s$-directed-closed** if every directed set of size
less than $s$ has a common lower bound. Both the set and its size
bound must be available in the model where we invoke closure.

**Lifting criterion.** Write $j[G]=\{j(p):p\in G\}$ for a pointwise
image. Suppose $G$ and $G'$ are generic over $W$ for $P$ and $j(P)$,
respectively. If $j[G]\subseteq G'$, the map

$$
j^*:W[G]\longrightarrow W[G'],\qquad
j^*(\tau_G)=j(\tau)_{G'}
$$

is an elementary embedding extending $j$. Indeed, if $p\in G$ forces
a formula about some names, then $j(p)\in G'$ forces the same formula
about their images. Apply the truth lemma first to equality of names
to see that the map is well-defined, then to arbitrary formulas and
their negations to obtain elementarity. On check names we have
$j(\check x)=\check{j(x)}$. Section 7 explains the interpretation
of names for externally ill-founded models.

## 4. The overlapping-lift lemma

**Lemma.** Suppose $a,b$ are supercompact stages with

$$
a<b<c=j(a)<d=j(b).
$$

Given a $Q_c$-generic $G_c$ satisfying $j[G_a]\subseteq G_c$, we can
extend it to a $Q_d$-generic $G_d$ satisfying $j[G_b]\subseteq G_d$.

**Proof.** Since $b<c$, the generic $G_c$ already determines $G_b$.
For each $p\in G_b$ we must arrange that $j(p)$ belongs to $G_d$.
Factor $Q_b$ at $a$. Applying $j$ to this factorization gives a
factorization of $Q_d$ at $c$. Writing $\dot r_p$ for the name of
the tail of $p$, we get

$$
\begin{aligned}
p    &\longmapsto (p\mathbin{\upharpoonright}a,\ \dot r_p),\\
j(p) &\longmapsto (j(p\mathbin{\upharpoonright}a),\ j(\dot r_p)).
\end{aligned}
$$

Since $p\mathbin{\upharpoonright}a\in G_a$, the first coordinate
of $j(p)$ already lies in $G_c$ by hypothesis. Its second coordinate
therefore evaluates to a condition in the target tail $D_{c,d}$.
We need a tail generic containing every member of

$$
B=\{j(\dot r_p)_{G_c}:p\in G_b\}.
$$

We check the three hypotheses needed to find a common lower bound.

1. **$B$ is a set in $W[G_c]$.** In $W$, form the set of names
   $S=\{\dot r_p:p\in Q_b\}$ from the factorization map. Amenability
   gives $J=j\mathbin{\upharpoonright}S\in W$. Thus the function
   $p\mapsto J(\dot r_p)_{G_c}$ on $G_b$ is defined in $W[G_c]$
   using only set parameters. Its range is $B$.

2. **$B$ has size less than $c$ in $W[G_c]$.** We have
   $G_b\subseteq Q_b\subseteq V_b^W$. Hence $G_b$ has rank at most
   $b<c$ in $W[G_c]$. The rank $V_c^{W[G_c]}$ satisfies ZFC, so it
   contains a surjection $f:\eta\twoheadrightarrow G_b$ for some
   ordinal $\eta<c$. Composing $f$ with the function in step 1 gives
   a surjection from $\eta$ onto $B$ in $W[G_c]$.

3. **$B$ is directed.** For $p,q\in G_b$ choose $r\in G_b$ with
   $r\leq p,q$. Then $j(r)\leq j(p),j(q)$. In the two-step order,
   the first coordinate of $j(r)$ forces its tail to extend both
   other tails. That coordinate belongs to $G_c$, so the three
   evaluated conditions satisfy the same inequalities in $D_{c,d}$.

By $<c$-directed closure, there is a condition $q^*\in D_{c,d}$
below every member of $B$. This is the **master condition**.

Now use external countability of $W[G_c]$ to choose a tail generic
$H$ containing $q^*$, by meeting the dense sets one by one. Upward
closure gives $B\subseteq H$. Combining $G_c$ and $H$ gives $G_d$.
Both coordinates of every $j(p)$ for $p\in G_b$ meet the membership
criterion for this two-step generic, proving $j[G_b]\subseteq G_d$.
$\square$

The strict overlap $b<c$ does two jobs. It makes $G_b$ available
before we choose $H$, and it supplies the **internal** size bound
needed for the master condition. External countability enters only
after we have that condition.

## 5. Arranging enough overlaps

We want the source of the lift to contain every subset of
$\mathcal P(\kappa_n)$. It suffices to reach a supercompact stage
strictly above $\kappa_n$.

For example, when $n=1$ choose $\kappa<s_2<s_1<\kappa_1$. Then

$$
\kappa<s_1<\kappa_1<j(s_2)<j(s_1).
$$

The first lift moves the source from $\kappa$ to $s_1$ and the
target from $\kappa_1$ to $j(s_1)$. The second can now move the
source to $j(s_2)$, past $\kappa_1$ but still below $j(s_1)$.

In general, put $m=n+1$ and choose supercompact cardinals of $W$
in the order

$$
\kappa<s_m<s_{m-1}<\cdots<s_1<\kappa_1,
$$

and define

$$
a_0=\kappa,\qquad a_i=j^{i-1}(s_i)\quad(1\leq i\leq m).
$$

Each $a_i$ is supercompact. For $1\leq i\leq m$ we have

$$
a_{i-1}<a_i<j(a_{i-1})<j(a_i).
$$

For $i=1$ this follows from $\kappa<s_1<j(\kappa)$. For $i\geq2$,
the bounds $\kappa<s_i<\kappa_1$ place $a_i$ strictly between
$\kappa_{i-1}$ and $\kappa_i$, hence above $a_{i-1}$. The descending
order of the $s_i$ gives the crucial overlap

$$
a_i=j^{i-1}(s_i)<j^{i-1}(s_{i-1})=j(a_{i-1}).
$$

The last inequality in the chain follows by applying $j$ to
$a_{i-1}<a_i$.

Start with any $Q_{\kappa_1}$-generic $G_{\kappa_1}$. Since $j$
fixes every condition of $Q_\kappa\subseteq V_\kappa^W$, we have
$j[G_{a_0}]\subseteq G_{j(a_0)}$. Apply the lemma successively to

$$
(a_0,a_1),\ (a_1,a_2),\ \ldots,\ (a_{m-1},a_m).
$$

Writing $a=a_m$, we arrive at

$$
j[G_a]\subseteq G_{j(a)},\qquad
a=j^n(s_{n+1})>j^n(\kappa)=\kappa_n.
$$

Choose a further supercompact stage $\delta>j(a)$ and extend the
generic to $G_\delta$. Put

$$
N=V_\delta^{W[G_\delta]}.
$$

Woodin's theorem gives $N\models\mathrm{ZFC}$. By the lifting
criterion we have $j^*:W[G_a]\to W[G_{j(a)}]$. It sends the set
$V_a^{W[G_a]}$ to $V_{j(a)}^{W[G_{j(a)}]}$. Rank preservation
identifies these two ranks with those in $N$, so restricting the
lift gives

$$
e:V_a^N\longrightarrow V_{j(a)}^N.
$$

**Why the graph belongs to $N$.** Take a $Q_a$-name in $W$ for
$V_a^{W[G_a]}$ and let $S$ be the set of names occurring as first
coordinates of pairs in that name. Every element of the rank has a
representative in $S$. By amenability $J=j\mathbin{\upharpoonright}S$
belongs to $W$. We can therefore form in $W[G_\delta]$ the set

$$
\bigl\{(\tau_{G_a},J(\tau)_{G_{j(a)}}):
          \tau\in S,\ \tau_{G_a}\in V_a^N\bigr\}.
$$

This is the graph of $e$, since the lifting criterion guarantees
independence of representatives. Its rank is below $\delta$ because
both $a$ and $j(a)$ are below the limit ordinal $\delta$.

**Why $N$ sees $e$ as elementary.** The lift agrees with $j$ on
ordinals and fixes every natural number. Apply it to the satisfaction
relation for the source rank. As in Section 2, for every internally
finite tuple $t$ of parameters we have $j^*(t)(i)=e(t(i))$ at each
index $i$. Thus both the formula code and the entire assignment of
parameters are handled correctly, even for nonstandard lengths.
The satisfaction relations for these set structures are absolute
to the further forcing extension (Section 7). They also belong to
$N$, since their ranks are bounded below $\delta$, and satisfy
the same recursive clauses there. Hence $N$ satisfies that $e$ is
elementary, with critical point $\kappa$ and
$e(\kappa_i)=\kappa_{i+1}$ for $i<n$.

## 6. Recovering an $n$-huge cardinal

In the forcing case, Section 3 applied at $\delta$ tells us that
$\kappa_0,\ldots,\kappa_n,a$ are still supercompact in $N$, hence
inaccessible. In the case where $W$ already satisfies Choice, take

$$
N=W,\qquad a=\kappa_{n+1},\qquad
e=j\mathbin{\upharpoonright}V_a^W.
$$

Section 2 supplies this set embedding and the same cardinal properties.
In either case we now work inside $N$ with an elementary embedding
$e:V_a^N\to V_{j(a)}^N$ whose critical point is $\kappa$ and which
sends each $\kappa_i$ to $\kappa_{i+1}$ for $i<n$.

Let $\lambda=\kappa_n$. The seed $z=e[\lambda]$ is the set of
values $e(\alpha)$ for $\alpha<\lambda$. Define

$$
U=\{X\subseteq\mathcal P(\lambda):z\in e(X)\}.
$$

All power sets here are computed in $N$. Since $a$ is inaccessible
and $\lambda<a$, every such $X$ is in the domain of $e$. The seed
$z$ belongs to its target rank, and $U$ is a set in $N$.

* **Ultrafilter.** The seed $z$ lies in
  $e(\mathcal P(\lambda))=\mathcal P(e(\lambda))$ as computed in
  the target rank. Elementarity preserves intersections and
  complements, so testing whether $z\in e(X)$ defines an
  ultrafilter on $\mathcal P(\lambda)$.
* **$\kappa$-complete.** If $\mu<\kappa$ and $X_\xi\in U$ for
  $\xi<\mu$, then $e(\mu)=\mu$ and $e$ fixes each index.
  Hence $z$ belongs to the image of $\bigcap_{\xi<\mu}X_\xi$.
* **Fine.** For each $\alpha<\lambda$, the set
  $\{x\subseteq\lambda:\alpha\in x\}$ belongs to $U$, since
  $e(\alpha)\in z$.
* **Normal.** Suppose $f$ is defined on a set $X\in U$ and
  $f(x)\in x$ for every $x\in X$. Then $e(f)(z)\in z$, so it
  equals $e(\alpha)$ for some $\alpha<\lambda$. Therefore
  $\{x\in X:f(x)=\alpha\}\in U$.

All the sequences and functions in these checks have rank at most
$\lambda$ plus a fixed finite number, hence below $a$.

For each $i<n$, put

$$
A_i=\{x\subseteq\lambda:
       \operatorname{otp}(x\cap\kappa_{i+1})=\kappa_i\},
$$

where $\operatorname{otp}$ denotes order type. Since $e$ preserves
the ordinal order,

$$
z\cap e(\kappa_{i+1})=e[\kappa_{i+1}],
\qquad
\operatorname{otp}(e[\kappa_{i+1}])
=\kappa_{i+1}=e(\kappa_i).
$$

For the first equality, $e(\alpha)<e(\kappa_{i+1})$ holds exactly when
$\alpha<\kappa_{i+1}$. The second uses the order isomorphism
$e\mathbin{\upharpoonright}\kappa_{i+1}$ onto its range. Thus
$z\in e(A_i)$, and $A_i\in U$.

The ultrafilter characterization of $n$-hugeness says precisely
that a $\kappa$-complete fine normal ultrafilter with these
concentration properties, for cardinals
$\kappa=\kappa_0<\cdots<\kappa_n=\lambda$, witnesses that
$\kappa$ is $n$-huge. See
[Corazza, Definition 2.1](https://www.impan.pl/shop/en/publication/transaction/download/product/88640#page=4).
Consequently $N\models H_n$.

## 7. Why arithmetic survives

The passage from $M$ to $W$ retained the entire arithmetic structure
of $M$. In the forcing case it remains to check that $W[G_\delta]$
has the same arithmetic. The final rank cut then retains it too.

For a countable $A\models\mathrm{ZF}$, a forcing $P\in A$ and an
$A$-generic filter $G$, construct $A[G]$ from the internal $P$-names
by identifying

$$
\tau\sim_G\nu
\quad\Longleftrightarrow\quad
\exists p\in G\ \bigl(A\models p\Vdash_P\tau=\nu\bigr).
$$

Define membership between equivalence classes in the same way,
using $p\Vdash_P\tau\in\nu$. These definitions use $A$'s internal
atomic forcing relations and make sense even if the names are
externally ill-founded. The forcing theorem gives the truth lemma
for each standard formula. In particular, the interpretation of a
name $\tau$ by the valuation operation inside the extension agrees
with its equivalence class $[\tau]_G$. This follows from the ZF
forcing identity

$$
\mathbf 1_P\Vdash_P
\operatorname{val}(\check\tau,\dot G)=\tau.
$$

This justifies the evaluations of whole sets of names in Sections 4
and 5. In a further extension the earlier evaluations agree by
absoluteness of the valuation recursion.

The same reasoning applies to satisfaction for set structures.
ZF proves that forcing adds no finite tuples of elements of a
ground-model set, by induction on the length inside the ground
model. Thus the formula codes and assignments used by the
satisfaction recursion are the same in both models. The old
satisfaction relation still obeys the recursive clauses, so by
uniqueness it is also the new one.

The check-name map

$$
m\longmapsto[\check m]_G
$$

is an isomorphism from the arithmetic structure of $A$ onto that
of $A[G]$. For surjectivity, let $[\tau]_G$ be a natural number in
the extension. Some $p\in G$ forces $\tau\in\check\omega$. Below
$p$, conditions forcing $\tau=\check m$ for some $m\in\omega^A$
are dense. Genericity therefore supplies such an $m$, including
when $m$ is nonstandard. The check-name map preserves equality,
zero, successor, addition and multiplication.

Thus in both cases $N\models\mathrm{ZFC}+H_n$ has the same arithmetic
as $M$. This proves the finite claim.

## 8. Equality of arithmetic consequences

Suppose $\mathrm{ZFC}+\mathrm{WA}_0\vdash\varphi$ for an arithmetic
sentence $\varphi$. By Section 1, choose $n$ with
$\mathrm{ZFC}+H_n\vdash\varphi$. If $\mathrm{ZF}+\mathrm{WA}_0$
failed to prove $\varphi$, completeness and the downward
Löwenheim–Skolem theorem would give a countable model

$$
(M,j)\models\mathrm{ZF}+\mathrm{WA}_0+\neg\varphi.
$$

The finite claim gives a model $N\models\mathrm{ZFC}+H_n$ with
the same arithmetic as $M$. Then $N\models\neg\varphi$, contradicting
$\mathrm{ZFC}+H_n\vdash\varphi$. The reverse implication follows
because $\mathrm{ZFC}+\mathrm{WA}_0$ extends $\mathrm{ZF}+\mathrm{WA}_0$.
$\square$

The argument establishes equality of arithmetic consequences and
equivalence of 1-consistency in the external metatheory. Proving the
arithmetically formalized equivalence in a specified weak theory such
as PA would require a further formalization.
