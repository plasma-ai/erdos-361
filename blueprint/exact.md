# The eventual exact formula and the square-root correction

Let $F(E,n)$ be the largest size of a subset of $\{1,\ldots,E\}$ with
no subset summing to $n$. Each member is available once. Write
$f_c(n)=F(\lfloor cn\rfloor,n)$ and let $L_c(n)$ be the explicit
[leading coefficient](proof.md#10-the-explicit-coefficient-for-every-cutoff).

For every fixed real $c>0$, the [arithmetic tables](counts.md) give
$f_c(n)$ exactly for all sufficiently large positive integers $n$.
The entries use floors, square roots, divisibility and a finite number
of comparisons at each $c$. No entry requires a search over avoiding
sets. The threshold can depend on $c$ and the proof gives no numerical
test for having reached it. When $c\ge1$ the [pairing argument](proof.md)
already works for every positive $n$.

For $0<c<1/2$ put $k=\lfloor1/c\rfloor$. The same proof gives

$$
f_c(n)=nL_c(n)+
\mathbf 1_{\{L_c(n)=c-1/(k+1)\}}\sqrt{2(1-kc)n}+O_c(1).
$$

For $c\ge1/2$ the difference $f_c(n)-nL_c(n)$ is bounded. At a
reciprocal the displayed square root also vanishes.

## Four comparison targets

This part covers four of the fourteen comparison targets. The
[statements](../Challenge.lean) and [proofs](../Solution.lean)
use the namespace `Erdos361`.

| Theorem | Scope |
| --- | --- |
| [`all_targets`](#an-exact-recurrence-for-every-target) | The value of $f_c(n)$ for each $c>0$ and every $n$, including zero |
| [`reciprocal_exact`](#reciprocal-cutoffs) | Both conventions at $n/k$, eventually for each fixed positive integer $k$ |
| [`eventual_exact`](counts.md) | The direct arithmetic formula, eventually for each fixed real $c>0$ |
| [`square_root_bound`](#the-square-root-term) | One bound on the two-term error for all sufficiently large $n$ at each such $c$ |

The [combined theorem](../Erdos361/Exact/DirectFormula.lean)
`Reciprocal.direct_formula` proves the last two claims together.
The public definitions `Counts.directValue` and `Counts.squareRootCorrection`
in [Challenge.lean](../Challenge.lean) also appear in
[Solution.lean](../Solution.lean). They are definitionally equal to
`Reciprocal.directValue` and `Reciprocal.squareRootCorrection`, respectively,
including the rounding and tie cases. Lean proves both identities by
`rfl` in `Counts.directValue_eq` and `Counts.squareRootCorrection_eq`.

## An exact recurrence for every target

The [finite search](../Erdos361/Exact/ExactSearch.lean) applies without
knowing the eventual threshold. For integer endpoint $E$ and target $n$,
process $E,E-1,\ldots,1$ in descending order. Keep the count of chosen
terms and the set $S$ of their subset sums at most $n$. Start with
count zero and $S=\{0\}$. For each $x$ compare the branch that skips $x$
with the branch that increments the count and replaces $S$ by

$$
S\cup\{x+y:y\in S,\ x+y\le n\}.
$$

A branch with $n\in S$ returns zero, since adding more elements
cannot restore avoidance. At the end a surviving branch returns its
count. Taking the larger value at each split gives `Exact.finiteMaximum E n`.

For the proof, the update preserves the reachable sums because a subset
either omits $x$ or contains it once. Discarding larger sums is safe
since all later terms are positive. Induction on the remaining endpoint
shows that the result is at most $b$ exactly when every avoiding
extension has size at most $b$. At the initial state this proves
[`finiteMaximum_eq`](../Erdos361/Exact/ExactSearch.lean). For $n=0$
the empty subset already sums to zero, so no set qualifies. The Lean
definition gives $f_c(0)=0$ for this empty family.

Substituting $E=\lfloor cn\rfloor$ gives the equality of functions
in [`Erdos361.all_targets`](../Solution.lean). The
[statement check](../scripts/StatementCheck.lean) proves that the Formal Conjectures
definition `subsetSumAvoidanceNumber c` equals `maximumSizeReal c` and
applies `all_targets` to prove `StatementCheck.erdos_361`.
The recurrence can take exponential time. Its inputs are integers.
Forming the endpoint from an arbitrary real $c$ is a separate
noncomputable operation in Lean.

## Two different roundings

For $0<c<1$ write $s=\min(c,1-c)$ and $h=\lfloor n/2\rfloor$. The
two counts use different prefixes of the integers.

- At $s$ take $M=\lfloor sn\rfloor$ and compute $F(M,n)$.
- At $1-s$ take $N=n-\lfloor(1-s)n\rfloor-1=\lceil sn\rceil-1$
  and compute $F(n-N-1,n)$.

When $sn$ is integral, $N=M-1$. Also, the cost of admitting an
exceptional term can differ between the two columns. An avoiding set
$A\subseteq[1,n-N-1]$ has a prefix $C=A\cap[1,N]$ satisfying

$$
|A|\le |C|+h-N.
$$

Indeed $[N+1,n-N-1]$ consists of complementary pairs and, for even $n$,
the singleton $n/2$. The gap in this bound counts unoccupied pairs
and a possible missing singleton. In some cases an extra prefix term
forces such a gap. The exact reflection identity for submonoids in
[Section 10.3](proof.md#103-repetitions-and-reflection) allows
repetitions and so cannot determine this correction for distinct
terms. [Pair bound](../Erdos361/Exact/OuterPairs.lean) ·
[Forced empty pairs](../Erdos361/Exact/OuterHigh.lean)

## From density to an exact count

Each row supplies a construction. For the converse, suppose arbitrarily
large targets admit a larger avoiding set. In the reflected column
subtract the allowance $h-N$ first. The prefix must then be large
enough to compete with every available row of the corresponding table.

**Keep a subset.** The [good-core argument](proof.md#9-reciprocal-cutoffs)
gives an additive submonoid $S\subseteq\mathbb N$ omitting $n$ and
containing all but $o(n)$ members of the chosen prefix $C$. To see how the loss
arises, fix $m$ and discard the terms up to $n/m$ and the centers
of fewer than $m$ disjoint pairs with that midpoint. A representation
of $n$ by the retained terms would use at most $m$ terms. Replacing
repeated centers by unused endpoints makes them distinct, violating
avoidance in the original set. Roth's theorem bounds the loss from
discarding centers by $o_m(n)$. First choose $m$ large and then let
$n$ grow. Keeping the actual surviving subset allows one to transfer
bounds on missing sites back to the original prefix.
[Core](../Erdos361/Exact/MonoidCore.lean) ·
[Limiting profile](../Erdos361/Exact/CoreProfile.lean)

**Classify equality.** Write $x$ for the least positive element of $S$.
Pass to limits of $x/n$ and $|S\cap[1,tn]|/n$, denoted by $a$ and
$P(t)$. Lean uses an ultrafilter on the putative counterexamples.
The [window identity](proof.md#104-counting-a-submonoid) counts the
elements in $(Y-x,Y]$ by occupied residues modulo $x$ when $Y\ge x$.
If a sum of representatives is less than $n+x$ and congruent to $n$
modulo $x$, copies of $x$ complete the sum to $n$. Thus suitable
sumsets omit the target residue. Quotienting by their stabilizers
and applying Kneser's theorem constrains the occupied residues.

For the exact count one needs the consequences of *equality* in the
density estimates. For example, if $P(s)-P(t)=s-t$ with $t<s$, the
interval $(tn,sn]$ has only $o(n)$ missing sites in the monoid.
If the prefix and the monoid both have mass $P(s)$ in the limit, they
differ in only $o(n)$ sites by the core inclusion. The same interval
is therefore almost full in the prefix. There are corresponding
arguments for residue classes.

**Count with the original avoidance condition.** A local upper bound
takes a hypothesis on the number of holes in the required sites and
bounds the size of the entire avoiding set, including terms outside
those sites. The classification supplies the hole bound for at least
one case, and that case rules out the proposed counterexample.
Where several shapes tie at first order one must still check each
local bound. The proof only needs enough information to bound the size.
It does not assert uniqueness of the maximizing set.

## Reciprocal cutoffs

[Cinna Davis's project](https://itsdavis.com/solved-conjectures/results/erdos-361-critical/)
credits OpenAI Codex with developing its argument.
[Theorem 1 of the integer-cutoff proof](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9ce6420e28ffe3ad8ca42cd1f5d04a047f/results/erdos-361-critical/PROOF.md#1-exact-results)
gives the two counts below for each fixed $k\ge2$.
The [`reciprocal_exact` target](../Solution.lean) uses
[`Reciprocal.davis_exact`](../Erdos361/Exact/ReciprocalExact.lean)
for the strict endpoint $E=\lfloor(n-1)/k\rfloor$ and the inclusive
endpoint $E=\lfloor n/k\rfloor$. For $k=1$ both counts are
$\lfloor n/2\rfloor$ by pairing.

[Theorem 2](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9ce6420e28ffe3ad8ca42cd1f5d04a047f/results/erdos-361-critical/PROOF.md#L39-L51)
also gives a local formula for each fixed $k\ge2$. It asserts the
existence of $\varepsilon_k>0$ and $E_k$ such that the formula holds for
every integer endpoint $E\ge E_k$ with $|n/E-k|<\varepsilon_k$.
The width and threshold are unspecified. This uniform statement allows
the ratio to vary with $n$. The `reciprocal_exact` target concerns the
two endpoints in Theorem 1, while `eventual_exact` fixes $c$ and
covers every positive real cutoff. The interval bounds below have
their own proofs in Lean.

Fix $k\ge2$ and let $q$ be the least positive integer not dividing $n$.

**If $q\le k$**, take all multiples of $q$ through $E$. For
$b=n\bmod q$ adjoin $b-1$ integers congruent to $1$ and $q-b-1$
integers congruent to $-1$ modulo $q$. The extra terms fit for large
$n$. The possible signed counts range from $b+1-q$ through $b-1$,
missing $b$ modulo $q$. This gives $\lfloor E/q\rfloor+q-2$.
Conversely, a competing good core has gcd at most $q$ by counting
multiples. A smaller gcd divides $n$, so Lev's interval bound and
the good-core property would represent $n$. Hence the core supplies
a dense set of multiples of $q$. Each successive nonmultiple $x$ adds
a new subset sum modulo $q$ until the target residue appears. Otherwise
the residues already attained would be invariant under translation by
$x$, hence contain the subgroup generated by $x$. That subgroup contains
the target residue since $\gcd(x,q)<q$ divides $n$. Thus $q-1$ such
terms would suffice to hit the target residue. Their sum is at most
$(q-1)E$, leaving room for distinct multiples to complete the sum to
$n$. This forces at most $q-2$ extra terms.
[Signed construction](../Erdos361/Exact/ResidueLower.lean) ·
[Residue growth](../Erdos361/Exact/ResidueUpper.lean) ·
[Completion](../Erdos361/Exact/DenseCompletion.lean) ·
[Off-critical bound](../Erdos361/Exact/OffCritical.lean)

**If $q>k$**, set $T=n/k$, $r=k+1$ and
$D=\lfloor(n-\binom r2)/r\rfloor$. Since $k\mid n$, the set
$[1,k-1]\cup[D+1,T-1]$ fits both cutoffs. Its $k$ largest terms and
all small terms sum to $n-k$ for large $n$. The $r$ smallest terms
of the upper interval already sum to more than $n$. Its size is
$T-D+k-2$. It suffices to prove the upper bound at $E=T$.
[Interval construction](../Erdos361/Exact/IntervalLower.lean)

At this density a positive limiting minimum forces the interval
case. A prefix of gcd $k+1$ gives the multiples case. The remaining
case reduces to $a=0$ and gcd one. Here the modular argument improves
the density bound whenever no suitable quotient has at most two
occupied residues. To obtain the improvement, pair nested residue
sets at endpoints $Y,Z$ with $Y+Z\le T$. Their sumset lies among
the residues through $T$. Applying Kneser's inequality to this sumset
together with $k-1$ copies of the full residue set gives a saving on
a positive fraction of the window pairs. Summing the savings
contradicts the required density. Identifying the two residues leaves
the multiples case or a mixed case with multiples of $k+2$ and terms
congruent to $-n$ modulo $k+2$ above $n/(k+1)$.
[Reduction](../Erdos361/Exact/CriticalProfile.lean) ·
[Projection](../Erdos361/Exact/RigidZero.lean) ·
[Two classes](../Erdos361/Exact/RigidTwo.lean) ·
[Three finite bounds](../Erdos361/Exact/Critical.lean)

The [complementary reciprocal](../Erdos361/Exact/ComplementExact.lean)
uses its own rounding argument. In particular, when $q>k\ge3$ and
$k+1$ is odd, remainders one and two modulo $k+1$ allow one more term
than rounding the start of the interval up would give.

## Open bands and equality cases

[Davis's uniform Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/bb85c957b5aed5b8ac713c5df6b057b7c2a65bef/research/erdos-361/PROOF.md) gives both multiples counts here.
For an integer endpoint $E$ it assumes
$(q-1+\eta)E\le n\le E(\log E)^2$, where
$\eta=\exp(-a(\log E)^{1/9})$ for an absolute $a>0$.
For fixed $s>0$ with $(q-1)s<1$, only finitely many $q$ occur and
each has $q-1<1/s$. Since $n/E\to1/s$ for both $E=M$ and $E=N$,
these inequalities hold eventually. For the reflected count the
additional condition $2N+1\le n$ follows from $s\le1/2$ and
$N=\lceil sn\rceil-1$.

The short rule $(q-1)s<1$ gives the multiples count in the lower
column. In the reflected column one can take the multiples through
$N$ and then, for each $N<y\le h$, choose $y$ if $q\mid y$ and
$n-y$ otherwise. A nonmultiple in this set is at least $n/2$ and
its complement is a nonmultiple. No two distinct such terms fit in
a sum to $n$, and one alone cannot be completed by multiples.
The matching upper bound gives $h-N+\lfloor N/q\rfloor$.
[Witness](../Erdos361/Exact/OuterWitness.lean) ·
[Both columns](../Erdos361/Exact/OuterExact.lean) ·
[Common threshold](../Erdos361/Exact/OuterReal.lean)

Consider next $1/(k+1)<s<1/k$ with $k\ge6$ and every integer
through $k+1$ dividing $n$. The [outer table](counts.md#open-bands-below-one-sixth)
has four kinds of rows. Write $r=k+1$ and
$J=(k+3)/(r(r+1))$. After subtracting $h-N$ on the reflected side,
the possible leading coefficients in the two columns agree.

| Required sites through a prefix endpoint $E$ | Coefficient | Local proof |
| --- | --- | --- |
| $(n/r,E]$ | $s-1/r$ | [Interval](../Erdos361/Exact/OuterActive.lean) |
| $(n/(r+1),n/r]$ | $1/(r(r+1))$ | [Plateau](../Erdos361/Exact/OuterPlateau.lean) |
| Multiples of a composite $q$ | $s/q$ | [Prime power](../Erdos361/Exact/OuterPower.lean) |
| Multiples of an eligible prime $p$ | $(2s-1/(p-1))/p$ | [Prime ramp](../Erdos361/Exact/OuterPrime.lean) |

For the last row, the ramp also uses the residue $-n\bmod p$ above
$n/(p-1)$. The local upper bound needs density only among the multiples.
Indeed the eligible terms in the second class have the form $pi-n$
with $n/(p-1)<i\le(E+n)/p$. This accounts for the difference of floors
in the [count $B_p(E)$](counts.md#common-counts-in-open-bands).
The adjustment for distinct summands depends on whether
$n/(p-1)$ is integral or half-integral.

The [classification](../Erdos361/Exact/OuterProfile.lean) separates the
gcd case and [large least elements](../Erdos361/Exact/OuterLarge.lean).
For smaller minima the [first four bands](../Erdos361/Exact/OuterLow.lean)
and [indices at least ten](../Erdos361/Exact/OuterSparse.lean) reduce
to [two residue classes](../Erdos361/Exact/OuterTwo.lean), with a
[separate order-eleven argument](../Erdos361/Exact/OuterFirstEleven.lean)
for $k=9$ and $11\nmid n$. The two interval slopes agree at $s=J$.
When $k$ is even and $k+2\mid n$, the odd sites of $(n/(k+2),E]$
can also attain this limiting density there. The
[odd progression bound](../Erdos361/Exact/OuterTableOdd.lean)
controls it by the interval ending at the cutoff in the lower column
and by the plateau in the reflected column.

Each [local estimate](../Erdos361/Exact/OuterTableLocal.lean) works
with a positive tolerance for the fraction of missing sites. Take
the smallest tolerance over the finite row list. The
[stability theorem](../Erdos361/Exact/OuterStable.lean) works for any
integer endpoints $E/n\to s$. Apply it once with $E=M$ and again with
$E=N$. The local bounds now give the [two exact maxima](../Erdos361/Exact/OuterTableExact.lean).

## Middle intervals

For $1/6\le s\le1/2$ the number of bands is fixed. Several residues
of one prime can contribute to a ramp, or two or three intervals
can occur together. The table shows the case split in
[`sixthCounts`](../Erdos361/Exact/SixthDirect.lean) and
[`middleDirectCounts`](../Erdos361/Exact/MiddleDirect.lean).
Every row supplies both cutoffs and the corresponding error estimates.

| Smaller cutoff | Proof of the counts |
| --- | --- |
| $1/6,1/5,1/4$ | [Reciprocal](../Erdos361/Exact/ReciprocalExact.lean) and [complement](../Erdos361/Exact/ComplementExact.lean) |
| $1/6<s<1/5$ | [Fifth band](../Erdos361/Exact/FifthTable.lean) |
| $1/5<s<37/150$ | [Fourth band](../Erdos361/Exact/FourthTableComplete.lean) |
| $37/150\le s<1/4$ | [Last interval of the fourth band](../Erdos361/Exact/FourthSevenReal.lean) |
| $1/4<s<8/27$ | [First plateau and order seven](../Erdos361/Exact/EarlyTable.lean) |
| $8/27\le s<3/8$ | [Both sides of one third](../Erdos361/Exact/ThirdRange.lean) |
| $3/8\le s<2/5$ | [Two intervals and order eleven](../Erdos361/Exact/EighthTable.lean) |
| $2/5\le s\le1/2$ | [Upper table](../Erdos361/Exact/MiddleClosed.lean) |

Two examples illustrate why the equality cases matter.

- At $s=7/30$ on multiples of $60060$, the interval ending at $M$
  and the plateau both have density $1/30$ in the prefix. The
  [lower count](../Erdos361/Exact/FourthTableDefs.lean) has a growing
  triangular correction from the interval. In the reflected column
  $N=7n/30-1$, so the plateau gives $h-N+n/30+1=h-n/5+2$,
  one more than the interval. The [profile classification](../Erdos361/Exact/FourthProfile.lean)
  and [finite bounds](../Erdos361/Exact/FourthTable.lean) cover this tie.
- At $s=37/84$ on multiples of $4620$, the prefix densities of three
  bands and a single interval both equal $3/28$. The interval wins
  below by a growing correction, while the three bands give $n/6+3$
  above, two more than the interval. The
  [last switches](../Erdos361/Exact/FinalSwitchLower.lean) include the
  separate choice at equality. [Upper bounds](../Erdos361/Exact/FinalTable.lean)

## A finite count near one half

Here is the local argument in more detail for $6\mid n$ and
$17/36<c<19/36$. Let $E=\lfloor cn\rfloor$, $u=n/3$,
$z=\max(0,n-2E)$ and $L$ be the largest integer with
$L(L+1)/2\le z$. Then eventually

$$
F(E,n)=\min(E,h)-u+1+L.
$$

Take $[1,L]\cup[u,\min(E,h)]$. At most two large terms together with
all the small ones sum to less than $n$, and three distinct large
terms exceed $n$. [Construction](../Erdos361/Exact/HalfLower.lean)

For the converse put $P=\min(E,n-E-1)$ and let $H$ count the sites of
$(u,P]$ missing from a competing set $A$. The
[stability theorem](../Erdos361/Exact/HalfStability.lean) gives
$72(H+1)<n$ eventually. Set $B=n-2P+2H$ and $v=u+4H+4$. The
numerical bounds ensure $2B+2H+3\le u$, $E+v+B<n$ and $v\le E$.

The following count uses the prefix and restricted-sum arguments of
[Davis's integer-cutoff proof, §4](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9ce6420e28ffe3ad8ca42cd1f5d04a047f/results/erdos-361-critical/PROOF.md).

1. A subset of the terms through $B$ cannot sum to any number
   $p$ in $[B+1,2B]$. There would be more than $H$ disjoint
   pairs in $(u,P]$ summing to $n-p$, one of them present in $A$.
   Taking the first partial sum above $B$ shows that the sum of
   all small terms is at most $B$.
2. The same [pair argument](../Erdos361/Exact/Separation.lean) rules
   out each term $x$ with $B<x<u-2H-2$. A
   [restricted sum bound](../Erdos361/Exact/RestrictedSum.lean)
   for three distinct terms then gives at most $v-u+1$ members
   of $A$ in $(B,v]$.
3. Write $e=|A\cap[1,B]|$. When $e\le L$, complementary pairing
   bounds the number above $v$ by $\min(E,h)-v$. Otherwise let
   $r=e-L$. The $e$ distinct positive integers sum to at least
   $e(e+1)/2\ge z+2r-1$. Take a [prefix](../Erdos361/Exact/Prefix.lean)
   with sum $p\ge z+2r-1$. Since $p\le B$, one has $n-p-E>v$.
   Pairing the terms above $v$ to the new target $n-p$ bounds
   their count by $\lfloor(n-p)/2\rfloor-v\le\min(E,h)-v-r$.
   Thus the $r$ extra small terms cost at least $r$ large terms.

Adding the bounds proves the formula.
[Finite proof](../Erdos361/Exact/HalfUpper.lean) ·
[Assembly](../Erdos361/Exact/HalfExact.lean)

## The square-root term

At fixed $c$, each floor in a linear row costs a bounded amount.
Only finitely many slopes occur. The interval row in the lower
column can also contain a triangular inverse. In an open band
$1/(k+1)<c<1/k$ it contributes

$$
L\left(n-k\lfloor cn\rfloor+\binom{k}{2}-1\right)
=\sqrt{2(1-kc)n}+O_c(1).
$$

The linear part of this row has slope $c-1/(k+1)$. Every winning
row must eventually have slope $L_c(n)$. Otherwise, by finiteness
of both sets of slopes, the same unequal pair recurs on a sequence
tending to infinity. Dividing by $n$ contradicts the leading-term
theorem. [Slope comparison](../Erdos361/Exact/CorrectionSlope.lean) ·
[Finite-row reduction](../Erdos361/Exact/SquareRootBound.lean)

Even when several rows have the same slope, the interval construction
gives the full positive correction on every target where that slope
wins. Put $D=\lfloor n/(k+1)\rfloor$,
$M=\lfloor cn\rfloor$, $z=\lceil(1-kc)n\rceil-1$ and $j=L(z)$.
Since $0<1-kc<1/(k+1)$, we have $j\le z\le D$.
Take $[1,j]\cup[D+1,M]$. With at most $k$ large terms the sum is
bounded by $kM+j(j+1)/2\le kM+z<n$. With at least $k+1$ large
terms it exceeds $n$ by the choice of $D$.
This proves the [lower bound](../Erdos361/Exact/IntervalCorrection.lean)
without a divisibility hypothesis. Combining the two bounds gives a
single constant for all sufficiently large $n$ at the fixed $c$.
[Correction definition](../Erdos361/Exact/SquareRootLower.lean)

**When does it grow?** For $0<c<1/2$ let $Q_c$ be the
[least period](../Erdos361/UpperBound/LeadingCoefficientPeriod.lean)
of $L_c$. At target zero every positive index divides the target,
so only the band scores apply. The first interval of band $k$ gives
$c-1/(k+1)\le L_c(0)\le L_c(n)$. The minimum $L_c(0)$ occurs
precisely when $Q_c\mid n$. Thus a growing correction occurs exactly
when $kc<1$, $L_c(0)=c-1/(k+1)$ and $Q_c\mid n$.
[Period test](../Erdos361/Exact/CorrectionPeriod.lean)

For example take $c=12/25$ and $n=150t$. The prefix ends at $72t$
and $u=50t$ in the half-interval argument. For all sufficiently large
$t$, [`twelve_twenty_fifths_exact`](../Erdos361/Exact/HalfExact.lean)
gives

$$
f_{12/25}(150t)=22t+1+
\left\lfloor\frac{\sqrt{48t+1}-1}{2}\right\rfloor.
$$

The error after the leading term alone can therefore grow on the
scale of $\sqrt n$. The theorem makes no claim that the bounded remainder
is periodic.
