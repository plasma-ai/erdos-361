# Blueprint: the leading term for forbidden subset sums

The [comparison](../comparator.json) has fourteen targets. This document
covers the ten concerning the leading term, approximation, oscillation
and the exact answer at or above one. The [second part](exact.md)
covers the [recurrence for every target](exact.md#an-exact-recurrence-for-every-target),
[both reciprocal endpoints](exact.md#reciprocal-cutoffs), the eventual
exact count for every fixed cutoff and the [square-root correction](exact.md#the-square-root-term).
The [arithmetic tables](counts.md) give the counts for both cutoffs.
Each section names the Lean modules and declarations it describes
and summarizes the case analyses and finite certificates. The Lean development
is the proof of record. Plasma AI developed the arguments and wrote the Lean
formalization and this document with AI agents, using the earlier work credited
below. [The metadata](../formalization.yaml) records the known models and tools.

**Conventions.** For $c>0$ and $n\ge1$, $f_c(n)$ is the largest size of a set
$A\subseteq\{1,\ldots,\lfloor cn\rfloor\}$ such that no subset of $A$ sums to
$n$. Such a set *avoids* $n$ (`Avoids`). Each element may be used at most once.
In Lean, $f_c(n)$ is `maximumSize c n` for rational $c$ and
`maximumSizeReal c n` for real $c$, both defined in `Erdos361/Statement.lean`.
An integer $x\in\{0,\ldots,n-1\}$ is identified with its class in
$\mathbb Z/n\mathbb Z$, and $x/n$ is its point on the circle
$\mathbb R/\mathbb Z$. The normalized count of a set of $k$-tuples is its size
divided by $n^{k-1}$.

**The leading term.** For every fixed real $c>0$,

$$
f_c(n)=nL_c(n)+o_c(n).
$$

For $0<c<1$, set $s=\min(c,1-c)$. Then
$L_c(n)=H_s(n)+\max(c-1/2,0)$, where $H_s(n)$ is the largest of finitely
many construction densities. [Section 10](#10-the-explicit-coefficient-for-every-cutoff)
gives the formula, the matching upper bound and the least positive integer
$Q$ for which $\gcd(n,Q)$ determines $L_c(n)$. The values of $L_c$ are
exactly the subsequential limits of $f_c(n)/n$. There are at least two for
every $0<c<1$. To pass from this coefficient to the exact maximum for
all sufficiently large $n$, the [second part](exact.md) analyzes equality
in the density bounds and counts the possible exceptions for distinct
summands.

For $c\ge1$ the exact answer is $\lfloor cn\rfloor-\lceil n/2\rceil$. Omit $n$
and take at most one member from each distinct complementary pair $x,n-x$.
Taking everything from $\lceil n/2\rceil$ upward except $n$ attains the bound
([`maximumSizeReal_eq_of_one_le`](../Solution.lean)). Thus $L_c(n)=c-1/2$.
[Section 7](#7-relation-to-earlier-results) credits earlier results for both
ranges of $c$.

[Section 9](#9-reciprocal-cutoffs) gives a shorter proof at $c=1/k$ for
every positive integer $k$, including the strict endpoint from Erdős and
Graham's original question. For the eventual exact values with both
endpoint conventions see [the reciprocal argument](exact.md#reciprocal-cutoffs).

**Effective approximation.** Sections 1–6 give a separate argument for the
limiting profile and its approximation by rational tables. For positive
rational $c$ and $\varepsilon$, there are positive integers $Q,N$ and
rational numbers $b_g$ indexed by the divisors of $Q$ such that

$$
\left|f_c(n)/n-b_{\gcd(n,Q)}\right|\le\varepsilon \qquad(n\ge N).
$$

The same table works for every $n$ in this range. The unnormalized error
is at most $\varepsilon n$. [Section 8](#8-computing-the-table) gives one
program for the period, cutoff and entries from positive rational inputs.
It also applies to real $c$ supplied to sufficient rational accuracy.
[`gcd_table_approximation`](../Solution.lean) ·
[`gcd_table_approximation_proved`](../Erdos361/GcdTableAssembly.lean)

---

## 1. A finite list of subset-sum tests

Fix a rational $0<c<1$. Choose a small rational $a\in(0,c)$ and let
$K=\lfloor1/a\rfloor$. Trim a maximizing set $A$ to elements above $an$.
Divide the circle $\mathbb R/\mathbb Z$ into $D>K$ equal open arcs and their
endpoints, with $0,a,1/2,c$ among the endpoints. Discard points on those
endpoints. The loss is at most
$an+O(D)$, and every surviving representation of $n$ uses at most $K$ elements.
Each remaining integer is its own representative in $\mathbb Z/n\mathbb Z$. One
element cannot sum to $n$. Two distinct elements summing to $n$ are negatives of
one another in this group. [Trimming](../Erdos361/ArcGridTrim.lean) ·
[Truncation in the cyclic group](../Erdos361/MaskApproximationDomain.lean)

For $3\le k\le K$, list all ordered $k$-tuples of arcs whose lower and upper
endpoint sums bracket $1$. Their summed interval has length $k/D<1$.
Consequently, a modular zero in those arcs has ordinary sum exactly $n$, and
every ordinary sum of $n$ occurs on the list. In an avoiding set, such a tuple
must use an element twice. For any specified equal pair there are at most
$n^{k-2}$ tuples, since one other coordinate is determined by the sum. The count
divided by $n^{k-1}$ is at most $\binom{k}{2}/n$.
[`sum_eq_iff_listed_modular_zero`](../Erdos361/ArcReduction.lean) ·
[`listed_zeroSumCount_le`](../Erdos361/ListedCounts.lean)

---

## 2. Repairing a set with few forbidden tuples

For each list entry, make a graph with $k$ cyclically ordered layers, each a
copy of $\mathbb Z/n\mathbb Z$. Put an edge from $v$ to $v+x$ in the next layer
whenever $x$ belongs to the prescribed set for that position. Each zero-sum
tuple gives $n$ cycles, one for each initial vertex. These translates have
distinct edges in each layer. When there are few such cycles, the partite
cycle removal lemma deletes few edges and destroys every directed cycle
that visits each layer once. Discard labels for which at least $n/k$ edges
were deleted in their layer. Few labels are lost. A surviving zero-sum
tuple would have $n$ translates and fewer than $n$ deleted edges between
them, so one translate would survive. [Cycle
lift](../Erdos361/CycleLift.lean) · [Cycle
removal](../Erdos361/CycleRemoval.lean) · [Transfer to arithmetic
removal](../Erdos361/CycleTransfer.lean)

This is the graph construction of Král', Serra and Vena. The Lean proof uses
Szemerédi regularity and a cycle counting lemma. Its regular-pair estimates draw
on the Erdős 1017 formalization, and its graph cleanup also draws on Mathlib's
triangle-removal proof. Summing the deletion budgets over the finite list gives
one positive threshold $\gamma$ independent of $n$. Every set supported on the
selected arcs, disjoint from its negative, with all normalized counts below
$\gamma$, can be repaired into an avoiding set at a prescribed small density
cost. [Král', Serra and Vena](https://arxiv.org/abs/0804.4847) · [Regular-pair
estimates](../Erdos361/RegularPairRectangle.lean) · [Cleanup
provenance](../Erdos361/CycleRemovalCleaning.lean) · [Mask
repair](../Erdos361/MaskApproximationRepair.lean)

---

## 3. Replacing an optimum by a union of boxes

Refine the original arc partition by recording which arc or endpoint contains
each of a bounded list of phases $\xi_i x/n$. Average $1_A$ on each resulting
cell. If the residual on an original arc has a Fourier coefficient exceeding
$\eta$ in absolute value, add that frequency. A fine phase partition
approximates its character closely enough that the squared norm of the cell
averages increases by at least $\eta^2/4$. This energy is at most one. Thus one
dimension bound works for every $n$. [Cyclic
regularity](../Erdos361/CyclicRegularity.lean) · [Energy
increment](../Erdos361/PhaseRegularity.lean)

Negation pairs cells of equal size. Their combined occupancy in $A$ fits into
one cell, since $A$ contains no complementary pair and the fixed points were
removed. From each pair keep one eligible cell of density greater than
$\theta$, if one exists, and fill it. Discarding pairs of low density costs at
most $\theta n$. The resulting union of boxes, called a mask, contains no
complementary pair.
Its indicator is bounded by the cell average divided by $\theta$. For $k\ge3$,
the Fourier expression for a zero-sum count and Cauchy-Schwarz bound the effect
of replacing one factor by the largest Fourier error of that factor when all
other factors are bounded by one. Choosing $\eta$ sufficiently small keeps every
listed count below $\gamma/4$ on a common tail. For any prescribed $\delta>0$,
the mask density is at least $f_c(n)/n-\delta$, and Section 2 bounds the density
of every repairable mask by $f_c(n)/n+\delta$. [Reflected-cell
rounding](../Erdos361/ReflectedMasks.lean) · [Fourier count
estimate](../Erdos361/FourierCounts.lean) ·
[`exists_uniform_grid_masks`](../Erdos361/UniformGridMasks.lean)

---

## 4. Finite scores and the gcd table

Each coordinate label describes an arc or a singleton, with finite boundary. Its
indicator admits a bounded trigonometric approximation in mean on every finite
cyclic orbit. For large orbits, narrow strips around the boundary have small
mass. For the finitely many smaller orbits, the approximation enforces the
correct indicator values to the required accuracy at each orbit point, including
endpoints. The coordinate weights can be chosen nonnegative with sum at most
one. Their products and sums approximate whole masks with the same bound of one.
[`exists_uniform_orbit_polynomial`](../Erdos361/OrbitApproximation.lean) ·
[`exists_mask_polynomials`](../Erdos361/MaskStatisticsApprox.lean)

Averaging a Fourier monomial leaves one test of the form $v\cdot(1,\xi)=0\pmod
n$. For a zero-sum tuple it leaves equality tests between the frequencies of the
factors. There are finitely many tests because the polynomials have finite
support and the grids and dimension are fixed. Their truth values determine
rational scores for density and for every listed count to within any prescribed
$\rho>0$. [`exists_grid_mask_scores`](../Erdos361/MaskStatisticsGrid.lean)

Which truth patterns can occur? Inclusion-exclusion counts the phase vectors
realizing each pattern using systems of affine equalities. Smith diagonalization
makes a homogeneous system's count a product of powers of $n$ and factors
$\gcd(n,s)$ with fixed integers $s$. Homogenizing the affine system gives its
solvability from two such counts. On each class $g=\gcd(n,Q)$ the pattern count
is eventually a polynomial in $n$. Past the finitely many roots of its nonzero
polynomial, the pattern is realizable exactly when that polynomial is nonzero.
One period and cutoff suffice for all patterns. Kamiya, Takemura and Terao
established this type of periodicity for integral arrangements. [Affine
count](../Erdos361/AffineCounts.lean) ·
[`eventually_affine_pattern_feasibility`](../Erdos361/AffinePatterns.lean) ·
[Kamiya, Takemura and Terao](https://arxiv.org/abs/0803.2755)

Choose $\delta<\varepsilon$ and $\rho\le\min(\varepsilon-\delta,\gamma/8)$. For
each gcd class maximize the rational density score over realizable patterns
and admissible masks whose listed count scores are all at most $\gamma/2$.
An admissible mask uses only the selected arcs and contains no box together
with its reflection. The mask from Section 3 passes, giving a score at least
$f_c(n)/n-\delta-\rho$. Every passing candidate has true counts below
$\gamma$, so repair gives a score at most $f_c(n)/n+\delta+\rho$. These two
inequalities give the table theorem.
[Candidate scores](../Erdos361/ScoredMasks.lean) ·
[`table_of_stable_scores`](../Erdos361/TableAssembly.lean) ·
[`gcd_table_of_grid_masks`](../Erdos361/GridTable.lean)

---

## 5. Real parameters

Changing $c$ to $d$ changes the available interval by at most $|c-d|n+1$
integers. Intersecting an optimal set for the larger interval with the smaller
one proves $|f_c(n)-f_d(n)|/n\le |c-d|+1/n$. Given real $c,\varepsilon>0$,
choose a rational tolerance $0<t<\varepsilon/3$ and a rational $d$ with
$c<d<c+t$. The table for $d$ at tolerance $t$ works for $c$ once $1/n\le t$,
since the total error is at most $3t$.
[`abs_maximumSizeReal_sub_le`](../Erdos361/RealParameters.lean) ·
[`real_gcd_table_approximation`](../Solution.lean)

---

## 6. The limiting profile

For real $c>0$, apply `real_gcd_table_approximation` at each tolerance
$\delta_k=1/(k+1)$. Write $T_k(n)=b_k(\gcd(n,Q_k))$ for the resulting rational
table, viewed as a real-valued function, and $N_k$ for its cutoff. For any $n$,
the integer $m=n+Q_jQ_k(N_j+N_k)$ is at least both cutoffs and has the same gcd
as $n$ with each period (`exists_ge_with_same_gcd`). Comparing both tables to
$f_c(m)/m$ gives $|T_j(n)-T_k(n)|\le\delta_j+\delta_k$ for every $n$.

The tables are uniformly Cauchy. Completeness of $\mathbb R$ gives a pointwise
limit $\Phi_c$, and taking $j$ to infinity in the same inequality gives
$|\Phi_c(n)-T_k(n)|\le\delta_k$ for every $n$. For $n\ge N_k$ the error
$|f_c(n)/n-\Phi_c(n)|$ is at most $2\delta_k$. Thus $\Phi_c$ has uniform
rational gcd-table approximations and $f_c(n)/n-\Phi_c(n)\to0$.

For uniqueness, choose a table for each of two candidate profiles at any
tolerance $\eta>0$. From any $n$, shift by a multiple of both periods to an
$m$ that meets both asymptotic cutoffs. Compare each candidate with its table
at $n$ and again at $m$, and compare each candidate at $m$ with $f_c(m)/m$.
These six errors bound the difference at $n$ by $6\eta$. Choosing $\eta$ to
be one seventh of a putative positive difference gives a contradiction.
[`real_gcd_table_approximation`](../Solution.lean) ·
[`limiting_profile_proved`](../Erdos361/LimitingProfile.lean) ·
[`limiting_profile`](../Solution.lean)

---

## 7. Relation to earlier results

The repair step of Section 2 is the graph construction of Král', Serra and Vena,
and the stabilization of Section 4 is a periodicity of the kind that Kamiya,
Takemura and Terao established for integral arrangements. The exact formula for
$c\ge1$ follows by complementary pairing, recorded by StijnC in the problem's
2025 discussion thread. Principia Math and Beyer de Ryke (July 2026) and
Matijasevick give proofs of nonconvergence for $0<c<1$. Matijasevick
identifies the limit along the integers with a fixed least non-divisor $q$
when $2^{q-2}\min(c,1-c)\le1$. At $c=1/k$, with $r=\min(q(n),k+1)$,
Principia Math's note of August 2026 gives the upper bound of Section 9 when
$\operatorname{lcm}(1,\ldots,r-1)\le k$, and Matijasevick's Theorem 1.2 gives
it when $2^{r-2}\le k$. Section 9 proves the formula throughout the
reciprocal range, including $k=3$ on multiples of 6, outside both stated
conditions. Song et al. and the Omega Institute also obtain the linear
condition used in Section 9. Davis gives the stronger
[exact counts for both endpoints](exact.md#reciprocal-cutoffs).
See [Literature and scope](../README.md#literature-and-scope).

[Adam Henriksson's preprint][henriksson] also gives a gcd table
approximation at each prescribed accuracy. The period and threshold there
are existential. Section 8 gives computable bounds for both.
[Section 10](#10-the-explicit-coefficient-for-every-cutoff)
identifies the profile of Section 6 with a finite maximum. Its exact gcd
period depends only on $c$, even though the periods in the approximation
argument can depend on the error.

[henriksson]: https://github.com/adkn-ox/erdos-number-theory-preprints/blob/219df9cc8dd0cfd1461c825643b48ac1f3aa37dc/erdos-361/Erdos-361-forbidden-subset-sums.pdf

---

## 8. Computing the table

The input encodes a positive rational parameter $q$ and tolerance
$\varepsilon$. Each rational code stores its numerator and its denominator
minus one. The output contains positive integers $Q,N$ and a list of $Q+1$
nonnegative rational codes, read at the index $\gcd(n,Q)$.
[`NonnegRatCode`](../Erdos361/ComputableRationals.lean) ·
[`computed_gcd_table_approximation`](../Solution.lean)

For $q<1$, the proof needs a degree bound for the score approximations in
Section 4. Fix a scale $S$. Protect points of order at most $S$ and points
outside endpoint strips of radius $1/(S+1)$. Give each protected point a
neighborhood of radius $1/(4(S+1)^2)$. Overlapping neighborhoods agree on a
label by separation of the small-order points and local constancy away from
the endpoints. Average the extended labels on $m=16(S+1)^5$ equally spaced
points with finite Fejér weights. The resulting trigonometric weights are
nonnegative, sum to one and have degree at most $m$. The kernel tail bounds
the error at each protected point by $1/(S+1)$. On an orbit of order at most
$S$, all points are protected. On a larger orbit, counting points in the
endpoint strips gives mean error at most $(3|T|+1)/(S+1)$ per label, where
$T$ is the endpoint set.
[`exists_fejer_expansion`](../Erdos361/FiniteCircleSmoothing.lean) ·
[`exists_bounded_orbit_label_weights`](../Erdos361/BoundedOrbitApproximation.lean)

For grid widths $D,H$, $d$ phases and arity bound $K$, `gridScoreScale`
chooses $S$ from these parameters and the reciprocal score tolerance $P$.
The products of the label weights approximate the masks. A score test uses
one frequency row or the difference of two rows. Thus each entry, including
the constant term, has absolute value at most $L=2m$. There are at most
$r=(2L+1)^{d+1}$ such rows. The density and count scores have error at most
$1/P$.
[`gridScoreRowBound`](../Erdos361/GridScoreBounds.lean) ·
[`exists_grid_mask_scores_bounded`](../Erdos361/MaskStatisticsGrid.lean)

For these affine tests set $B=(d+1)!\max(1,L)^{d+1}$. The extra column is
for homogenization. Integer changes of basis and determinant expansion give
a nonzero minor divisible by the product of the absolute values of the
nonzero Smith entries. The determinant bound makes this product at most $B$,
so it divides $Q=B!$. On each gcd class the homogeneous counts are monomials with
coefficients at most $B$. For affine solvability, the difference of the
augmented count and $n$ times the homogeneous count has coefficients bounded
in absolute value by $2B$.
[`smith_diagonal_product_le`](../Erdos361/BoundedDeterminants.lean) ·
[`exists_bounded_diagonal_homogeneous_system`](../Erdos361/SmithReduction.lean) ·
[`affinePatternPeriod`](../Erdos361/AffineCounts.lean) ·
[`bounded_affine_count_polynomial`](../Erdos361/AffineCounts.lean)

An integer polynomial with coefficients of absolute value at most $C$ can
vanish at an integer $n>C$ only if it is zero. Its constant coefficient is
divisible by $n$ and must vanish. Divide by the variable and repeat. Past
$2B$, this test gives affine counts with coefficients bounded by $B$.
Inclusion-exclusion uses at most $2^r$ such counts, so
$1+\max(2,2^r)B$ suffices for all truth patterns to stabilize on the gcd
classes.
[`eval_eq_zero_iff_of_coeff_bound`](../Erdos361/PatternFeasibility.lean) ·
[`affinePatternCutoff`](../Erdos361/AffinePatterns.lean) ·
[`bounded_affine_pattern_feasibility`](../Erdos361/AffinePatterns.lean)

The graph proof takes an integer majorant of the Szemerédi regularity bound.
For deletion density $1/W$, the reciprocal of `computableRemovalDen K W`
gives a common threshold for arities from $3$ through $K$.
The grid parameters use a bound on the number of positions in the listed
tests to choose $W$ for the total deletion budget. The removal threshold
determines the Fourier tolerance, the phase grid width and the dimension
bound. The grid cutoff makes the endpoint losses and the repeated-tuple
counts small enough. These choices are primitive recursive on the codes.
[`arithmetic_removal_computable`](../Erdos361/ComputableCycleRemoval.lean) ·
[`computable_uniform_grid_masks`](../Erdos361/ComputableGridMasks.lean)

The mask loss budget is $\varepsilon/12$. The score error is at most both
$\varepsilon/12$ and $\gamma/8$, where $\gamma$ is the removal threshold.
The score argument gives a table of error $\varepsilon/6$ with the bounded
period $Q$. The cutoff $N$ takes the maximum of the grid cutoff, the pattern
cutoff and $9v+1$, where $v$ is the denominator represented in the tolerance
code. For $q\ge1$, the exact formula gives the same error budget with $Q=1$
and $N=9v+1$.
[`table_of_bounded_phase_scores`](../Erdos361/BoundedPhaseTable.lean) ·
[`computedTableBounds`](../Erdos361/ComputableTableBounds.lean)

The program computes these bounds and samples the exact normalized maximum
at $n_g=g+Q(\lfloor N/Q\rfloor+1)$ for each index $0\le g\le Q$. Every
$n_g$ lies strictly beyond $N$. When $g\mid Q$, it has gcd $g$ with $Q$.
The finite search enumerates subsets of the available interval, tests their
subsets for sum $n_g$ and takes the largest size among the avoiding sets.
For any $n\ge N$ in that gcd class, both normalized maxima lie within
$\varepsilon/6$ of the same table entry. Their difference is at most
$\varepsilon/3$.
[`computedMaximum_eq`](../Erdos361/ComputableMaximum.lean) ·
[`sampleGcdTable_correct`](../Erdos361/TableSampling.lean)

The same program works for a positive real $c$ supplied through a positive
rational $q$ with $|c-q|\le\varepsilon/3$. The endpoint estimate in Section 5
adds at most $|c-q|+1/n$. The cutoff includes $9v+1$, so $1/n$ is at most
$\varepsilon/3$ on the returned tail. Adding these errors gives at most
$\varepsilon$. Primitive recursion of the bounds and the samples proves
computability of `computedGcdTable`, the common program.
[`real_table_error_of_rat`](../Erdos361/TableSampling.lean) ·
[`computed_gcd_tables_proved`](../Erdos361/ComputableTableAssembly.lean) ·
[`computed_real_gcd_table_approximation`](../Solution.lean)

---

## 9. Reciprocal cutoffs

Fix $k\ge1$. Write $q(n)$ for the least positive integer that does not
divide $n>0$, and put $r=\min(q(n),k+1)$. The coefficient is $1/(kr)$.
The inclusive interval ends at $\lfloor n/k\rfloor$ and the strict
interval at $\lfloor(n-1)/k\rfloor$. Their maxima differ by at most one
because erasing the extra endpoint preserves avoidance.
[`reciprocalCoefficient`](../Challenge.lean) ·
[`mem_strictInterval`](../Erdos361/Reciprocal/Definitions.lean) ·
[`maximumSize_le_strictMaximumSize_add_one`](../Erdos361/Reciprocal/Lower.lean)

**Sources.** The lower bound uses the multiples and interval constructions
discussed by Adenwalla and StijnC in the
[problem thread](https://www.erdosproblems.com/forum/thread/361).
The upper bound follows the inverse-theorem method of Principia Math's
August 2026 note and [Matijasevick's Theorem 1.2](https://arxiv.org/abs/2611.17205v1).
Pass to a good core, divide out the gcd, cover the target by a bounded-length
sum, and make the summands distinct. The good-core step goes back to Alon's
proof of Proposition 2.5 of [*Subset sums*](https://doi.org/10.1016/0022-314X(87)90061-8).
Using Lev's sumset theorem for the covering, as Matijasevick's Remark 3.2
suggests, gives the linear condition $(r-1)E\le n$.
[Song et al.](https://doi.org/10.5281/zenodo.24368074) and
[the Omega Institute][omega] also use Lev to obtain this condition.

[omega]: https://github.com/the-omega-institute/trureturing/blob/08a5a4753f63963d18d15e112a5f0da4fec15187/Library/ArithUnits/matijasevick2026forbiddensubsets.md#L29-L44

**Lower bound.** If $q(n)\le k$, take the multiples of $q(n)$ in the strict
interval. Every subset sum is divisible by $q(n)$. If $q(n)>k$, take the
integers in the open band $(n/(k+1),n/k)$. A sum of at most $k$ of these
integers is below $n$, and a sum of at least $k+1$ is above $n$. Counting
each construction gives at least $n/(kr)-2$ elements. Both constructions
also work for the inclusive cutoff.
[`multiplesInInterval_avoids`](../Erdos361/Reciprocal/Lower.lean) ·
[`strictReciprocalBand_avoids`](../Erdos361/Reciprocal/Lower.lean) ·
[`strict_reciprocal_lower_bound`](../Erdos361/Reciprocal/Lower.lean)

**Repeated sums.** Let $E$ satisfy $(r-1)E\le n$ and suppose every positive
integer below $r$ divides $n$. If a set $A\subseteq[1,E]$ has
$E<r(|A|-1)$, its gcd $d$ is below $r$ and therefore divides $n$.
Divide the elements by $d$ and adjoin zero to form a set $B$ with gcd one.
Write $L=\max B$. Then $L\le E<r(|B|-2)$. For $h\ge2(r-1)$,
[Lev's sumset theorem](https://doi.org/10.1006/jnth.1997.2012) gives
every integer in the middle interval $[(r-1)L,(h-r+1)L]$ as a sum of $h$
elements of $B$. The Lean proof derives this from Lev's one-step growth
bound, which it proves from Kneser's theorem applied to residues modulo
$L$. Two repeated sumsets then miss too few integers to block every
complementary pair for a target in the interval. The dense case
$L\le2|B|-4$ uses `lemma2_dense`, vendored from Principia Math's Lean
formalization. Since $(r-1)dL\le(r-1)E\le n$ and $|A|\le L$, the interval
contains $n/d$ when $n\le(h-r+1)|A|$.
Rescaling and dropping zeros gives a list of at most $h$ elements of $A$
summing to $n$.
[`exists_gcd_normalization`](../Erdos361/Reciprocal/Normalization.lean) ·
[`add_kneser`](../Erdos361/Reciprocal/Kneser.lean) ·
[`lev_growth`](../Erdos361/Reciprocal/LevGrowth.lean) ·
[`lev_middle_interval`](../Erdos361/Reciprocal/Lev.lean) ·
[`exists_bounded_repeated_sum`](../Erdos361/Reciprocal/Upper.lean)

**Distinct sums.** For fixed $h$, keep the centers in $A$ of at least $h$
three-term progressions in $A$. A greedy selection among the discarded
centers produces a progression-free set of size at least their number
divided by $h$. Roth's theorem bounds the number discarded by $o(n)$.
In any list of length at most $h$ from the retained set, two copies of a
repeated center can be replaced by fresh endpoints with the same sum.
Iterating increases the number of distinct entries until the list is a
subset of $A$. This is the distinctification step of Alon's proof of
Proposition 2.5 of *Subset sums*, in the form of Matijasevick's Lemma 2.2.
If an avoiding set had size greater than $E/r+\eta n$,
its core would have size greater than $E/r+\eta n/2$ for large $n$.
That is enough to apply the repeated-sum result with a length depending
only on $r$ and $\eta$, giving a forbidden subset sum.
[`badCenters_card_le`](../Erdos361/Reciprocal/GoodCore.lean) ·
[`sum_eq_sum_of_goodCore`](../Erdos361/Reciprocal/GoodCore.lean) ·
[`exists_good_core`](../Erdos361/Reciprocal/GoodCore.lean) ·
[`linear_inverse_bound`](../Erdos361/Reciprocal/Upper.lean)

**Upper bound.** For $k=1$, complementary pairs give the upper bound
$n/2$. For $k>1$, put $E=\lfloor n/k\rfloor$ and $r=\min(q(n),k+1)$.
Every positive integer below $r$ divides $n$ and $(r-1)E\le n$. There
are finitely many possible $r$ for fixed $k$, so one cutoff works for all
of them. Since $E/r\le n/(kr)$, the upper bound and the two constructions
give $n/(kr)+o(n)$ for both endpoint conventions.
[`reciprocal_k_one_upper`](../Erdos361/Reciprocal/Upper.lean) ·
[`reciprocal_cutoff_arithmetic`](../Erdos361/Reciprocal/Upper.lean) ·
[`reciprocal_leading_term_upper`](../Erdos361/Reciprocal/Upper.lean) ·
[`reciprocal_leading_term`](../Solution.lean) ·
[`strict_reciprocal_leading_term`](../Solution.lean)

---

## 10. The explicit coefficient for every cutoff

### 10.1. The three constructions

Fix $0<s\le1/2$. Put $x_+=\max(x,0)$ and define

$$
J_k(s)=\sum_{j=1}^k\big(\min(s,j/k)-j/(k+1)\big)_+,
\qquad
R_p(s)=\frac1p\sum_{j=0}^{p-1}\big(s-j/(p-1)\big)_+.
$$

Let $H_s(n)$ be the supremum of the following densities. Each construction
takes only positive integers $m\le sn$ and avoids $n$ even with repetitions.

- **Bands.** For $k\ge1$, take $m$ with $j/(k+1)<m/n<j/k$ for some
  $1\le j\le k$. These open intervals are disjoint. Their total length
  below $s$ is $J_k(s)$. A sum of $n$ would give an integer sum $I$ of the
  labels $j$ satisfying $I/(k+1)<1<I/k$, which is impossible.
  [`reciprocalSeed_lower`](../Erdos361/UpperBound/Seed.lean)
- **Prime ramps.** For a prime $p\nmid n$, label the residue $-jn\bmod p$
  by $j$ for $0\le j<p$. Take the integers of label $j$ above $jn/(p-1)$.
  A sum of $n$ would have label sum congruent to $-1$ modulo $p$, hence
  at least $p-1$. The chosen integers would then sum to more than $n$.
  Each class contributes its interval length divided by $p$ to $R_p(s)$.
  [`primeRamp_lower`](../Erdos361/UpperBound/PrimeRamp.lean)
- **Prime-power multiples.** For $d=p^e\nmid n$ with $p$ prime and $e\ge2$,
  take the multiples of $d$. They have density $s/d$ and every sum is
  divisible by $d$. [`multiples_lower`](../Erdos361/UpperBound/Multiples.lean)

### 10.2. A finite maximum

Set $N=\lceil64/s\rceil$ and $K=\lceil64N/s\rceil$. The supremum is
attained among the indices $k,p,d\le K$. To see why, put
$F(t)=\{t\}(1-\{t\})$, where braces denote fractional parts. Summing the
interval lengths gives

$$
J_k(s)-\frac{s^2}{2}
=\frac{F((k+1)s)}{2(k+1)}-\frac{F(ks)}{2k}
\le\frac{1}{8(k+1)}.
$$

Dirichlet approximation gives $1\le h\le N$ and an integer $j$ with
$|hs-j|\le1/N\le s/64$. Thus $F(hs)\le s/64$. The fractional part of
$(h+1)s$ is $s+(hs-j)$, between $s/2$ and $3/4$, so $F((h+1)s)\ge s/8$.
The identity gives $J_h(s)\ge s^2/2+s/(64N)$, above the bound for $k>K$.
For the ramps, $(s-t)_+$ decreases with $t$. Comparing its right endpoint
sum with its integral over $[0,1]$ gives $R_p(s)\le s^2/2+s/p$.
For $d>K$, $s/d<s^2/2$. Thus no index above $K$ improves on $J_h(s)$.
[`exists_winning_reciprocalSeedScore`](../Erdos361/UpperBound/SeedTail.lean) ·
[`primeRampScore_tail`](../Erdos361/UpperBound/PrimeRamp.lean) ·
[`constructionCoefficient_isGreatest`](../Erdos361/UpperBound/FullStatementBridge.lean)

The finite maximum is `lowCutoffCandidate s n` in Lean. Counting a
construction loses at most twice its index to rounding. In particular
$f_s(n)\ge nH_s(n)-2K$ for every positive $n$.
[`constructionDensities`](../Erdos361/UpperBound/FullStatement.lean) ·
[`constructionCutoff`](../Erdos361/UpperBound/Candidate.lean) ·
[`lowCutoffCandidate_lower`](../Erdos361/UpperBound/LowerBound.lean)

### 10.3. Repetitions and reflection

Write $M(E,n)$ for the largest size of a subset of $[1,E]$ that avoids $n$
even when repetitions are allowed. This is also the largest count of
positive members through $E$ of an additive submonoid $S$ of $\mathbb N$
omitting $n$. Indeed, a set avoiding $n$ with repetitions generates such
a submonoid, and every subset of such a submonoid avoids $n$ with
repetitions.

For $E\le n$, the two maxima with and without repetitions differ by $o(n)$
uniformly in $E$. Take the good core of Section 9 for a fixed positive
integer $h$ and discard its elements through $n/h$. Any sum of $n$ from
the remaining set uses at most $h$ terms. The good-core property would
turn it into a sum of distinct members of the original set. The cost is
at most $n/h+h\,r_3(n+1)$, where $r_3(n+1)$ is the largest size of a
subset of $\{0,\ldots,n\}$ with no nonconstant three-term arithmetic
progression. First take $h$ large and then use Roth's theorem.
[`normalized_distinct_repetition_close`](../Erdos361/UpperBound/GoodCoreTransfer.lean) ·
[`lowCutoffUpper_iff_semigroup`](../Erdos361/UpperBound/SemigroupReduction.lean)

For $\lfloor n/2\rfloor\le E<n$ one has the exact reflection identity

$$
M(E,n)=E-\lfloor n/2\rfloor+M(n-E-1,n).
$$

Enlarge $S$ by all integers above $n$ and all $x$ with $n/2<x<n$ and
$n-x\notin S$. The enlarged set still omits $n$ and is closed under
addition. In the only mixed case to check, if $y\in S$ and $x+y\le n$,
membership of $n-x-y$ in $S$ would imply $n-x\in S$. Exactly one member
of each distinct complementary pair now belongs to the enlarged set.
The midpoint when $n$ is even is forbidden by repetition. Thus the
interval $[n-E,E]$ contributes exactly $E-\lfloor n/2\rfloor$ points.
Completing an optimizer for each endpoint in turn proves both inequalities.

For $E=\lfloor cn\rfloor$ the reflected endpoint differs from
$\lfloor(1-c)n\rfloor$ by at most one. The transfer above gives
$f_c(n)=f_{1-c}(n)+(c-1/2)n+o(n)$ for $1/2<c<1$. By Section 10.2 it
therefore suffices to bound every submonoid omitting $n$ by

$$
|S\cap[1,\lfloor sn\rfloor]|\le n(H_s(n)+\varepsilon)
$$

for each fixed $0<s\le1/2$, each $\varepsilon>0$ and all sufficiently
large $n$. This is `SemigroupUpperAt s`.
[`repetitionMaximum_reflection`](../Erdos361/UpperBound/Reflection.lean) ·
[`distinct_reflection_eventually`](../Erdos361/UpperBound/GoodCoreTransfer.lean) ·
[`generalLeadingTerm_iff_lowCutoffUpper`](../Erdos361/UpperBound/GeneralReduction.lean)

### 10.4. Counting a submonoid

Let $x$ be the least positive member of $S$, omitting the trivial case
$S=\{0\}$. Write $D(Y)$ for the residues modulo $x$ of members of $S$
in $[0,Y]$. Adding $x$ stays in $S$. For $Y\ge x$ each occupied residue
therefore occurs exactly once in $(Y-x,Y]$. Splitting into these windows
gives the exact identity

$$
|S\cap[1,E]|=\sum_{0\le i<\lfloor E/x\rfloor}|D(E-ix)|.
$$

For $h\ge1$ with $hY<n+x$, the sum of $h$ copies of $D(Y)$ misses $n\bmod x$.
Otherwise some lift of that sum lies in $S$, is congruent to $n$, and is
less than $n+x$. Adding copies of $x$ then puts $n$ in $S$. Let the
stabilizer of the sumset have index $d$ in $\mathbb Z/x\mathbb Z$, and
suppose $D(Y)$ meets $j$ of its cosets. In the quotient, Kneser's theorem
gives at least $h(j-1)+1$ sums. As one residue is missing, $h(j-1)+2\le d$.
Also $d\nmid n$, since the sumset contains zero. Thus a large window forces
restrictions on the possible divisors and on the occupied residue classes.
[Residue counts](../Erdos361/UpperBound/Outer/Rows.lean) ·
[`exists_addSubgroup_of_notMem_sumFinset`](../Erdos361/UpperBound/Outer/Kneser.lean)

Many of the bounds below argue by contradiction. A violation by a fixed
positive density along arbitrarily large targets gives submonoids $S_n$
with least positive members $x_n$. Lean takes limits along an ultrafilter
on these targets, writing $a$ for the limit of $x_n/n$ and $P(t)$ for the
limit of $|S_n\cap[1,\lfloor tn\rfloor]|/n$. All these limits exist by
boundedness, and a choice from a finite list is constant on a set in the
ultrafilter. The function $P$ is nondecreasing and $1$-Lipschitz by site
counting. For $a>0$, the window at $t$ contributes $P(t)-P(t-a)$. Bounds
on separate windows or on sums of windows combine by telescoping. Bounds
on closed ranges of $a$ combine when the ranges cover $[0,s]$.
[`StandingProfile`](../Erdos361/UpperBound/Shared/Basic.lean) ·
[Scale bounds](../Erdos361/UpperBound/Shared/Scaled.lean) ·
[`windowTelescoping`](../Erdos361/UpperBound/General/Windows.lean)

### 10.5. The middle interval

On $[1/5,1/2]$ use the maximum of just thirteen scores, subject to the
divisibility tests of Section 10.1. These are $J_k$ for $k=2,3,4,5,7,10$,
$R_p$ for $p=2,3,5,7,11,13$, and $s/4$ for $4\nmid n$. This maximum is
`middleCoefficient n s`. It is at most $H_s(n)$ and depends only on
$g=\gcd(n,60060)$.

**The upper bounds.** A row $(d,l,u,m,b)$ asserts that for each fixed
$s\in[l,u]$ and $d\mid n$ one has $f_s(n)/n\le ms+b+o_s(1)$. There are
seven point bounds and twenty closed interval bounds. The links below
follow the zero-based order of [`middleRows`](../Erdos361/UpperBound/MiddleCertificate.lean).
Rows 7, 8, 9 and 11 apply the inverse bound of Section 9 with
$r=2,3,4,5$, respectively. Row 12 uses Lev's one-step growth bound to
show that $20M(E,n)+n\le8E+23$ for $E=\lfloor sn\rfloor$ on its interval
when $12\mid n$.
[`mem_submonoid_of_lev_growth`](../Erdos361/UpperBound/MiddleGamma.lean) ·
[`middleInverseRows_hold`](../Erdos361/UpperBound/MiddleGluing.lean) ·
[`middleTwelveRow_holds`](../Erdos361/UpperBound/MiddleEquivalence.lean)

| Row proof | $d$ | Cutoff $s$ | Upper bound |
|---|---:|---|---|
| [0](../Erdos361/UpperBound/Rows/Row0/CentralAssembly.lean) | $60060$ | $7/30$ | $1/30$ |
| [1](../Erdos361/UpperBound/Rows/Row1/Assembly.lean) | $420$ | $79/280$ | $1/20$ |
| [2](../Erdos361/UpperBound/Rows/Row2/Assembly.lean) | $4620$ | $921/3080$ | $3/56$ |
| [3](../Erdos361/UpperBound/Rows/Row3/Assembly.lean) | $60060$ | $67/220$ | $3/55$ |
| [4](../Erdos361/UpperBound/Rows/Row4/Reduction.lean) | $4620$ | $23/60$ | $1/12$ |
| [5](../Erdos361/UpperBound/Rows/Row5/Mid.lean) | $4620$ | $59/140$ | $1/10$ |
| [6](../Erdos361/UpperBound/Rows/Row6/Assembly.lean) | $4620$ | $37/84$ | $3/28$ |
| [7](../Erdos361/UpperBound/MiddleInverse.lean) | $1$ | $[1/5,1/2]$ | $s/2$ |
| [8](../Erdos361/UpperBound/MiddleInverse.lean) | $2$ | $[1/5,1/2]$ | $s/3$ |
| [9](../Erdos361/UpperBound/MiddleInverse.lean) | $6$ | $[1/5,1/3]$ | $s/4$ |
| [10](../Erdos361/UpperBound/Rows/Row10/Row.lean) | $6$ | $[1/3,17/36]$ | $2s/5-1/20$ |
| [11](../Erdos361/UpperBound/MiddleInverse.lean) | $12$ | $[1/5,1/4]$ | $s/5$ |
| [12](../Erdos361/UpperBound/MiddleTwelve.lean) | $12$ | $[1/4,1/3]$ | $2s/5-1/20$ |
| [13](../Erdos361/UpperBound/Rows/Row13/Row.lean) | $30$ | $[1/3,2/5]$ | $s/4$ |
| [14](../Erdos361/UpperBound/Rows/Row14/Main.lean) | $30$ | $[2/5,11/24]$ | $3s/7-1/14$ |
| [15](../Erdos361/UpperBound/Rows/Row15/Main.lean) | $60$ | $[1/5,37/150]$ | $2s/7-1/42$ |
| [16](../Erdos361/UpperBound/Rows/Row16/Main.lean) | $60$ | $[31/120,19/60]$ | $2s/7-1/42$ |
| [17](../Erdos361/UpperBound/Rows/Row17/Main.lean) | $60$ | $[13/36,2/5]$ | $3s/7-1/14$ |
| [18](../Erdos361/UpperBound/Rows/Row18/Main.lean) | $210$ | $[2/5,4/9]$ | $s/4$ |
| [19](../Erdos361/UpperBound/Rows/Row19/Donors.lean) | $420$ | $[2/9,19/80]$ | $3s/11-3/110$ |
| [20](../Erdos361/UpperBound/Rows/Row20/Main.lean) | $420$ | $[83/280,3/10]$ | $3s/11-3/110$ |
| [21](../Erdos361/UpperBound/Rows/Row21/Main.lean) | $420$ | $[3/10,43/140]$ | $4s/11-3/55$ |
| [22](../Erdos361/UpperBound/Rows/Row22/Main.lean) | $420$ | $[91/240,27/70]$ | $4s/11-3/55$ |
| [23](../Erdos361/UpperBound/Rows/Row23/Main.lean) | $420$ | $[21/50,71/168]$ | $5s/11-1/11$ |
| [24](../Erdos361/UpperBound/Rows/Row24/UpperPackingAssembly.lean) | $420$ | $[61/140,4/9]$ | $5s/11-1/11$ |
| [25](../Erdos361/UpperBound/Rows/Row25/Main.lean) | $4620$ | $[41/180,47/200]$ | $3s/13-1/52$ |
| [26](../Erdos361/UpperBound/Rows/Row26/Main.lean) | $4620$ | $[133/440,11/36]$ | $4s/13-1/26$ |

**Example.** At $s=7/30$, the first band of order five has length $1/30$.
Row 0 gives the matching upper bound on multiples of $60060$. On odd
targets the ramp for two and row 7 give $7/60$ instead. Thus even at this
single cutoff there are at least two subsequential limits.

The proof of row 0 splits by the scale $a$ of the least positive member.
The central range $[11/1000,2/45]$ uses both individual and grouped
windows. For example, on $[1/42,27/1000]$ nine windows suffice. Number
their masses $W_0,\ldots,W_8$ from the top. Under a putative excess,
$W_1+W_2\le 8a/19$ and $4W_0+W_6\le 67a/64$. The individual bounds
for $W_3,\ldots,W_8$ on three consecutive intervals then give a total
of at most $1/30$.

A key step bounds the number of occupied sites in the zero residue
class of a projected window. At the specified orders at least half
the sites in that class must be vacant. Suppose more than half are
occupied and the support has at least two labels. Avoiding the target
as a sum of window elements and one prefix element confines an affine
image of the prefix to half the residues. The slope is nonzero, which
contradicts rigidity of the prefix and the fact that its greatest
common divisor is one. For supports with at least
three labels, Vosper's theorem gives progressions at prime orders, and
Lean checks the remaining composite cases by enumerating supports.
Two labels give a progression directly. A single label at order eight
or nine uses the conductor bound.
[Zero class](../Erdos361/UpperBound/Rows/Row0/Window/WindowCharge.lean) ·
[Composite cases](../Erdos361/UpperBound/Rows/Row0/Window/ScanCases.lean) ·
[Prime orders](../Erdos361/UpperBound/Rows/Row0/Window/PrimeWindow.lean) ·
[Central intervals](../Erdos361/UpperBound/Rows/Row0/OrdinaryJoin.lean) ·
[Exterior ranges](../Erdos361/UpperBound/Rows/Row0Ranges/Assembly.lean) ·
[`Row0.holds`](../Erdos361/UpperBound/Rows/Row0/CentralAssembly.lean)

**Comparing rows with constructions.** Extend each upper bound constantly
to the left of its interval and with slope one to the right. This is valid
by monotonicity and the cutoff estimate of Section 5. The 96 divisors $g$
of $60060$ are covered by ten pairs $(l,u)$ with $l\mid g\mid u$.
A row whose divisor divides $l$ applies to $n$, and a construction whose
test divisor fails to divide $u$ is available at $n$.

For each pair, a list of closed intervals covers $[1/5,1/2]$. On each
interval the certificate selects an affine piece of an extended row
valid on the entire interval and one available construction. Retain the terms of the construction
whose lower endpoints are at most the midpoint of the interval, dropping
the positive-part operation on those terms. The resulting function is
concave and lies below the score everywhere. Two rational comparisons,
one at each endpoint, put the affine upper bound below this function on
the whole interval. Lean checks the lists with `decide +kernel` and proves
that the comparisons apply at every real cutoff.
[`MiddleScore.certifies_value`](../Erdos361/UpperBound/MiddleScores.lean) ·
[`middle_certificate`](../Erdos361/UpperBound/MiddleCertificate.lean)

The comparisons give an upper bound by the thirteen-score maximum once
the rows hold. A common threshold suffices for the finitely many gcd
classes at fixed $s$. The five direct bounds and `provedMiddleRows_holds`
supply all 27 rows. Lean checks that the list left after those proofs is
empty. The lower bound of Section 10.2 now gives the asymptotic with either
the thirteen-score maximum or $H_s(n)$.
[`middleLeadingTerm_of_rows`](../Erdos361/UpperBound/MiddleGluing.lean) ·
[`middleLeadingTerm`](../Erdos361/UpperBound/MiddleRowsRemaining.lean) ·
[`middleLeadingTerm_lowCutoffCandidate`](../Erdos361/UpperBound/MiddleProfile.lean)

### 10.6. The outer interval

Write $1/(k+1)\le s\le1/k$ with $k\ge5$. The first intervals of orders
$k+1$ and $k$ give, respectively, the two terms of

$$
B_k(s)=\max\left(\frac1{(k+1)(k+2)},s-\frac1{k+1}\right)\le H_s(n).
$$

If any positive integer through $k+1$ fails to divide $n$, the least such
integer $q$ is a prime power and $(q-1)\lfloor sn\rfloor\le n$. The
repeated-sum argument of Section 9 bounds the submonoid count by
$\lfloor sn\rfloor/q+1$. This suffices since $H_s(n)\ge s/q$, using the
first term of the ramp if $q$ is prime. It remains to treat targets
divisible by every integer through $k+1$.
[`semigroupPrefixCard_linear`](../Erdos361/UpperBound/LinearRange.lean) ·
[Construction bounds](../Erdos361/UpperBound/Outer/CandidateBounds.lean)

**Small cutoffs.** For $s\le1/550$, take $k\ge550$. Write
$E=\lfloor sn\rfloor$. The proof bounds the count by $nH_s(n)+3$ when
$n\ge10000(k+3)^3$.

- If $1000x\ge96sn$, suppose the count exceeds the bound. Normalize the
  positive members through $E$ by subtracting their minimum and dividing
  by the gcd of their differences. If the gcd of the members fails to
  divide $n$, counting multiples suffices. Otherwise, a suitable number
  of summands satisfies the congruence for $n$ and puts the normalized target
  inside the interval of [Lev's Theorem 2](https://doi.org/10.1007/s10474-010-0026-6).
  This would put $n$ in $S$.
  [`lev_thm2`](../Erdos361/UpperBound/LevInterval.lean) ·
  [Large minimum](../Erdos361/UpperBound/Outer/Large.lean)
- For smaller $x$, consider subgroups of $\mathbb Z/x\mathbb Z$ of index
  below $2k-2$ that omit $n\bmod x$. If $D(E)$ occupies at most half of
  every coset of every such subgroup, Kneser's bound from Section 10.4
  gives an upper bound for each $|D(E-ix)|$. Summing by comparison with
  an integral gives a count strictly below $nB_k(s)$.
  [Sparse cosets](../Erdos361/UpperBound/Outer/Sparse.lean)
- Otherwise, $D(E)$ occupies more than half of a coset $g+H$. Sums of
  two of its points cover $2g+H$. Applying Kneser's theorem to the other
  $k-2$ summands leaves at most two occupied classes modulo the index $d$.
  Here $d$ is a prime power missing from the divisors of $n$. A count in
  the two classes gives the bound using the prime ramp, the multiples of
  $d$, or $B_k(s)$, with at most three extra points.
  [Dense cosets](../Erdos361/UpperBound/Outer/Dense.lean) ·
  [Two classes](../Erdos361/UpperBound/Outer/TwoClass.lean)

**The remaining bands.** The two terms of $B_k$ meet at
$u=(k+3)/((k+1)(k+2))$. If $P(s)>B_k(s)$, monotonicity for $s\le u$
and the Lipschitz bound for $s>u$ both give $P(u)>1/((k+1)(k+2))$.
This reduces the comparison with the band bound to a single cutoff.
When a prime ramp or the multiples of a proper prime power can do better,
the proof also accounts for their scores at the requested cutoff. For
example, take $k=6$ and $n=60060m$ with $m$ odd. At $u=9/56$, the
multiples of $8$ give $u/8=9/448$, above $B_6(u)=8/448$.
[`bandBaseline_lt_profile_join`](../Erdos361/UpperBound/Outer/LowBands/Profile.lean)

- For $225\le k\le549$ the [large-index proof](../Erdos361/UpperBound/Outer/Bands/High.lean)
  refines the sparse and large-minimum estimates.
- For $18\le k\le224$ the proof uses
  [bounds on individual windows](../Erdos361/UpperBound/Outer/Bands/ScalarComplete.lean)
  with [finite certificates](../Erdos361/Certificates/BandsScalar/RankMain.lean).
  For $10\le k\le17$ the
  [proof with coupled bounds](../Erdos361/UpperBound/Outer/Bands/CoupledBands.lean)
  also uses constraints on sums from different windows.
- The proofs for [band 9](../Erdos361/UpperBound/Outer/LowBands/Band9Upper.lean),
  [band 8](../Erdos361/UpperBound/Outer/LowBands/Band8Upper.lean),
  [band 7](../Erdos361/UpperBound/Outer/LowBands/Band7Upper.lean) and
  [band 6](../Erdos361/UpperBound/Outer/LowBands/Band6Upper.lean) treat
  the possible quotient orders separately for each band.

**Band 5.** Here $u=4/21$ and $B_5(u)=1/42$. After the test through six,
$60\mid n$. If $7\nmid n$, the bound $(2s-1/6)/7$ on multiples of $60$
equals the ramp for seven. On multiples of $420$, an excess over $1/42$ at $u$
forces a residue class for $p=11$ or $13$ with $p\nmid n$ occupying more
than half of its sites in the last window. The bound back at $s$ is then
$\max(B_5(s),R_p(s))$.
[Reduction at $4/21$](../Erdos361/UpperBound/Outer/LowBands/Band5Upper.lean) ·
[Prime bounds](../Erdos361/UpperBound/Outer/LowBands/Band5PrimeUpper.lean)

To obtain that alternative the proof studies the residues of a sum of
five terms. When one class is more than half occupied, two copies cover
a coset, leaving a threefold sum that must miss a shifted target.
For orders through 27 the proof separates the case of a nontrivial
period from the aperiodic case. In the latter, automorphisms fixing the
target reduce the finite check to a representative of each orbit of
the marked class. The check bounds the possible counts in the residue
classes. A separate estimate handles larger orders using sparsity through
order 27. Both inputs are supplied in `semigroupUpperOnBand_five`.
[Shifted quotients](../Erdos361/UpperBound/Outer/LowBands/Band5Through27/Glue.lean) ·
[Orbit checks](../Erdos361/Certificates/LowBandsDense/Band5ScanThrough27.lean) ·
[Large orders](../Erdos361/UpperBound/Outer/LowBands/Band5Through27/Middle.lean) ·
[`semigroupUpperOnBand_five`](../Erdos361/UpperBound/Outer/LowBands/Band5Verified.lean)

### 10.7. Assembly and dependence on the target

The proofs through $1/550$, on $[1/550,1/10]$ and on $[1/10,1/5]$
give the outer upper bound. Section 10.5 supplies the middle bound.
Together these give the submonoid estimate of Section 10.3 at every
$0<s\le1/2$. The construction lower bound, reflection and the exact
formula at $c\ge1$ give $f_c(n)=nL_c(n)+o_c(n)$ for every $c>0$.
[`outerSemigroupUpper`](../Erdos361/UpperBound/Outer/Main.lean) ·
[`outerBandsSemigroupUpper`](../Erdos361/UpperBound/Outer/Bands/Main.lean) ·
[Bands 5 through 9](../Erdos361/UpperBound/Outer/LowBands/FromFive.lean) ·
[Outer assembly](../Erdos361/UpperBound/Outer/LowBands/Main.lean) ·
[Combining the ranges](../Erdos361/UpperBound/AllCutoffAssembly.lean) ·
[`generalLeadingTerm`](../Erdos361/UpperBound/Complete.lean) ·
[`leading_term_proved`](../Erdos361/FinalAssembly.lean) ·
[`leading_term`](../Solution.lean)

**The least period.** For $0<c<1$ put $s=\min(c,1-c)$ and take $K$ from
Section 10.2. The only tests on $n$ are divisibility tests through $K$,
so $Q=\operatorname{lcm}(1,\ldots,K)$ works. To obtain the least period,
put $J=\max_{1\le k\le K}J_k(s)$. An index $d\le K$ is active if it is
prime with $R_d(s)>J$ or a proper prime power with $s/d>J$.
Only active tests can change the maximum. Thus their least common multiple
is a gcd period. Conversely, every gcd period $q$ gives $L_c(q)=L_c(0)$
by the gcd identity at zero. Every positive index divides zero, so
$H_s(0)=J$. If an active index failed to divide $q$, then $H_s(q)>J$.
This proves minimality. For $c\ge1$ the coefficient is constant and
$Q=1$ is the least period.
[`leadingCoefficient_gcd`](../Erdos361/UpperBound/FullStatementBridge.lean) ·
[`leadingCoefficientPeriod_isLeast`](../Erdos361/UpperBound/LeadingCoefficientPeriod.lean)

**The limits.** Approximate the finitely many entries of the exact
coefficient table by rationals. This gives the uniform approximation
required in Section 6. The asymptotic just proved supplies the other
condition, so uniqueness gives $\Phi_c=L_c$. Every value $L_c(m)$ recurs
along the progression $m+jQ$ and hence is a subsequential limit of
$f_c(n)/n$. Conversely, on any convergent subsequence the coefficients
tend to the same limit, which belongs to their finite range. Applying
`subsequentialLimits_eq_range_leadingCoefficient` to `leading_term` gives
this conclusion. The [statement check](../scripts/StatementCheck.lean)
transfers it to the Formal Conjectures definition.
[`leadingCoefficient_finite_range`](../Erdos361/UpperBound/FullStatementBridge.lean) ·
[Subsequential limits](../Erdos361/UpperBound/LeadingCoefficientLimits.lean)

The range of $H_s$ consists of $J$ and the scores of the active indices.
Multiples of $Q$ give $J$.
For an active $d=p^e$, choose $n$ divisible by every prime power through
$K$ coprime to $p$, with $p^{e-1}\mid n$ and $p^e\nmid n$. Only $d$
and higher powers of $p$ can then contribute a score above $J$. Among
these the score at $d$ is largest, since $R_p(s)\ge s/p$ and $s/p^j$
decreases with $j$. For $1/2<c<1$, add $c-1/2$ to every value.

**Nonconvergence.** There is also a proof independent of the middle and
outer bounds. For $0<c<1$, odd targets admit all even integers through
$cn$, giving $f_c(n)/n\ge c/2-O(1/n)$. For $s=\min(c,1-c)$ take
$k=\lfloor1/s\rfloor\ge2$. On multiples of $k!$, Section 9 gives

$$
\frac{f_s(n)}n\le\frac{f_{1/k}(n)}n
=\frac{1}{k(k+1)}+o(1).
$$

Since $s>1/(k+1)$, the coefficient on the right is strictly below $s/2$.
For $c>1/2$ reflection adds $c-1/2+o(1)$ to the normalized maximum,
leaving the same strict gap below $c/2$. Thus $f_c(n)/n$ has no limit.
[`exists_factorial_deficit`](../Erdos361/UpperBound/ActualNonconvergence.lean) ·
[`maximumSizeReal_no_limit`](../Solution.lean)
