# Arithmetic tables for the two cutoffs

For fixed real $c>0$ and all sufficiently large $n$, these tables give
the largest cardinality $f_c(n)$ of a subset of $[1,\lfloor cn\rfloor]$
with no subset summing to $n$. The [proof guide](exact.md) explains the
upper bounds and the dependence of the threshold on $c$. The tables
group some cases by divisibility first. The formal definition
[`directValue`](../Erdos361/Exact/DirectFormula.lean) starts with the cutoff.

## Reading the tables

For $c\ge1$, return $\lfloor cn\rfloor-\lceil n/2\rceil$. Otherwise set

$$
s=\min(c,1-c),\qquad M=\lfloor sn\rfloor,\qquad H=\lfloor(1-s)n\rfloor,
\qquad N=n-H-1=\lceil sn\rceil-1.
$$

The left column gives $f_s(n)$ and the right gives $f_{1-s}(n)$.
Read the left column for $c\le1/2$ and the right for $c>1/2$.
If $sn$ is an integer then $N=M-1$. Rounding both prefixes down would
change some answers. Write $h=\lfloor n/2\rfloor$, $q$ for the least
positive integer not dividing $n$, and $[P]$ for the indicator of $P$.

Use the following rules in order.

1. If $(q-1)s<1$, use [the multiples row](#multiples-and-reciprocals).
2. If $s$ is a reciprocal, use [the reciprocal row](#multiples-and-reciprocals).
3. For $s<1/4$, use the [outer](#open-bands-below-one-sixth),
   [fifth](#the-fifth-band) or [fourth](#the-fourth-band) band.
4. For $s>1/4$, use the table for [targets outside the multiples of 420](#targets-outside-the-multiples-of-420)
   or the [multiples of 420](#multiples-of-420).

The test in step 1 is equivalent to $q\le\lceil1/s\rceil$. Thus one
can stop looking for a nondivisor at this ceiling unless a later row
explicitly tests a higher index.

## Multiples and reciprocals

If $(q-1)s<1$, the answer is

$$
\left(\lfloor M/q\rfloor+q-2,\quad h-N+\lfloor N/q\rfloor\right).
$$

For $s=1/k$ with $q>k$, every integer through $k$ divides $n$.
Put $T=n/k$, $r=k+1$, $b=[r\text{ odd and } n\bmod r\in\{1,2\}]$.
The answer in the left column is

$$
T-\left\lfloor\frac{n-\binom r2}{r}\right\rfloor+k-2.
$$

For $k=2$ both cutoffs coincide. For $k\ge3$ the right column gives
$h-T+1+\lfloor T/r\rfloor+b$.

[Multiples](../Erdos361/Exact/OuterReal.lean) ·
[Reciprocals](../Erdos361/Exact/ReciprocalExact.lean) ·
[Complements](../Erdos361/Exact/ComplementExact.lean) ·
[Remainder test](../Erdos361/Exact/ComplementValue.lean)

## Common counts in open bands

Let $k=\lfloor1/s\rfloor$ and put

$$
L(z)=\left\lfloor\frac{\sqrt{1+8z}-1}{2}\right\rfloor,\qquad
I_k=M-\frac{n}{k+1}+\lceil k/2\rceil+
 L\left(n-kM+\binom{k}{2}-1\right).
$$

Here $L(z)$ is the largest $j$ with $j(j+1)/2\le z$. The tables use
$I_k$ only when $k+1$ divides $n$. For residue counts write

$$
B_p(X)=\left\lfloor X/p\right\rfloor+
\left\lfloor (X+n)/p\right\rfloor-\left\lfloor n/(p-1)\right\rfloor,
\qquad
R_{p,j}(X)=\sum_{i=0}^{j}\left\lfloor\frac{X-i n/(p-1)}{p}\right\rfloor.
$$

The last index $j$ is inclusive. Every use of $R_{p,j}$ has
$(p-1)\mid n$. For example $R_{7,1}(X)=B_7(X)$ when $6\mid n$.

[Triangular inverse](../Erdos361/Exact/HalfExact.lean) ·
[Interval count](../Erdos361/Exact/OuterActiveRoom.lean) ·
[Prime count](../Erdos361/Exact/OuterPrimeDefs.lean) ·
[Several residues](../Erdos361/Exact/FinalSwitchFloors.lean)

## Open bands below one sixth

Now $1/(k+1)<s<1/k$ with $k\ge6$ and $q\ge k+2$. Set $r=k+1$,
$V=n/r$, $U=n/(r+1)$ and $J=(k+3)/(r(r+1))$.
Use all primes $p\nmid n$ with $k+2\le p\le 2k+1$ for $k\le9$
or $k+2\le p\le2k-3$ for $k\ge10$.
Write $a_p=(2n/(p-1))\bmod2$, an integer since $(p-1)/2$ divides $n$.
Take the maximum in each column over all applicable rows.

| Condition | $f_s(n)$ candidate | $f_{1-s}(n)$ candidate |
| --- | --- | --- |
| $s\ge J$ | $I_k$ | $h-V+1$ |
| $s\le J$ and $k+2\mid n$ | $V-U+\lceil r/2\rceil+r-2$ | $h-N+V-U+1$ |
| $q\in\{k+2,k+3\}$ composite | $\lfloor M/q\rfloor+q-2$ | $h-N+\lfloor N/q\rfloor$ |
| Each indicated prime $p$ | $B_p(M)+(p-1)/2-a_p$ | $h-N+B_p(N)+1-a_p$ |

[Valid rows](../Erdos361/Exact/OuterTableRows.lean) ·
[Prime range](../Erdos361/Exact/OuterProfileData.lean) ·
[Both maxima](../Erdos361/Exact/OuterTableExact.lean)

## The fifth band

Suppose $1/6<s<1/5$. For $60\mid n$ and $7\nmid n$ take
$B_7(M)+3$ and $h-N+B_7(N)+1$. Otherwise, after the multiples test,
$420\mid n$. Maximize each column over the applicable rows.

| Condition | $f_s(n)$ candidate | $f_{1-s}(n)$ candidate |
| --- | --- | --- |
| Always | $I_5$ | $h-n/6+1$ |
| Always | $n/42+7$ | $h-N+n/42+1$ |
| $8\nmid n$ | $\lfloor M/8\rfloor+6$ | $h-N+\lfloor N/8\rfloor$ |
| $11\nmid n$ | $B_{11}(M)+5$ | $h-N+B_{11}(N)+1$ |
| $13\nmid n$ | $R_{13,2}(M)+4$ | $h-N+R_{13,2}(N)+1$ |

[Candidate counts](../Erdos361/Exact/FifthLower.lean) ·
[Both maxima](../Erdos361/Exact/FifthTable.lean)

## The fourth band

Suppose $1/5<s<1/4$. After the multiples test $60\mid n$.
Use the first applicable row to choose the parameters.

| Condition | $p$ | $j$ | $\ell$ | $b$ |
| --- | ---: | ---: | ---: | ---: |
| $7\nmid n$ | 7 | 1 | $1/5$ | $37/150$ |
| $11\nmid n$ | 11 | 2 | $2/9$ | $19/80$ |
| $13\nmid n$ | 13 | 2 | $41/180$ | $47/200$ |
| Otherwise | — | — | $7/30$ | $7/30$ |

| Condition | $f_s(n)$ | $f_{1-s}(n)$ |
| --- | --- | --- |
| $s\le\ell$ and $s<b$ | $n/30+6$ | $h-N+n/30+1$ |
| $\ell<s<b$ | $R_{p,j}(M)+j+2$ | $h-N+R_{p,j}(N)+1$ |
| $s\ge b$ and $s>\ell$ | $I_4$ | $h-n/5+1$ |
| $s=\ell=b$ | $I_4$ | $h-n/5+2$ |

[Thresholds](../Erdos361/Exact/FourthTableComplete.lean) ·
[Counts at a tie](../Erdos361/Exact/FourthTableDefs.lean) ·
[The upper end](../Erdos361/Exact/MiddleDirect.lean)

## Targets outside the multiples of 420

For this section $1/4<s<1/2$ and $s\ne1/3$. The two initial rules
have already handled all targets with $6\nmid n$.

**When $5\nmid n$.** Put $a=[4\nmid n]$. If $a=1$ and $s<1/3$,
the multiples rule applies. The remaining counts are

| Range | $f_s(n)$ | $f_{1-s}(n)$ |
| --- | --- | --- |
| $s<17/36$ | $B_5(M)+2-a$ | $h-N+B_5(N)+1-a$ |
| $s\ge17/36$ | $I_2$ | $n/6+1$ |

[Order five](../Erdos361/Exact/OrderFiveTable.lean)

**When $30\mid n$ and $s<2/5$.** If $4\nmid n$, use
$\lfloor M/4\rfloor+2$ and $h-N+\lfloor N/4\rfloor$.
Otherwise $60\mid n$ and $7\nmid n$. Use the following table.

| Range | $f_s(n)$ | $f_{1-s}(n)$ |
| --- | --- | --- |
| $1/4<s\le31/120$ | $n/20+4$ | $h-N+n/20+1$ |
| $31/120<s<19/60$ | $B_7(M)+3$ | $h-N+B_7(N)+1$ |
| $19/60\le s<1/3$ | $I_3$ | $n/4+1$ |
| $1/3<s\le13/36$ | $n/12+3$ | $h-N+n/12+2$ |
| $13/36<s<2/5$ | $R_{7,2}(M)+2$ | $h-N+R_{7,2}(N)+1$ |

[Below $8/27$](../Erdos361/Exact/EarlyTable.lean) ·
[Near one third](../Erdos361/Exact/ThirdBridge.lean) ·
[Through three eighths](../Erdos361/Exact/ThirdComplete.lean)

**When $30\mid n$ and $s\ge2/5$.** For $s=2/5$ take
$n/10+2$ and $n/5+1$. For $s>2/5$ use the table below, with
$e=[s=3/7]$. When $7\mid n$ the standing exclusion of multiples of
420 implies $4\nmid n$.

| Condition | $f_s(n)$ | $f_{1-s}(n)$ |
| --- | --- | --- |
| $7\nmid n$ and $s<11/24$ | $R_{7,2}(M)+2$ | $h-N+R_{7,2}(N)+1$ |
| $7\mid n$ and $s<4/9$ | $\lfloor M/4\rfloor+2+e$ | $h-N+\lfloor N/4\rfloor+e$ |
| Otherwise | $I_2$ | $n/6+1$ |

[Two fifths](../Erdos361/Exact/MiddleClosed.lean) ·
[Quarter count](../Erdos361/Exact/MiddleTable.lean) ·
[Central interval](../Erdos361/Exact/CentralTable.lean)

## Multiples of 420

Again $1/4<s<1/2$ with $s\ne1/3$. In the rows containing
$R_{p,j}(H)$, use the full reflected endpoint $H$, while
$h-N$ always uses the length $N$ of the reflected prefix.

### From one quarter through three tenths

Put $D=\lceil3n/56\rceil$, $a=[s=79/280\text{ and }8\mid n]$,
and $b=83/280$ when $11\nmid n$ or $b=921/3080$ when $11\mid n$.
In the fourth row use $D+4$ for $X$, except that
$X=\lfloor3n/56\rfloor+7$ at $s=921/3080$.

| Range | $f_s(n)$ | $f_{1-s}(n)$ |
| --- | --- | --- |
| $1/4<s<79/280$ | $n/20+4$ | $h-N+n/20+1$ |
| $79/280\le s<2/7$ | $M-\lfloor13n/56\rfloor+8$ | $\lceil15n/56\rceil+1+a$ |
| $s=2/7$ | $M-\lfloor13n/56\rfloor+4$ | $\lceil15n/56\rceil+1$ |
| $2/7<s\le b$ | $X$ | $h-N+D+1$ |
| $b<s<3/10$, $11\nmid n$ | $R_{11,2}(M)+4$ | $R_{11,7}(H)+4$ |
| $b<s<3/10$, $11\mid n$ | $M-27n/110+7$ | $14n/55+1$ |
| $s=3/10$ | $\lfloor(3n+280)/55\rfloor$ | $\lfloor(14n+85)/55\rfloor$ |

At $s=3/10$ the [three-band construction](../Erdos361/Exact/TenthsAll.lean)
attains both counts. When $11\nmid n$, the order-eleven construction can
tie at $7/10$. The constants in the preceding rows apply at fixed smaller
cutoffs. For example, for fixed $s<2/7$ the gap $2n/7-M$ grows with $n$,
so the change from $+8$ to $+4$ at $2/7$ respects monotonicity.

[First two bands](../Erdos361/Exact/EarlyMultiple.lean) ·
[Switches](../Erdos361/Exact/ThirdRange.lean) ·
[Three tenths](../Erdos361/Exact/Tenths.lean)

### Above three tenths and below one third

Use the first applicable row. The exceptional bit $e$ at $11/36$
equals one when $(n/4620)\bmod39\in\{31,34\}$ and zero otherwise.
It applies only when $11\mid n$.

| Condition | $f_s(n)$ | $f_{1-s}(n)$ |
| --- | --- | --- |
| $11\nmid n$, $s<43/140$ | $R_{11,3}(M)+3$ | $R_{11,6}(H)+4$ |
| $11\nmid n$, $s\ge43/140$ | $I_3$ | $n/4+1$ |
| $s=11/36$ | $I_3$ | $n/4+1+e$ |
| $s>11/36$ | $I_3$ | $n/4+1$ |
| $13\nmid n$, $s\le133/440$ | $3n/55+5$ | $h-N+3n/55+1$ |
| $13\nmid n$, $s>133/440$ | $R_{13,3}(M)+4$ | $R_{13,8}(H)+5$ |
| $13\mid n$, $s<67/220$ | $3n/55+5$ | $h-N+3n/55+1$ |
| $13\mid n$, $s\ge67/220$ | $I_3$ | $n/4+1+[s=67/220]$ |

[Order ten and thirteen](../Erdos361/Exact/TenSideRealBounds.lean) ·
[Order eleven and the exceptional bit](../Erdos361/Exact/ThirdSides.lean)

### Above one third through two fifths

| Condition | $f_s(n)$ | $f_{1-s}(n)$ |
| --- | --- | --- |
| $11\mid n$, $s<23/60$ | $n/12+3$ | $h-N+n/12+2$ |
| $11\mid n$, $s=23/60$ | $n/12+5$ | $n/5+3$ |
| $11\mid n$, $23/60<s<2/5$ | $M-3n/10+5$ | $n/5+1$ |
| $11\nmid n$, $s\le91/240$ | $n/12+3$ | $h-N+n/12+2$ |
| $11\nmid n$, $91/240<s<27/70$ | $R_{11,3}(M)+3$ | $R_{11,6}(H)+4$ |
| $11\nmid n$, $27/70\le s<2/5$ | $M-3n/10+5$ | $n/5+1$ |
| $s=2/5$ | $n/10+2$ | $n/5+1$ |

[Above one third](../Erdos361/Exact/ThirdRange.lean) ·
[From three eighths](../Erdos361/Exact/EighthTable.lean) ·
[Two fifths](../Erdos361/Exact/MiddleClosed.lean)

### Above two fifths through three sevenths

| Condition | $f_s(n)$ | $f_{1-s}(n)$ |
| --- | --- | --- |
| $11\mid n$, $s<59/140$ | $n/10+2$ | $h-N+n/10+1$ |
| $11\mid n$, $59/140\le s<3/7$ | $M-9n/28+4$ | $5n/28+2$ |
| $11\nmid n$, $s\le21/50$ | $n/10+2$ | $h-N+n/10+1$ |
| $11\nmid n$, $21/50<s<71/168$ | $R_{11,4}(M)+3$ | $R_{11,5}(H)+3$ |
| $11\nmid n$, $71/168\le s<3/7$ | $M-9n/28+4$ | $5n/28+2$ |
| $s=3/7$ | $3n/28+3$ | $5n/28+2$ |

[Five rows](../Erdos361/Exact/FifthsBridgeTable.lean) ·
[Three sevenths](../Erdos361/Exact/MiddleTable.lean)

### Above three sevenths and below one half

| Condition | $f_s(n)$ | $f_{1-s}(n)$ |
| --- | --- | --- |
| $11\mid n$, $s<37/84$ | $3n/28+3$ | $h-N+3n/28+2$ |
| $11\mid n$, $s=37/84$ | $I_2$ | $n/6+3$ |
| $11\mid n$, $37/84<s<4/9$ | $I_2$ | $n/6+1$ |
| $11\nmid n$, $s\le61/140$ | $3n/28+3$ | $h-N+3n/28+2$ |
| $11\nmid n$, $61/140<s<4/9$ | $R_{11,4}(M)+3$ | $R_{11,5}(H)+3$ |
| $4/9\le s<1/2$ | $I_2$ | $n/6+1$ |

[Last switches](../Erdos361/Exact/FinalSwitchLower.lean) ·
[The endpoint at four ninths](../Erdos361/Exact/MiddleAll.lean) ·
[The central interval](../Erdos361/Exact/CentralTable.lean)
