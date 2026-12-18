module

public import Erdos361.Statement
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Erdős Problem 361: the leading term at every cutoff

For `c > 0` and a positive integer `n`, let `f_c(n)` be the largest size of a set
`A ⊆ {1, …, ⌊c n⌋}` such that `n` is not the sum of any subset of `A`. This is
`maximumSizeReal c n`. Bloom's catalog asks for the size of `f_c(n)` and whether it
depends on `n` in an irregular way.

**Claim.** For every real `c > 0`, `f_c(n) / n - L_c(n) → 0` as `n → ∞`, where

* `L_c(n) = H_c(n)` for `0 < c ≤ 1 / 2`;
* `L_c(n) = c - 1 / 2 + H_{1 - c}(n)` for `1 / 2 < c < 1`;
* `L_c(n) = c - 1 / 2` for `c ≥ 1`.

For `0 < s ≤ 1 / 2`, `H_s(n)` is the largest density among three families of sets
with no subset summing to `n`: the bands of every order `k ≥ 1`, the ramps of every
prime `p ∤ n`, and the multiples of every proper prime power `d ∤ n`.
`leadingCoefficient c n` is `L_c(n)`, and `LeadingTerm` states the claim.

`H_s(n)` is a maximum over finitely many indices, so `L_c(n)` depends on `n` only
through `gcd(n, Q)` for a period `Q` depending on `c`, and takes finitely many values.
At `c = 1 / k` it equals `reciprocalCoefficient k n` for every positive `n`.

`maximumSizeReal` comes from `Erdos361.Statement`, which repeats the definitions of
`Challenge.lean`.
-/

@[expose] public section

namespace Erdos361

/-- The density `J_k(s) = ∑_{j=1}^{k} max(0, min(s, j/k) - j/(k+1))` of the band
construction of order `k` at cutoff `s`. It is the total length below `s` of the open
intervals `(j / (k + 1), j / k)` for `1 ≤ j ≤ k`. The construction takes the integers
`m ≤ s n` with `m / n` in one of these intervals and labels `m` by its `j`. A subset
summing to `n` would have label sum `I` with `I / (k + 1) < 1 < I / k`, and no integer
`I` satisfies `k < I < k + 1`. -/
noncomputable def bandDensity (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, max 0 (min s ((j : ℝ) / k) - (j : ℝ) / (k + 1))

/-- The density `R_p(s) = (1/p) ∑_{j=0}^{p-1} max(0, s - j/(p-1))` of the ramp
construction for a prime `p` at cutoff `s`. For `p ∤ n`, the construction labels the
integers congruent to `-j n` modulo `p` by `j`, for `0 ≤ j < p`, and takes the
integers `m ≤ s n` of label `j` with `m > j n / (p - 1)`. A subset summing to `n` would
have label sum `I ≡ -1` modulo `p`, so `I ≥ p - 1`, and its sum would exceed `n`. -/
noncomputable def rampDensity (p : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range p, max 0 (s - (j : ℝ) / (p - 1))) / p

/-- The densities of all constructions at cutoff `s` for the target `n`: `J_k(s)` for
every `k ≥ 1`, `R_p(s)` for every prime `p` not dividing `n`, and `s / d` for every
proper prime power `d = p ^ e` with `e ≥ 2` not dividing `n`. The last is the density
of the multiples of `d`, whose subset sums are all multiples of `d`. -/
def constructionDensities (s : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ k : ℕ, 0 < k ∧ x = bandDensity k s} ∪
    {x | ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧ x = rampDensity p s} ∪
    {x | ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ ¬ p ^ e ∣ n ∧ x = s / (p : ℝ) ^ e}

/-- `H_s(n)`, the supremum of `constructionDensities s n`. For `0 < s ≤ 1 / 2` the set
is bounded and its supremum is its largest element: an index above
`⌈64 ⌈64 / s⌉ / s⌉` never gives a larger density than the best index below it. So
`H_s(n)` depends on `n` only through finitely many divisibility tests. -/
noncomputable def constructionCoefficient (s : ℝ) (n : ℕ) : ℝ :=
  sSup (constructionDensities s n)

/-- The leading coefficient `L_c(n)` of `f_c(n) / n`. It is `H_c(n)` for `c ≤ 1 / 2`
and `c - 1 / 2 + H_{1 - c}(n)` for `1 / 2 < c < 1`. For `c ≥ 1` it is `c - 1 / 2`,
since then `f_c(n) = ⌊c n⌋ - ⌈n / 2⌉` for every positive `n`. -/
noncomputable def leadingCoefficient (c : ℝ) (n : ℕ) : ℝ :=
  if c ≤ 1 / 2 then constructionCoefficient c n
  else if c < 1 then c - 1 / 2 + constructionCoefficient (1 - c) n
  else c - 1 / 2

/-- The leading term at every real cutoff `c > 0`, with the inclusive endpoint `⌊c n⌋`:
for every `ε > 0`, `|f_c(n) / n - L_c(n)| ≤ ε` for all sufficiently large `n`. -/
def LeadingTerm : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    |(maximumSizeReal c n : ℝ) / n - leadingCoefficient c n| ≤ ε

end Erdos361
