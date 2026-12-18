module

public import Erdos361.FinalAssembly
public import Erdos361.Exact.CorrectionPeriod
public import Erdos361.Exact.DirectFormula
public import Erdos361.Exact.ExactSearch

/-!
# Proofs of the exact and asymptotic theorems for Erdős Problem 361

Comparator checks the fourteen targets in this module against the Mathlib-only
statements in `Challenge.lean`. The real cutoff tests are collected here so
both sides elaborate the same auxiliary declarations. The two equalities
at the end of `Counts` identify these tables with those used in the proof.
-/

@[expose] public section

namespace Erdos361

/-- A finite table indexed by the greatest common divisor with a fixed period
approximates the normalized maximum on every sufficiently large input. -/
theorem gcd_table_approximation (c ε : ℚ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSize c n : ℚ) / n - table (n.gcd Q)| ≤ ε :=
  gcd_table_approximation_proved c ε hc hε

/-- Every positive real parameter and tolerance also admit a rational table. -/
theorem real_gcd_table_approximation (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSizeReal c n : ℝ) / n - table (n.gcd Q)| ≤ ε :=
  real_gcd_table_approximation_proved c ε hc hε

/-- The normalized maximum has exactly one limiting profile. The difference
between `f_c(n) / n` and the profile at `n` tends to zero, and to within any
accuracy the profile depends on `n` only through its greatest common divisor
with one fixed period. -/
theorem limiting_profile (c : ℝ) (hc : 0 < c) :
    ∃! profile : ℕ → ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 0 < Q ∧ ∃ table : ℕ → ℚ, ∀ n : ℕ,
        |profile n - table (n.gcd Q)| ≤ ε) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |(maximumSizeReal c n : ℝ) / n - profile n| ≤ ε :=
  limiting_profile_proved c hc

/-- One computable function returns a period, a cutoff and a finite gcd table
for every positive rational parameter and tolerance. -/
theorem computed_gcd_table_approximation :
    ∃ run : ComputedTableInput → ComputedTableOutput, Computable run ∧
      ∀ x : ComputedTableInput, 0 < x.1.decode → 0 < x.2.decode →
        let (Q, N, table) := run x
        0 < Q ∧ 0 < N ∧ table.length = Q + 1 ∧
          ∀ n : ℕ, N ≤ n →
            |(maximumSize x.1.decode n : ℚ) / n - computedTableAt table (n.gcd Q)| ≤
              x.2.decode :=
  computed_gcd_table_approximation_proved

/-- A rational approximation to a positive real parameter within one third of
the tolerance suffices to compute a gcd table and its cutoff. -/
theorem computed_real_gcd_table_approximation :
    ∃ run : ComputedTableInput → ComputedTableOutput, Computable run ∧
      ∀ (c : ℝ) (x : ComputedTableInput), 0 < c → 0 < x.1.decode → 0 < x.2.decode →
        |c - (x.1.decode : ℝ)| ≤ (x.2.decode : ℝ) / 3 →
        let (Q, N, table) := run x
        0 < Q ∧ 0 < N ∧ table.length = Q + 1 ∧
          ∀ n : ℕ, N ≤ n →
            |(maximumSizeReal c n : ℝ) / n - (computedTableAt table (n.gcd Q) : ℝ)| ≤
              (x.2.decode : ℝ) :=
  computed_real_gcd_table_approximation_proved

/-- The leading term at `c = 1 / k` for the inclusive cutoff. -/
theorem reciprocal_leading_term (k : ℕ) (ε : ℚ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(maximumSize (1 / (k : ℚ)) n : ℚ) / n - reciprocalCoefficient k n| ≤ ε :=
  reciprocal_leading_term_proved k ε hk hε

/-- The leading term at `c = 1 / k` for the book's strict cutoff. -/
theorem strict_reciprocal_leading_term (k : ℕ) (ε : ℚ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(strictMaximumSize k n : ℚ) / n - reciprocalCoefficient k n| ≤ ε :=
  strict_reciprocal_leading_term_proved k ε hk hε

/-- The explicit leading coefficient applies to every positive real cutoff. -/
theorem leading_term : LeadingTerm :=
  leading_term_proved

/-- The normalized maximum has no limit at any cutoff strictly between zero and one. -/
theorem maximumSizeReal_no_limit {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ¬∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (maximumSizeReal c n : ℝ) / n)
      Filter.atTop (nhds L) :=
  maximumSizeReal_no_limit_proved hc hu

/-- The exact upper-range formula holds for every real `c ≥ 1`. -/
theorem maximumSizeReal_eq_of_one_le {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : 0 < n) :
    maximumSizeReal c n = ⌊c * n⌋₊ - (n + 1) / 2 :=
  maximumSizeReal_eq_of_one_le_proved hc hn

/-! ## Exact counts

For `0 < c < 1`, the tables give a pair of counts at `s = min c (1 - c)`.
The first uses `M = ⌊s * n⌋₊`. The second uses the endpoint `⌊(1 - s) * n⌋₊`,
so its reflected prefix ends at `N = n - ⌊(1 - s) * n⌋₊ - 1`. In particular,
when `s * n` is a positive integer, `N` is one less than `M`. All
divisions and subtractions in the integer counts are in `ℕ`. The definition `directValue`
selects the applicable column and uses pairing at and above one.
-/

namespace Counts

open Reciprocal

abbrev Row := Reciprocal.OuterRow

-- Give the proof used in the real numeral 2 the same name in both modules.
local instance twoAtLeastTwo : Nat.AtLeastTwo 2 := Nat.instAtLeastTwoHAddOfNat 1

/-- The common base at the join of the two affine pieces of a reciprocal band. -/
noncomputable def bandBaseline (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))

/-- The join of the constant and slope-one pieces of a reciprocal band. -/
noncomputable def bandJoin (k : ℕ) : ℝ := ((k : ℝ) + 3) * bandBaseline k

/-- Use the reflected prefix above half and the original prefix otherwise. -/
noncomputable def outerValue (c : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊c * n⌋₊
  let N := n - M - 1
  let q := leastNondivisor n
  if c ≤ 1 / 2 then M / q + q - 2
  else n / 2 - N + N / q

noncomputable def smallCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let k := ⌈1 / s⌉₊
  if s = 1 / (k : ℝ) then
    (davisValue k n (n / k), complementValue k n ⌊(1 - s) * n⌋₊)
  else (outerValue s n, outerValue (1 - s) n)

/-! ## Outer bands below one sixth and their reflections -/

open Finset
open scoped Classical

def Row.Valid (k : ℕ) (s : ℝ) (n : ℕ) : Row → Prop
  | .active => bandJoin k ≤ s
  | .plateau => s ≤ bandJoin k ∧ k + 2 ∣ n
  | .power q => k + 2 ≤ q ∧ q ≤ k + 3 ∧ ¬ q.Prime ∧ leastNondivisor n = q
  | .prime p => p.Prime ∧ k + 2 ≤ p ∧ p ≤ outerPrimeLimit k ∧ ¬ p ∣ n

def Row.low (k N n : ℕ) : Row → ℕ
  | .active => outerActiveLow k N n
  | .plateau => n / (k + 1) - n / (k + 2) + (k + 2) / 2 + (k + 1 - 2)
  | .power q => N / q + q - 2
  | .prime p => outerPrimeLow p N n

def Row.high (k N n : ℕ) : Row → ℕ
  | .active => n / 2 - n / (k + 1) + 1
  | .plateau => n / 2 - N + (n / (k + 1) - n / (k + 2)) + 1
  | .power q => n / 2 - N + N / q
  | .prime p => outerPrimeHigh p N n

noncomputable def outerRows (k : ℕ) (s : ℝ) (n : ℕ) : Finset Row :=
  (outerRowList k).filter (Row.Valid k s n)

noncomputable def outerBandLow (k : ℕ) (s : ℝ) (N n : ℕ) : ℕ :=
  (outerRows k s n).sup (Row.low k N n)

noncomputable def outerBandHigh (k : ℕ) (s : ℝ) (N n : ℕ) : ℕ :=
  (outerRows k s n).sup (Row.high k N n)

/-- At a reciprocal or off the exceptional progression use the
small-cutoff counts. For all other targets take the best valid row. -/
noncomputable def outerDirectCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if SmallTargets s n then smallCounts s n
  else (outerBandLow ⌊1 / s⌋₊ s ⌊s * n⌋₊ n,
    outerBandHigh ⌊1 / s⌋₊ s (n - ⌊(1 - s) * n⌋₊ - 1) n)

/-! ## Counts between one sixth and one quarter -/

/-- The order-seven progression starts as soon as the prefix exceeds one sixth. -/
noncomputable def fifthCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if 420 ∣ n then (fifthLow M n, fifthHigh N n)
  else if 60 ∣ n then (sevenCount M n + 3, n / 2 - N + sevenCount N n + 1)
  else (outerValue s n, outerValue (1 - s) n)

/-- The exceptional progression for the order-seven count splits
according to divisibility by eleven and thirteen. -/
noncomputable def fourthCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if 420 ∣ n then
    let both (p : ℕ) (l b : ℝ) := (fourthTableLow p s l b M n, fourthTableHigh p s l b N n)
    if 11 ∣ n then
      if 13 ∣ n then both 9 (7 / 30) (7 / 30) else both 13 (41 / 180) (47 / 200)
    else both 11 (2 / 9) (19 / 80)
  else if 60 ∣ n then
    if s < 37 / 150 then (sevenCount M n + 3, n / 2 - N + sevenCount N n + 1)
    else (M - n / 5 + 2 + triangularInverse (n - 4 * M + 5), 3 * n / 10 + 1)
  else (outerValue s n, outerValue (1 - s) n)

/-! ## Order five and the counts around one third -/

/-- The four cases for targets not divisible by six. -/
noncomputable def residueValue (c : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊c * n⌋₊
  let N := n - M - 1
  if ¬ 2 ∣ n then M / 2
  else if c < 1 / 2 then M / 3 + 1
  else if c = 1 / 2 then (n / 2 + 2) / 3 + 1
  else n / 2 - N + N / 3

/-- The two columns of the order-five table, with the residue formulas
on targets outside the multiples of six. -/
noncomputable def orderFiveCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if ¬ 6 ∣ n then (residueValue s n, residueValue (1 - s) n)
  else if s < 1 / 4 ∨ (¬ 4 ∣ n ∧ s < 1 / 3) then
    let q := if 4 ∣ n then 5 else 4
    (M / q + q - 2, n / 2 - N + N / q)
  else if s = 1 / 4 then
    (n / 4 - n / 5 + 4, n / 4 + 1 + n / 20 + if n % 5 = 1 ∨ n % 5 = 2 then 1 else 0)
  else if s = 1 / 3 then
    (n / 3 - n / 4 + 2 + if 4 ∣ n then 1 else 0, n / 4 + 1)
  else if s < 17 / 36 then
    (rampFiveMoreCount M n + 1, n / 2 - N + rampFiveMoreCount N n)
  else (M - n / 3 + 1 + triangularInverse (n - 2 * M), n / 6 + 1)

/-- Select the column for the original cutoff, with the pairing count
when the interval contains the target. -/
noncomputable def directOffThirty (c : ℝ) (n : ℕ) : ℕ :=
  if 1 ≤ c then ⌊c * n⌋₊ - (n + 1) / 2
  else if c ≤ 1 / 2 then (orderFiveCounts c n).1
  else (orderFiveCounts (1 - c) n).2

/-- Use the reflected integer prefix at the higher cutoff. -/
noncomputable def thirdOuterValue (c : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊c * n⌋₊
  let N := n - M - 1
  if 12 ∣ n then
    if c < 1 / 2 then rampFiveCount M n + 2
    else n / 2 - N + rampFiveCount N n + 1
  else outerValue c n

/-- The lower value, including the reciprocal endpoint. -/
noncomputable def thirdValue (c : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊c * n⌋₊
  if c = 1 / 3 then davisValue 3 n (n / 3)
  else if 60 ∣ n then M - n / 4 + 2 + triangularInverse (n - 3 * M + 2)
  else thirdOuterValue c n

/-- The reflected value, including the complementary endpoint. -/
noncomputable def twoThirdsValue (c : ℝ) (n : ℕ) : ℕ :=
  if c = 2 / 3 then
    if 6 ∣ n then n / 4 + 1 else residueValue c n
  else if 60 ∣ n then n / 4 + 1
  else thirdOuterValue c n

/-- The third and its reflection have separate endpoint formulas.
Above the third, the plateau applies on multiples of sixty and
the order-four count applies on the other multiples of thirty. -/
noncomputable def thirdCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if s ≤ 1 / 3 then (thirdValue s n, twoThirdsValue (1 - s) n)
  else if 60 ∣ n then (n / 12 + 3, n / 2 - N + n / 12 + 2)
  else if 30 ∣ n then (M / 4 + 2, n / 2 - N + N / 4)
  else orderFiveCounts s n

noncomputable def thirdTable (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if 19 / 60 ≤ s then thirdCounts s n
  else if s = 3 / 10 then tenthsValues n
  else if 60 ∣ n then
    let N := n - ⌊(1 - s) * n⌋₊ - 1
    (sevenCount ⌊s * n⌋₊ n + 3, n / 2 - N + sevenCount N n + 1)
  else (thirdOuterValue s n, thirdOuterValue (1 - s) n)

/-- At 13/36 the interval wins on every multiple of sixty.
Above it the target residue decides between the two shapes. -/
noncomputable def thirdBridge (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if s < 13 / 36 then
    if 420 ∣ n ∧ s < 19 / 60 ∧ s ≠ 3 / 10 then
      (M - n / 4 + 2 + triangularInverse (n - 3 * M + 2), n / 4 + 1)
    else thirdTable s n
  else if 60 ∣ n ∧ ¬ 7 ∣ n ∧ 13 / 36 < s then
    (sevenMoreCount M n + 2, n / 2 - N + sevenMoreCount N n + 1)
  else thirdCounts s n

/-- At the join with order thirteen the reflected count has two exceptional residues. -/
noncomputable def thirdSideCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  if 420 ∣ n ∧ ¬ 11 ∣ n ∧ s < 43 / 140 ∧ s ≠ 3 / 10 then
    if s < 3 / 10 then (finalRampCount 11 2 M n + 4, finalRampCount 11 7 H n + 4)
    else (finalRampCount 11 3 M n + 3, finalRampCount 11 6 H n + 4)
  else if 4620 ∣ n ∧ s = 11 / 36 then
    (M - n / 4 + 2 + triangularInverse (n - 3 * M + 2),
      n / 4 + 1 + if n / 4620 % 39 = 31 ∨ n / 4620 % 39 = 34 then 1 else 0)
  else thirdBridge s n

def ThirdSideCovered (s : ℝ) (n : ℕ) : Prop :=
  ¬ 420 ∣ n ∨ s = 3 / 10 ∨ (83 / 280 < s ∧ ¬ 11 ∣ n) ∨ 11 / 36 ≤ s

noncomputable def tenSideRealLow (s : ℝ) (n : ℕ) : ℕ :=
  let N := ⌊s * n⌋₊
  if 13 ∣ n then
    if s < 67 / 220 then 3 * n / 55 + 5
    else N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)
  else
    if s ≤ 133 / 440 then 3 * n / 55 + 5
    else finalRampCount 13 3 N n + 4

noncomputable def tenSideRealHigh (s : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊(1 - s) * n⌋₊
  let bands := n / 2 - (n - M - 1) + 3 * n / 55 + 1
  if 13 ∣ n then
    if s < 67 / 220 then bands else if s = 67 / 220 then n / 4 + 2 else n / 4 + 1
  else
    if s ≤ 133 / 440 then bands else finalRampCount 13 8 M n + 5

/-- Three rows fill the gap below one third on multiples of 420.
Divisibility by eleven determines where the two-band count ends. -/
noncomputable def thirdRangeCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if ThirdSideCovered s n then thirdSideCounts s n
  else if s ≤ 921 / 3080 then
    (if s = 921 / 3080 then 3 * n / 56 + 7 else (3 * n + 55) / 56 + 4,
      n / 2 - (n - ⌊(1 - s) * n⌋₊ - 1) + (3 * n + 55) / 56 + 1)
  else if s < 3 / 10 then (⌊s * n⌋₊ - 27 * n / 110 + 7, 14 * n / 55 + 1)
  else (tenSideRealLow s n, tenSideRealHigh s n)

/-! ## The intervals adjacent to the one-third table -/

/-- The reflected count has an extra site at 79/280 on multiples of
eight. At two sevenths the short column uses the untruncated band. -/
noncomputable def earlyMultipleCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if s < 79 / 280 then
    (n / 20 + 4, n / 2 - (n - ⌊(1 - s) * n⌋₊ - 1) + n / 20 + 1)
  else if s ≤ 2 / 7 then
    (⌊s * n⌋₊ - 13 * n / 56 + (if s = 2 / 7 then 4 else 8),
      (15 * n + 55) / 56 + (if s = 79 / 280 ∧ 8 ∣ n then 2 else 1))
  else thirdRangeCounts s n

noncomputable def earlyCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if ¬ 60 ∣ n then (thirdOuterValue s n, thirdOuterValue (1 - s) n)
  else if 420 ∣ n then earlyMultipleCounts s n
  else if s ≤ 31 / 120 then (n / 20 + 4, n / 2 - N + n / 20 + 1)
  else (sevenCount ⌊s * n⌋₊ n + 3, n / 2 - N + sevenCount N n + 1)

/-- On multiples of 420 there is a single switch when eleven divides
the target. Otherwise the order-eleven ramp lies between the two bands. -/
noncomputable def eighthCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  let plateau := (n / 12 + 3, n / 2 - N + n / 12 + 2)
  let rise := (M - 3 * n / 10 + 5, n / 5 + 1)
  if ¬ 420 ∣ n then thirdBridge s n
  else if 11 ∣ n then
    if s < 23 / 60 then plateau
    else if s = 23 / 60 then (n / 12 + 5, n / 5 + 3)
    else rise
  else if s ≤ 91 / 240 then plateau
  else if s < 27 / 70 then
    (finalRampCount 11 3 M n + 3, finalRampCount 11 6 ⌊(1 - s) * n⌋₊ n + 4)
  else rise

/-! ## Counts from two fifths to one half -/

/-- Both floor cutoffs, indexed by the smaller real cutoff. -/
noncomputable def centralCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if ¬ 30 ∣ n then orderFiveCounts s n
  else if s < 11 / 24 ∧ ¬ 7 ∣ n then
    (sevenMoreCount M n + 2, n / 2 - N + sevenMoreCount N n + 1)
  else (M - n / 3 + 1 + triangularInverse (n - 2 * M), n / 6 + 1)

/-- The two columns of the table on multiples of 420. -/
noncomputable def finalSwitchCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  let N := n - H - 1
  let bands := (3 * n / 28 + 3, n / 2 - N + 3 * n / 28 + 2)
  let low := M - n / 3 + 1 + triangularInverse (n - 2 * M)
  if 11 ∣ n then
    if s < 37 / 84 then bands
    else if s = 37 / 84 then (low, n / 6 + 3)
    else (low, n / 6 + 1)
  else if s ≤ 61 / 140 then bands
  else (finalRampCount 11 4 M n + 3, finalRampCount 11 5 H n + 3)

/-- Both literal floors. At three sevenths the reflected count on
multiples of 420 loses one compared with the plateau to its right. -/
noncomputable def middleCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if s < 4 / 9 ∧ 210 ∣ n then
    if 4 ∣ n then
      if s = 3 / 7 then (3 * n / 28 + 3, 5 * n / 28 + 2) else finalSwitchCounts s n
    else
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      let e := if s = 3 / 7 then 1 else 0
      (⌊s * n⌋₊ / 4 + 2 + e, n / 2 - N + N / 4 + e)
  else centralCounts s n

noncomputable def fifthsBridgeCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  let N := n - H - 1
  let two := (n / 10 + 2, n / 2 - N + n / 10 + 1)
  let three := (M - 9 * n / 28 + 4, 5 * n / 28 + 2)
  if 11 ∣ n then
    if s < 59 / 140 then two else three
  else if s ≤ 21 / 50 then two
  else if s < 71 / 168 then (finalRampCount 11 4 M n + 3, finalRampCount 11 5 H n + 3)
  else three

/-- Between two fifths and three sevenths use the five-row table
for the two rounded cutoffs on multiples of 420. -/
noncomputable def middleClosedCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if s = 2 / 5 then
    if 30 ∣ n then (n / 10 + 2, n / 5 + 1)
    else (directOffThirty (2 / 5) n, directOffThirty (3 / 5) n)
  else if s < 3 / 7 ∧ 420 ∣ n then
    fifthsBridgeCounts s n
  else middleCounts s n

/-! ## Selection of the count -/

/-- The first column uses the floor at the smaller cutoff. The second
uses the floor at its reflection, even when the product is an integer. -/
noncomputable def middleDirectCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if 2 / 5 ≤ s then middleClosedCounts s n
  else if 3 / 8 ≤ s then eighthCounts s n
  else if 8 / 27 ≤ s then thirdRangeCounts s n
  else if 1 / 4 < s then earlyCounts s n
  else if s = 1 / 4 then
    (davisValue 4 n (n / 4), complementValue 4 n ⌊(1 - 1 / 4 : ℝ) * n⌋₊)
  else if 60 ∣ n then
    let M := ⌊s * n⌋₊
    (M - n / 5 + 2 + triangularInverse (n - 4 * M + 5), 3 * n / 10 + 1)
  else (outerValue s n, outerValue (1 - s) n)

/-- At a reciprocal endpoint use the inclusive formula for the first
column and the complementary formula for the second. -/
noncomputable def sixthCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if 37 / 150 ≤ s then middleDirectCounts s n
  else if 1 / 5 < s then fourthCounts s n
  else if s = 1 / 5 then
    (davisValue 5 n (n / 5), complementValue 5 n ⌊(1 - 1 / 5 : ℝ) * n⌋₊)
  else if 1 / 6 < s then fifthCounts s n
  else if s = 1 / 6 then
    (davisValue 6 n (n / 6), complementValue 6 n ⌊(1 - 1 / 6 : ℝ) * n⌋₊)
  else smallCounts s n

noncomputable def sixthValue (c : ℝ) (n : ℕ) : ℕ :=
  if 1 ≤ c then ⌊c * n⌋₊ - (n + 1) / 2
  else if c ≤ 1 / 2 then (sixthCounts c n).1
  else (sixthCounts (1 - c) n).2

/-- Use the outer columns on (0, 1/6) and (5/6, 1). The middle
table includes the endpoints 1/6 and 5/6. At and above one,
the count is given by pairing. -/
noncomputable def directValue (c : ℝ) (n : ℕ) : ℕ :=
  if c < 1 / 6 then (outerDirectCounts c n).1
  else if 5 / 6 < c ∧ c < 1 then (outerDirectCounts (1 - c) n).2
  else sixthValue c n

/-! ## The square-root correction -/

/-- Amount contributed by the initial segment in the interval construction. -/
noncomputable def intervalRoot (c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * ((1 - (⌊1 / c⌋₊ : ℝ) * c) * n))

/-- The interval contributes the square-root term even when its leading
coefficient only ties another construction. -/
noncomputable def squareRootCorrection (c : ℝ) (n : ℕ) : ℝ :=
  if c < 1 / 2 ∧ leadingCoefficient c n = intervalSlope c then intervalRoot c n else 0

/-- The public count agrees definitionally with the one used in the proof. -/
theorem directValue_eq : directValue = Reciprocal.directValue := rfl

/-- Both tables use the same square-root correction, including at ties. -/
theorem squareRootCorrection_eq : squareRootCorrection = Reciprocal.squareRootCorrection := rfl

end Counts

/-- At every fixed positive cutoff the arithmetic count is eventually exact. -/
theorem eventual_exact (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, maximumSizeReal c n = Counts.directValue c n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_gt_atTop 0).and (Reciprocal.maximumSizeReal_direct hc))
  exact ⟨N, (hN N le_rfl).1, fun n hn => (hN n hn).2⟩

/-- The absolute error after the linear and square-root terms is bounded
uniformly in all sufficiently large targets at each fixed positive cutoff. -/
theorem square_root_bound (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(maximumSizeReal c n : ℝ) -
        (leadingCoefficient c n * n + Counts.squareRootCorrection c n)| ≤ C := by
  obtain ⟨C, hC⟩ := Reciprocal.square_root_direct hc
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Filter.eventually_gt_atTop 0).and hC)
  exact ⟨C, N, (hN N le_rfl).1, fun n hn => (hN n hn).2 trivial⟩

/-- The exact counts at the strict and inclusive reciprocal endpoints
hold above a common threshold for each fixed positive denominator. -/
theorem reciprocal_exact (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      strictMaximumSize k n = Reciprocal.davisValue k n ((n - 1) / k) ∧
      maximumSize (1 / (k : ℚ)) n = Reciprocal.davisValue k n (n / k) :=
  Reciprocal.davis_exact k hk

/-- The finite search evaluates the maximum on every target, including
those below the threshold for the arithmetic formula. -/
theorem all_targets (c : ℝ) (_hc : 0 < c) :
    maximumSizeReal c = fun n : ℕ => Exact.finiteMaximum ⌊c * n⌋₊ n :=
  funext fun n : ℕ => (Exact.finiteMaximum_eq ⌊c * n⌋₊ n).symm

end Erdos361
