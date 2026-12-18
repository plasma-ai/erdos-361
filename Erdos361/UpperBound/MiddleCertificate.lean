module

public import Erdos361.UpperBound.MiddleScores
import Mathlib.Data.Finset.NatDivisors

/-! # Finite comparisons on the middle range of cutoffs -/

@[expose] public section

namespace Erdos361

/-- A bound on multiples of a divisor, affine on a closed cutoff interval.
A point bound is recorded with identical endpoints and slope zero. -/
structure MiddleRow where
  divisor : ℕ
  lo : ℚ
  hi : ℚ
  slope : ℚ
  bias : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Monotonicity to the left and site counting to the right extend each row. -/
def MiddleRow.extended (r : MiddleRow) (s : ℝ) : ℝ :=
  r.slope * min (r.hi : ℝ) (max (r.lo : ℝ) s) + r.bias + max 0 (s - r.hi)

/-- The seven point bounds followed by the twenty closed interval bounds. -/
def middleRows : List MiddleRow := [
  ⟨60060, 7/30, 7/30, 0, 1/30⟩,
  ⟨420, 79/280, 79/280, 0, 1/20⟩,
  ⟨4620, 921/3080, 921/3080, 0, 3/56⟩,
  ⟨60060, 67/220, 67/220, 0, 3/55⟩,
  ⟨4620, 23/60, 23/60, 0, 1/12⟩,
  ⟨4620, 59/140, 59/140, 0, 1/10⟩,
  ⟨4620, 37/84, 37/84, 0, 3/28⟩,
  ⟨1, 1/5, 1/2, 1/2, 0⟩,
  ⟨2, 1/5, 1/2, 1/3, 0⟩,
  ⟨6, 1/5, 1/3, 1/4, 0⟩,
  ⟨6, 1/3, 17/36, 2/5, -1/20⟩,
  ⟨12, 1/5, 1/4, 1/5, 0⟩,
  ⟨12, 1/4, 1/3, 2/5, -1/20⟩,
  ⟨30, 1/3, 2/5, 1/4, 0⟩,
  ⟨30, 2/5, 11/24, 3/7, -1/14⟩,
  ⟨60, 1/5, 37/150, 2/7, -1/42⟩,
  ⟨60, 31/120, 19/60, 2/7, -1/42⟩,
  ⟨60, 13/36, 2/5, 3/7, -1/14⟩,
  ⟨210, 2/5, 4/9, 1/4, 0⟩,
  ⟨420, 2/9, 19/80, 3/11, -3/110⟩,
  ⟨420, 83/280, 3/10, 3/11, -3/110⟩,
  ⟨420, 3/10, 43/140, 4/11, -3/55⟩,
  ⟨420, 91/240, 27/70, 4/11, -3/55⟩,
  ⟨420, 21/50, 71/168, 5/11, -1/11⟩,
  ⟨420, 61/140, 4/9, 5/11, -1/11⟩,
  ⟨4620, 41/180, 47/200, 3/13, -1/52⟩,
  ⟨4620, 133/440, 11/36, 4/13, -1/26⟩]

/-- Minimal and maximal gcd representatives for the middle coefficient profiles. -/
def middleClasses : List (ℕ × ℕ) :=
  [(1, 15015), (2, 20020), (6, 6006), (12, 12012), (30, 4290), (60, 8580),
   (210, 30030), (420, 5460), (4620, 4620), (60060, 60060)]

open scoped Pointwise in
private def middleDivisors : Finset ℕ :=
  (([4, 3, 5, 7, 11, 13] : List ℕ).map Nat.divisors).prod

private theorem middleDivisors_eq : middleDivisors = Nat.divisors 60060 := by
  rw [middleDivisors, ← List.nat_divisors_prod]
  rfl

set_option maxRecDepth 4096 in
private theorem covers_middleDivisors :
    ∀ g ∈ middleDivisors, ∃ c ∈ middleClasses, c.1 ∣ g ∧ g ∣ c.2 := by
  decide

/-- Every target belongs to one of the ten intervals of divisibility classes. -/
theorem middle_class_exists (n : ℕ) :
    ∃ c ∈ middleClasses, c.1 ∣ n ∧ Nat.gcd n 60060 ∣ c.2 := by
  have hg : Nat.gcd n 60060 ∈ middleDivisors := by
    rw [middleDivisors_eq]
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., by decide⟩
  obtain ⟨c, hc, hd, hgcd⟩ := covers_middleDivisors _ hg
  exact ⟨c, hc, hd.trans (Nat.gcd_dvd_left ..), hgcd⟩

/-- Missing any divisor of the middle period at the upper representative
forces that divisor to be missing at the target. -/
theorem middle_not_dvd_of_upper {d n u : ℕ} (hd : d ∣ 60060)
    (hg : Nat.gcd n 60060 ∣ u) (hu : ¬ d ∣ u) : ¬ d ∣ n :=
  fun hn => hu ((Nat.dvd_gcd hn hd).trans hg)

private structure MiddleCell where
  hi : ℚ
  rowIndex : ℕ
  score : MiddleScore

private def middleCells : ℕ → List MiddleCell
  | 1 => [
      ⟨1/2, 7, .ramp 2⟩]
  | 2 => [
      ⟨1/2, 8, .ramp 3⟩]
  | 6 => [
      ⟨1/3, 9, .four⟩, ⟨17/36, 10, .ramp 5⟩, ⟨1/2, 10, .seed 2⟩]
  | 12 => [
      ⟨1/4, 11, .ramp 5⟩, ⟨1/3, 12, .ramp 5⟩, ⟨17/36, 10, .ramp 5⟩,
      ⟨1/2, 10, .seed 2⟩]
  | 30 => [
      ⟨1/3, 9, .four⟩, ⟨2/5, 13, .four⟩, ⟨11/24, 14, .ramp 7⟩,
      ⟨1/2, 14, .seed 2⟩]
  | 60 => [
      ⟨37/150, 15, .ramp 7⟩, ⟨1/4, 15, .seed 4⟩, ⟨31/120, 16, .seed 4⟩,
      ⟨19/60, 16, .ramp 7⟩, ⟨1/3, 16, .seed 3⟩, ⟨13/36, 17, .seed 3⟩,
      ⟨2/5, 17, .ramp 7⟩, ⟨11/24, 14, .ramp 7⟩, ⟨1/2, 14, .seed 2⟩]
  | 210 => [
      ⟨1/3, 9, .four⟩, ⟨2/5, 13, .four⟩, ⟨4/9, 18, .four⟩,
      ⟨1/2, 18, .seed 2⟩]
  | 420 => [
      ⟨2/9, 19, .seed 5⟩, ⟨19/80, 19, .ramp 11⟩, ⟨1/4, 19, .seed 4⟩,
      ⟨79/280, 1, .seed 4⟩, ⟨2/7, 1, .seed 7⟩, ⟨83/280, 20, .seed 7⟩,
      ⟨3/10, 20, .ramp 11⟩, ⟨43/140, 21, .ramp 11⟩, ⟨1/3, 21, .seed 3⟩,
      ⟨91/240, 22, .seed 3⟩, ⟨27/70, 22, .ramp 11⟩, ⟨2/5, 22, .seed 5⟩,
      ⟨21/50, 23, .seed 5⟩, ⟨71/168, 23, .ramp 11⟩, ⟨3/7, 23, .seed 7⟩,
      ⟨61/140, 24, .seed 7⟩, ⟨4/9, 24, .ramp 11⟩, ⟨1/2, 18, .seed 2⟩]
  | 4620 => [
      ⟨41/180, 25, .seed 5⟩, ⟨47/200, 25, .ramp 13⟩, ⟨1/4, 25, .seed 4⟩,
      ⟨79/280, 1, .seed 4⟩, ⟨2/7, 1, .seed 7⟩, ⟨921/3080, 2, .seed 7⟩,
      ⟨3/10, 2, .seed 10⟩, ⟨133/440, 26, .seed 10⟩, ⟨11/36, 26, .ramp 13⟩,
      ⟨1/3, 26, .seed 3⟩, ⟨23/60, 4, .seed 3⟩, ⟨2/5, 4, .seed 5⟩,
      ⟨59/140, 5, .seed 5⟩, ⟨3/7, 5, .seed 7⟩, ⟨37/84, 6, .seed 7⟩,
      ⟨1/2, 6, .seed 2⟩]
  | 60060 => [
      ⟨7/30, 0, .seed 5⟩, ⟨1/4, 0, .seed 4⟩, ⟨79/280, 1, .seed 4⟩,
      ⟨2/7, 1, .seed 7⟩, ⟨921/3080, 2, .seed 7⟩, ⟨3/10, 2, .seed 10⟩,
      ⟨67/220, 3, .seed 10⟩, ⟨1/3, 3, .seed 3⟩, ⟨23/60, 4, .seed 3⟩,
      ⟨2/5, 4, .seed 5⟩, ⟨59/140, 5, .seed 5⟩, ⟨3/7, 5, .seed 7⟩,
      ⟨37/84, 6, .seed 7⟩, ⟨1/2, 6, .seed 2⟩]
  | _ => []

/-- Coefficients of the segment of the extended row containing the cell. -/
private def MiddleRow.line (r : MiddleRow) (a b : ℚ) : ℚ × ℚ :=
  if b ≤ r.lo then (0, r.slope*r.lo+r.bias)
  else if r.hi ≤ a then (1, r.slope*r.hi+r.bias-r.hi)
  else (r.slope, r.bias)

private theorem MiddleRow.extended_eq_line (r : MiddleRow) (a b : ℚ)
    (hrow : r.lo ≤ r.hi) (hcell : b ≤ r.lo ∨ r.hi ≤ a ∨ r.lo ≤ a ∧ b ≤ r.hi)
    {s : ℝ} (has : (a : ℝ) ≤ s) (hsb : s ≤ (b : ℝ)) :
    r.extended s = ((r.line a b).1 : ℝ)*s + (r.line a b).2 := by
  have hr : (r.lo : ℝ) ≤ r.hi := by exact_mod_cast hrow
  unfold extended line
  by_cases hl : b ≤ r.lo
  · have hs : s ≤ (r.lo : ℝ) := hsb.trans (by exact_mod_cast hl)
    simp [hl, max_eq_left hs, min_eq_right hr, max_eq_left (sub_nonpos.mpr (hs.trans hr))]
  · by_cases hu : r.hi ≤ a
    · have hs : (r.hi : ℝ) ≤ s := (show (r.hi : ℝ) ≤ a by exact_mod_cast hu).trans has
      simp [hl, hu, max_eq_right (hr.trans hs), min_eq_left hs, max_eq_right (sub_nonneg.mpr hs)]
      ring
    · obtain ⟨hlo, hhi⟩ := (hcell.resolve_left hl).resolve_left hu
      have hsl : (r.lo : ℝ) ≤ s := (show (r.lo : ℝ) ≤ a by exact_mod_cast hlo).trans has
      have hsu : s ≤ (r.hi : ℝ) := hsb.trans (by exact_mod_cast hhi)
      simp [hl, hu, max_eq_right hsl, min_eq_right hsu, max_eq_left (sub_nonpos.mpr hsu)]

private def MiddleCell.Valid (x : MiddleCell) (l u : ℕ) (a : ℚ) : Prop :=
  let r := middleRows[x.rowIndex]?.getD default
  let (m, h) := r.line a x.hi
  let z := (a+x.hi)/2
  r ∈ middleRows ∧ r.divisor ∣ l ∧ x.score ∈ MiddleScore.all ∧ x.score.Available u ∧
    r.lo ≤ r.hi ∧ (x.hi ≤ r.lo ∨ r.hi ≤ a ∨ r.lo ≤ a ∧ x.hi ≤ r.hi) ∧
    m*a+h ≤ x.score.witness z a ∧ m*x.hi+h ≤ x.score.witness z x.hi

private instance (x : MiddleCell) (l u : ℕ) (a : ℚ) : Decidable (x.Valid l u a) := by
  unfold MiddleCell.Valid
  dsimp only
  infer_instance

private def verifyMiddleCells (l u : ℕ) (a : ℚ) : List MiddleCell → Bool
  | [] => decide (a = 1/2)
  | x :: xs => decide (x.Valid l u a) && verifyMiddleCells l u x.hi xs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem middleChecks : ∀ c ∈ middleClasses,
    verifyMiddleCells c.1 c.2 (1/5) (middleCells c.1) = true := by decide +kernel

private def MiddleScore.testDivisor : MiddleScore → ℕ
  | .seed _ => 1
  | .ramp p => p
  | .four => 4

private theorem score_available_of_upper {d : MiddleScore} (hd : d ∈ MiddleScore.all)
    {n u : ℕ} (hg : Nat.gcd n 60060 ∣ u) (ha : d.Available u) : d.Available n := by
  have htests : ∀ j ∈ MiddleScore.all, j.testDivisor ∣ 60060 := by decide
  have htest := htests d hd
  cases d with
  | seed k => exact ha
  | ramp p => exact ⟨ha.1, middle_not_dvd_of_upper htest hg ha.2⟩
  | four => exact middle_not_dvd_of_upper htest hg ha

private theorem middleCells_sound {l u n : ℕ} (hl : l ∣ n)
    (hu : Nat.gcd n 60060 ∣ u) {s : ℝ} (hs : s ≤ 1/2)
    {cells : List MiddleCell} {a : ℚ} (hv : verifyMiddleCells l u a cells = true)
    (has : (a : ℝ) ≤ s) (hstart : a ≠ 1/2 ∨ (a : ℝ) < s) :
    ∃ r ∈ middleRows, r.divisor ∣ n ∧ ∃ d ∈ MiddleScore.all, d.Available n ∧ r.extended s ≤ d.value s := by
  induction cells generalizing a with
  | nil =>
    have ha : a = 1/2 := of_decide_eq_true hv
    rcases hstart with h | h
    · exact (h ha).elim
    · rw [ha] at h
      norm_num at h
      linarith
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := Bool.and_eq_true_iff.mp hv
    have hxv := of_decide_eq_true hx
    let r := middleRows[x.rowIndex]?.getD default
    obtain ⟨hr, hd, hm, hav, hrow, hcell, hleft, hright⟩ := hxv
    by_cases hxb : s ≤ (x.hi : ℝ)
    · refine ⟨r, hr, hd.trans hl, x.score, hm, score_available_of_upper hm hu hav, ?_⟩
      rw [r.extended_eq_line a x.hi hrow hcell has hxb]
      exact x.score.certifies_value a x.hi ((a+x.hi)/2) (r.line a x.hi).1
        (r.line a x.hi).2 hleft hright has hxb
    · exact ih hxs (le_of_lt (lt_of_not_ge hxb)) (Or.inr (lt_of_not_ge hxb))

/-- For each real middle cutoff and every target, a single applicable extended
row is no greater than an available lower construction at that cutoff. -/
theorem middle_certificate {n : ℕ} {s : ℝ} (hs : 1/5 ≤ s) (ht : s ≤ 1/2) :
    ∃ r ∈ middleRows, r.divisor ∣ n ∧ ∃ d ∈ MiddleScore.all, d.Available n ∧ r.extended s ≤ d.value s := by
  obtain ⟨c, hc, hlow, hupp⟩ := middle_class_exists n
  exact middleCells_sound hlow hupp ht (middleChecks c hc) (by norm_num; exact hs) (Or.inl (by decide +kernel))

end Erdos361
