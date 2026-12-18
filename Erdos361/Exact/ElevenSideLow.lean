module

public import Erdos361.Exact.ElevenSideData
import Erdos361.Exact.ElevenSideDoubled
import Erdos361.Exact.ElevenSideTripled
import Erdos361.UpperBound.Rows.Row21.Low
import Erdos361.UpperBound.Rows.T5b.PureSix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two reverse pairings above three tenths -/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Keeping the top window separate bounds the scale from below.
The trimmed arrangement bounds it from above, since zero trim
cannot attain the benchmark strictly above three tenths. -/
theorem eleven_side_low_bounds (D : ElevenSideData U S P a s) (ha : a ≤ 39 / 1000) :
    12 * s - 9 / 5 ≤ (6 * ⌊s / a⌋₊ + 5) * a ∧
    (105 * ⌊s / a⌋₊ - 110) * a ≤ 210 * s - 37 := by
  have hs : 0 ≤ s := by linarith [D.hl]
  have hbud : 3 * s + 2 * a ≤ 1 := by linarith [D.hu]
  have hgate := fun t u ht htu hu hb hsum =>
    eleven_side_tripled D ha t u ht htu hu hb (Or.inl hsum)
  have hK : 1 ≤ ⌊s / a⌋₊ :=
    Nat.le_floor (by rw [le_div_iff₀ D.ha, Nat.cast_one]; linarith [D.hl])
  have hK₀ : (⌊s / a⌋₊ : ℝ) * a ≤ s := (le_div_iff₀ D.ha).mp (Nat.floor_le (div_nonneg hs D.ha.le))
  have hK₁ : s < ((⌊s / a⌋₊ : ℝ) + 1) * a := (div_lt_iff₀ D.ha).mp (Nat.lt_floor_add_one (s / a))
  have hm := D.hm
  unfold Row21.bound at hm
  constructor
  · have h := Row21.topSeparate_profile_le D.hP D.ha hK hK₀ hK₁ hbud (eleven_side_top D ha) hgate
    linarith
  · have h := Row21.trimmed_profile_le D.hP D.ha hs hbud hgate
    rcases le_total ((2 * s - (⌊s / a⌋₊ - 1) * a - (1 + a) / 3) / 2) 0 with hD | hD
    · rw [max_eq_left hD] at h
      linarith [D.hl]
    · rw [max_eq_right hD] at h
      linarith

/-- Eleven or more windows make the two scale bounds incompatible.
The comparison uses only the lower bound on the number of windows. -/
theorem eleven_side_low (D : ElevenSideData U S P a s) (ha : a ≤ s / 11) : False := by
  obtain ⟨hl, hu⟩ := eleven_side_low_bounds D (by linarith [D.hu])
  have hK : 11 ≤ ⌊s / a⌋₊ := Nat.le_floor (by rw [le_div_iff₀ D.ha]; push_cast; linarith)
  have hKa := mul_le_mul_of_nonneg_right (show (11 : ℝ) ≤ ⌊s / a⌋₊ by exact_mod_cast hK) D.ha.le
  linarith [D.hu]

/-- The trimmed bound on the tenth wedge applies on both sides of seven
twenty-thirds, including at the lower endpoint of the scale range. -/
theorem eleven_side_ten_bound (D : ElevenSideData U S P a s) (hb : a ≤ s / 10) :
    940 * a ≤ 210 * s - 37 := by
  have h := (eleven_side_low_bounds D (by linarith [D.hu])).2
  have hK : 10 ≤ ⌊s / a⌋₊ := Nat.le_floor (by rw [le_div_iff₀ D.ha]; push_cast; linarith)
  have hKa := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ ⌊s / a⌋₊ by exact_mod_cast hK) D.ha.le
  linarith

/-- On the left part of the tenth wedge, one doubled pair, three
tripled pairs and two sixth powers cover all ten windows. -/
theorem eleven_side_ten (D : ElevenSideData U S P a s) (hs : s ≤ 7 / 23)
    (ha : s / 11 ≤ a) (hb : a ≤ s / 10) : False := by
  have hl := D.hl
  have hU := eleven_side_ten_bound D hb
  have hpair := eleven_side_doubled D ha
  have hgate := eleven_side_tripled D (by linarith)
  have h04 := hpair s (s - 4 * a) (by linarith) (by linarith) (by linarith)
  have h19 := hgate (s - 9 * a) (s - a) (by linarith) (by linarith) (by linarith)
    (by linarith) (Or.inl (by linarith))
  have h28 := hgate (s - 8 * a) (s - 2 * a) (by linarith) (by linarith) (by linarith)
    (by linarith) (Or.inl (by linarith))
  have h37 := hgate (s - 7 * a) (s - 3 * a) (by linarith) (by linarith) (by linarith)
    (by linarith) (Or.inl (by linarith))
  have h5 := T5b.pureSixGate (t := s - 5 * a) D.hP D.hS (by linarith) (by linarith) D.hR
    (by linarith) (by linarith)
  have h6 := T5b.pureSixGate (t := s - 6 * a) D.hP D.hS (by linarith) (by linarith) D.hR
    (by linarith) (by linarith)
  have hsum := windowTelescoping D.hP s 10 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  have hm := D.hm
  unfold Row21.bound at hm
  linarith only [hsum, hm, h04, h19, h28, h37, h5, h6, hU, hs]

end Erdos361.Reciprocal
