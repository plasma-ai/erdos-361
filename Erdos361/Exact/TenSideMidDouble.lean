module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidDoubleNineteen
import Erdos361.UpperBound.Rows.Row3.DoubleGrowth
import all Erdos361.UpperBound.Rows.Row26.LeftGrowth
import Erdos361.UpperBound.Rows.Row3.Doubling
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Doubling at the switch on multiples of 60060

Every fixed quotient forces strict loss. In the remaining case the
doubled projection grows, leaving positive mass four windows below
the cutoff.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row3

set_option maxHeartbeats 500000 in
/-- For the small orders there is enough slack to add a positive
constant to the trim in both tables. From order 31 on, compare the
label density with the maximum switching point 1/8 + 1/62. -/
private theorem ten_side_double_table {a q X Y p : ℝ} {e j : ℕ} (ha : 1099 / 20000 ≤ a)
    (hb : a < 24 / 385) (hqa : a ≤ q) (hqa' : q - a ≤ 2 * a)
    (htrim : 67 / 220 - 3 * a - q = max 0 ((6 * (67 / 220) - 1 - 15 * a) / 4))
    (he : 0 < e) (heD : ¬ e ∣ 60060) (hj : 1 ≤ j)
    (hex : ¬((e = 8 ∨ e = 9 ∨ e = 19) ∧ j = (e + 4) / 8 + 1))
    (hX : X ≤ a / 4) (hXY : X + Y ≤ a / 2) (hY : ((2 * j - 1 : ℕ) : ℝ) * a ≤ e * Y)
    (hp : p * e ≤ j * (q - a)) : a / 2 + X + p + (67 / 220 - 3 * a - q) < 3 / 55 := by
  rcases le_or_gt 31 e with he31 | he31
  · have hlarge : 3 * a / 4 + 35 / 248 * (q - a) + (67 / 220 - 3 * a - q) < 3 / 55 := by
      rcases max_choice 0 ((6 * (67 / 220) - 1 - 15 * a) / 4) with h | h <;>
        rw [h] at htrim <;> linarith only [htrim, ha, hb]
    have heR : (31 : ℝ) ≤ e := by exact_mod_cast he31
    have he₀ : (0 : ℝ) < e := by linarith
    have hY' : (2 * j - 1 : ℝ) * a ≤ e * Y := by
      rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hY
    apply (mul_lt_mul_iff_of_pos_right he₀).mp
    have hm := mul_lt_mul_of_pos_right hlarge he₀
    rcases le_total (j : ℝ) (35 / 248 * e) with h | h
    · have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hqa)
      linarith only [hm, hp, hh, mul_le_mul_of_nonneg_right hX he₀.le]
    · have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hqa')
      have he' := mul_le_mul_of_nonneg_right heR (by linarith : 0 ≤ a)
      linarith only [hm, hp, hh, he', hY', mul_le_mul_of_nonneg_right hXY he₀.le]
  let δ := 67 / 220 - 3 * a - q + 1 / 100000
  have hA : ∀ z ∈ doubleSidesA, (3 * a / 4 + δ - 3 / 55) * z.1 + z.2 * (q - a) ≤ 0 := by
    intro z hz
    simp only [doubleSidesA, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases max_choice 0 ((6 * (67 / 220) - 1 - 15 * a) / 4) with h | h <;>
      rw [h] at htrim <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [δ] <;> linarith only [ha, hb, htrim]
  have hB : ∀ z ∈ doubleSidesB, (a + δ - 3 / 55) * z.1 + a - z.2 * (2 * a - (q - a)) ≤ 0 := by
    intro z hz
    simp only [doubleSidesB, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases max_choice 0 ((6 * (67 / 220) - 1 - 15 * a) / 4) with h | h <;>
      rw [h] at htrim <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [δ] <;> linarith only [ha, hb, htrim]
  have h := double_fin he he31 heD hj hex hqa hqa' hA hB hX hXY hY hp
  unfold δ at h
  linarith only [h]

theorem ten_side_mid_double {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : TenSideMidSwitch U S P a)
    (ha : 1099 / 20000 ≤ a) (hb : a < 24 / 385) :
    a ≤ 67 / 1100 ∧ 3 / 55 - 7 * a / 8 - max 0 ((6 * (67 / 220) - 1 - 15 * a) / 4) ≤
      P (67 / 220 - 4 * a) := by
  have ha₀ : 0 < a := by linarith
  let δ := max 0 ((6 * (67 / 220) - 1 - 15 * a) / 4)
  let q := 67 / 220 - δ - 3 * a
  have hδ : 0 ≤ δ := le_max_left _ _
  have hδ' : (6 * (67 / 220) - 1 - 15 * a) / 4 ≤ δ := le_max_right _ _
  have htrim : 67 / 220 - 3 * a - q = δ := by dsimp [q]; ring
  have hqa : a ≤ q := by
    unfold δ at htrim
    rcases max_choice 0 ((6 * (67 / 220) - 1 - 15 * a) / 4) with h | h <;>
      rw [h] at htrim <;> linarith
  have hqt : q ≤ 67 / 220 - 3 * a := by linarith only [htrim, hδ]
  have hq2 : 2 * (67 / 220 - a + 2 * q) ≤ 1 + a := by
    linarith only [htrim, hδ']
  have hz₁ := D.hp (67 / 220 - a) (67 / 220 - a) (by linarith) (by linarith) (by linarith)
  have hz₀₂ := D.hp (67 / 220) (67 / 220 - 2 * a) (by norm_num) (by linarith) (by linarith)
  have hXY := D.hp (67 / 220 - a) (2 * q) (by linarith) (by linarith) hq2
  have hX : windowMass P a (67 / 220 - a) ≤ a / 4 := by linarith only [hz₁]
  have htotal : 3 / 55 ≤ a / 2 + windowMass P a (67 / 220 - a) + P q + δ := by
    have ht : P (67 / 220) = windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) +
        windowMass P a (67 / 220 - 2 * a) + P (67 / 220 - 3 * a) := by
      simp only [windowMass]
      rw [show (67 : ℝ) / 220 - a - a = 67 / 220 - 2 * a by ring,
        show (67 : ℝ) / 220 - 2 * a - a = 67 / 220 - 3 * a by ring]
      ring
    linarith only [D.hm, ht, htrim, hz₀₂, Shared.profile_sub_le D.hP.toIsProfile hqt]
  have hD := D.hS.mono fun _ hn => hn.1
  rcases Row3.doubled_dichotomy (q := q) D.hP ha₀ hD (by linarith) (by linarith) with hg |
    ⟨e, B, he, heD, hB₀, hY, hprefix, -, htail, hlab, hrep⟩
  · have hu := Shared.profile_monotone D.hP.toIsProfile
      (show q - a ≤ 67 / 220 - 4 * a by linarith)
    have hqmass : P q = windowMass P a q + P (q - a) := by simp [windowMass]
    have hp : 3 / 55 - 7 * a / 8 - δ ≤ P (67 / 220 - 4 * a) := by
      linarith only [htotal, hqmass, hX, hXY, hg, hu]
    refine ⟨?_, hp⟩
    by_contra! h
    have hz := Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
      (67 / 220 - 4 * a) (by linarith)
    have hδ₀ : δ = 0 := max_eq_left (by linarith)
    linarith only [hp, hz, hb, hδ₀]
  exfalso
  have : NeZero e := ⟨he.ne'⟩
  have hp := hprefix q hqa le_rfl
  by_cases h89 : (e = 8 ∨ e = 9) ∧ B.card = 2
  · have h4620 := hD.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn
    exact Row26.growth_pair_small_false (s := 67 / 220 - δ) D.hP h4620 h89.1 hB₀ h89.2
      ha₀.le hqa (show 7 * q < 1 by linarith) htail hrep
  by_cases h19 : e = 19 ∧ B.card = 3
  · obtain ⟨rfl, hB⟩ := h19
    rw [hB] at hp hY
    norm_num at hp hY
    rcases le_total a (67 / 1100) with h | h
    · unfold δ at htrim htotal
      rcases max_choice 0 ((6 * (67 / 220) - 1 - 15 * a) / 4) with hd | hd <;>
        rw [hd] at htrim htotal <;> linarith only [ha, h, hp, hY, hXY, htrim, htotal]
    · have hδ₀ : δ = 0 := max_eq_left (by linarith)
      have hcut := ten_side_double_nineteen D hqa (by linarith) hB hB₀ htail hlab hrep
      linarith only [hδ₀, htrim, htotal, hXY, hY, hcut, hb]
  have hex : ¬((e = 8 ∨ e = 9 ∨ e = 19) ∧ B.card = (e + 4) / 8 + 1) := by
    rintro ⟨h | h | h, hc⟩
    · exact h89 ⟨Or.inl h, by rw [hc, h]⟩
    · exact h89 ⟨Or.inr h, by rw [hc, h]⟩
    · exact h19 ⟨h, by rw [hc, h]⟩
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, hB₀⟩
  have htab := ten_side_double_table ha hb hqa (by linarith) htrim he heD hj hex hX hXY hY hp
  linarith only [htab, htotal, htrim]

end Erdos361.Reciprocal
