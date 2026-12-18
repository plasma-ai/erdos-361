module

public import Erdos361.UpperBound.Rows.Row21.Basic
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import all Erdos361.UpperBound.Rows.Row21.DoubledSmall
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A15.DoubledEleven
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict order-eleven bounds for doubled windows above three tenths -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared A15 Row21 T6 Certificates.Row21SmallDoubled

/-- Choose the fixed census whose cap is strictly below the moving benchmark.
At the join use the census on the left. -/
private theorem eleven_side_census_choice {a s : ℝ}
    (hs₀ : 1863 / 6160 ≤ s) (hs₁ : s ≤ 43 / 140) (ha : s / 11 ≤ a) :
    ∃ G : Census, elevenCheck G = true ∧ s ≤ (G.cutoffUnits : ℝ) / unitScale ∧
      (G.minimumUnits : ℝ) / unitScale ≤ a ∧
      (∀ h : ℕ, 0 < h → h ≤ 11 → h ∣ G.budgetUnits) ∧
      G.minimumUnits ≤ G.cutoffUnits ∧ G.budgetUnits ≤ 2 * G.cutoffUnits ∧
      (G.cutoffUnits : ℝ) / unitScale < (G.budgetUnits : ℝ) / unitScale ∧
      (G.budgetUnits : ℝ) / unitScale ≤ 1 - (1 / 2 - a) ∧
      (G.capUnits : ℝ) / unitScale < Row21.bound s := by
  rcases le_or_gt s (7 / 23) with h | h
  · refine ⟨eleven, eleven_checked, ?_, ?_, fun k hk hk' => by interval_cases k <;> decide +kernel,
      by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [eleven, unitScale, Row21.bound] <;> linarith
  · refine ⟨elevenRight, elevenRight_checked, ?_, ?_,
      fun k hk hk' => by interval_cases k <;> decide +kernel,
      by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [elevenRight, unitScale, Row21.bound] <;> linarith

/-- The small supports have at most four labels, so the strict loss at three
tenths persists up to the cutoff. Larger supports obey the census cap. -/
theorem eleven_side_census {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hs₀ : 3 / 10 < s) (hs₁ : s ≤ 43 / 140)
    (ha : s / 11 ≤ a) (ha₁ : a ≤ 327 / 5000) (hlow : P (3 / 10) < 3 / 55)
    (T : Finset (ZMod 11)) (b : ZMod 11) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = 11)
    (hmiss : b ∉ T + T) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod 11) r (1 / 2 - a)) :
    P s < Row21.bound s := by
  classical
  rcases lt_or_ge s (1863 / 6160) with hleft | hright
  · have hanchor := profile_le_of_eleven_doubled_tail hP (by linarith) T b hT₀ hT hmiss hb htail
    have htail' : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 11) ∈ T → (1 - s) * n ≤ z → z ∈ S n := by
      have h := T.eventually_all.mpr fun r hr => htail r hr (1 / 10) (by norm_num)
      filter_upwards [h] with n hn z hz hzH
      exact hn _ hz z (one_mul _)
        ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hzH)
    have h := A1.layer_le_card hP hb htail' (by norm_num : (0 : ℝ) ≤ 921 / 3080)
      (by linarith) (by linarith) le_rfl
    have hcard : 11 - T.card = 6 := by omega
    rw [A1.card_filter_sub_notMem, hcard] at h
    unfold Row21.bound
    push_cast at h
    linarith only [hanchor, h, hleft]
  obtain ⟨G, hcheck, hcut, hmin, hdiv, hmC, hpair, hword, hbudget, hv⟩ :=
    eleven_side_census_choice hright hs₁ ha
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
  have hbu : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
  let u := (b⁻¹).val
  have huval : (u : ZMod 11) = b⁻¹ := ZMod.natCast_zmod_val _
  have hu : IsUnit (u : ZMod 11) := by rw [huval]; exact hbu.inv
  have hub : (u : ZMod 11) * b = 1 := by rw [huval, ZMod.inv_mul_of_unit _ hbu]
  let T' := T.image (fun r => (u : ZMod 11) * r)
  have hT'₀ : 0 ∈ T' := Finset.mem_image.mpr ⟨0, hT₀, mul_zero _⟩
  have hT' : 2 * T'.card + 1 = 11 := by
    rw [show T'.card = T.card from Finset.card_image_of_injective _ (fun _ _ h => hu.mul_left_cancel h), hT]
  have hmiss' : ((1 : ℕ) : ZMod 11) ∉ T' + T' := by
    intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hy
    exact hmiss (Finset.mem_add.mpr ⟨r, hr, r', hr', hu.mul_left_cancel (by rw [mul_add, hxy, hub, Nat.cast_one])⟩)
  have htail' (r : ZMod 11) (hr : r ∈ T') : ProfileTail U S (u : ZMod 11) r (1 / 2 - a) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    intro ε hε
    filter_upwards [htail t ht ε hε] with n hn y hy hyH
    exact hn y (by simpa only [one_mul] using hu.mul_left_cancel hy) hyH
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = ((1 : ℕ) : ZMod 11) :=
    hb.mono fun _ hn => by rw [hn, hub, Nat.cast_one]
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U (fun n => denseLabels (S n) ⌊s * n⌋₊ 11 u)
  have hQ₀ : (0 : ZMod 11) ∈ Q := by
    obtain ⟨n, hn⟩ := hQ.exists
    rw [← hn, denseLabels]
    exact Finset.mem_image.mpr ⟨0, by simp, by simp⟩
  let E := (Q.image ZMod.val).erase 0
  have hE : E ⊆ Finset.Ioo 0 11 := by
    intro r hr
    obtain ⟨hr₀, hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hr₀, v.val_lt⟩
  have heq : insert 0 E = Q.image ZMod.val :=
    Finset.insert_erase (Finset.mem_image.mpr ⟨0, hQ₀, ZMod.val_zero⟩)
  have hrealize : ∀ᶠ n : ℕ in U, denseLabels (S n) ⌊s * n⌋₊ 11 u =
      (insert 0 E).image (Nat.cast : ℕ → ZMod 11) := by
    rw [heq, Finset.image_image]
    filter_upwards [hQ] with n hn
    rw [hn]
    simp only [Function.comp_def, ZMod.natCast_zmod_val, Finset.image_id']
  obtain ⟨D⟩ := denseMassData_of_labels hP (by linarith) (by decide) hu hE hrealize
  -- The census leaves only the supports of at most four occupied labels.
  by_contra! hex
  apply hex.not_gt
  refine lt_of_le_of_lt ?_ hv
  refine profile_le_of_special_cases (G := G) (H := 1 / 2 - a) D hP hu (by decide)
    (by decide) hE (by linarith) hmin (by linarith) hcut hdiv hmC hpair hword hbudget le_rfl
    T' hT'₀ hT' hmiss' htail' hb' ?_
  intro L A hL hvalid hA hLT hAE
  rcases eleven_cases hcheck hL hvalid hA with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ?_)
  have hcard : Q.card ≤ 4 := by
    have hcardE : E.card ≤ 3 := by
      rw [← hAE]
      exact (List.toFinset_card_le A).trans h
    have hzero : 0 ∉ E := Finset.notMem_erase _ _
    have h := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hzero, Finset.card_image_of_injective _ (ZMod.val_injective 11)] at h
    omega
  have hl := layer_le_support hP hu (by norm_num : (0 : ℝ) ≤ 3 / 10) hs₀.le hQ
  have hQcard : (Q.card : ℝ) ≤ 4 := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hQcard (sub_nonneg.mpr hs₀.le)
  unfold Row21.bound at hex
  norm_num at hl
  exfalso
  linarith only [hlow, hl, hmul, hex]

end Erdos361.Reciprocal
