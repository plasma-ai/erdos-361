module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.Exact.FinalSideDonor
import Erdos361.UpperBound.General.DefectivePureTriple
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.Rows.Row6.FixedEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding minima from 16/147 to one eighth at the second switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Replace the order of a saturated triple by a lower bound on that order. -/
private theorem final_packing {e k E p W χ δ : ℝ}
    (hE : 2 ≤ E) (he : E ≤ e) (hk : 3 * k ≤ e + 1) (hW : 2 * χ ≤ 3 * W)
    (hW0 : 0 ≤ W)
    (hδ : 0 < δ) (hd : e * δ ≤ a)
    (hp : e * p ≤ W + (k - 1) * max 0 (χ - e * δ)) :
    E * δ ≤ a ∧ (E * p ≤ W ∨ 3 * E * p ≤ 3 * W + (E - 2) * (χ - E * δ)) := by
  have hle := mul_le_mul_of_nonneg_right he hδ.le
  refine ⟨hle.trans hd, ?_⟩
  rcases le_total (χ - e * δ) 0 with h | h
  · rw [max_eq_left h, mul_zero, add_zero] at hp
    by_cases hp0 : 0 ≤ p
    · exact Or.inl ((mul_le_mul_of_nonneg_right he hp0).trans hp)
    · left
      exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge hp0)).trans hW0
  · rw [max_eq_right h] at hp
    right
    have h₁ := mul_le_mul_of_nonneg_right (by linarith : k - 1 ≤ (e - 2) / 3) h
    have h₂ := mul_le_mul_of_nonneg_left (show χ - e * δ ≤ χ - E * δ by linarith)
      (show 0 ≤ e - 2 by linarith)
    have h₃ : 3 * e * p ≤ 3 * W + (e - 2) * (χ - E * δ) := by linarith
    have h₄ := mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 3 * W - 2 * (χ - E * δ) by
        linarith [mul_nonneg (by linarith : 0 ≤ E) hδ.le])
    apply le_of_mul_le_mul_left _ (show 0 < e by linarith)
    linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ E by linarith)]

private theorem final_inner {z y p : ℝ} (ha : 37 / 336 ≤ a) (ha' : a < 1 / 8)
    (hm : z + y + p = 3 / 28) (hQ : y + p ≤ a / 2)
    (hV : 2 * z + p ≤ threeWindowCap (37 / 84) a)
    (hsat : a < z + 2 * y) {e k l : ℕ}
    (he : 8 ≤ e) (he' : e = 8 ∨ e = 9 ∧ k ≠ 3 ∨ 13 ≤ e)
    (hrank : l + 2 * k = e + 1) (hsub : k ≤ l)
    (hz : z ≤ l * a / e) (hy : y ≤ k * a / e) (hd : e * (z + 2 * y - a) ≤ a)
    (hp : e * p ≤ 37 / 84 - 3 * a + ((k : ℝ) - 1) *
      max 0 (4 * (37 / 84) - 1 - 6 * a - e * (z + 2 * y - a))) : False := by
  rw [threeWindowCap] at hV
  have hV' : 2 * z + p ≤ a ∨ 2 * z + p ≤ a + (5 * (37 / 84) - 1 - 10 * a) / 16 := by
    rcases max_choice 0 (5 * (37 / 84) - 1 - 10 * a) with h | h <;>
      rw [h] at hV <;> first | left; linarith | right; linarith
  have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hk : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
    have he8 : (8 : ℝ) ≤ e := by exact_mod_cast he
    have hy' : a / 8 < y := by rcases hV' with h | h <;> linarith
    have h₁ := mul_le_mul_of_nonneg_right hk (show 0 ≤ a by linarith)
    have h₂ := mul_le_mul_of_nonneg_right he8 (show 0 ≤ y by linarith)
    linarith [(le_div_iff₀ he0).mp hy]
  rcases he' with rfl | ⟨rfl, hk⟩ | he13
  · obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
    · push_cast at hy hd hp
      rcases max_choice 0 (4 * (37 / 84) - 1 - 6 * a - 8 * (z + 2 * y - a)) with h | h <;>
        rw [h] at hp <;> rcases hV' with hv | hv <;> linarith
    · obtain rfl : l = 3 := by omega
      push_cast at hz hy hd hp
      rcases max_choice 0 (4 * (37 / 84) - 1 - 6 * a - 8 * (z + 2 * y - a)) with h | h <;>
        rw [h] at hp <;> rcases hV' with hv | hv <;> linarith
  · obtain rfl : k = 2 := by omega
    push_cast at hy hd hp
    rcases max_choice 0 (4 * (37 / 84) - 1 - 6 * a - 9 * (z + 2 * y - a)) with h | h <;>
      rw [h] at hp <;> rcases hV' with hv | hv <;> linarith
  · obtain ⟨h₁, h₂⟩ := final_packing (E := 13) (by norm_num) (by exact_mod_cast he13)
      (by exact_mod_cast (by omega : 3 * k ≤ e + 1)) (by linarith) (by linarith)
      (by linarith) hd hp
    rcases h₂ with h | h <;> rcases hV' with hv | hv <;> linarith

/-- With the least-member pair bound, the second switch cannot be sharp on this range. -/
theorem final_side (hP : StandingProfile U S P a) (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hcap : WindowPairCap P a) (ha : 16 / 147 ≤ a) (ha' : a < 1 / 8)
    (hm : P (37 / 84) = 3 / 28) : False := by
  have h420 : ∀ᶠ n in U, 420 ∣ n := hd.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have ha0 : 0 < a := by linarith
  rcases lt_or_ge a (37 / 336) with hlo | hlo
  · -- The two estimates of the quarter bridge have a common positive margin.
    have hz := leastWindow_one_le_of_defectivePureTriple (s := 37 / 84) hP h420 ha0
      (by linarith) (by linarith)
    have hD : 0 ≤ a - 6 * (1 - 4 * (37 / 84) + 7 * a) := by linarith
    have hW : 0 ≤ 4 * (37 / 84) - 1 - 6 * a := by linarith
    have h := profile_le_of_quarterBridge (s := 37 / 84) (B := 3 / 28 - 2 / 1029)
      hP h420 hcap ha0 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) hz (by rw [max_eq_right hD, max_eq_right hW]; linarith)
      (Or.inl (by rw [max_eq_right hD]; linarith))
    linarith
  have hs : 37 / 84 ≤ 4 * a := by linarith
  have ht : 3 * a ≤ 37 / 84 := by linarith
  have hb : 3 * (37 / 84) - 2 * a ≤ 1 + a := by linarith
  obtain ⟨hsum, hp, hQ, hV⟩ := threeWindows hP h420 hcap ha0 hs ht (by linarith) hb
  have hinner : leastWindow P (37 / 84) a 0 + 2 * leastWindow P (37 / 84) a 1 ≤ a := by
    by_contra! hsat
    obtain ⟨e, b, Γ₀, Γ₁, he, heD, hb0, hbn, h0, hsub, hmiss, hrank, hz, hy, hd', hp'⟩ :=
      threeWindows_saturated hP h420 hd ha0 hs ht hb hsat
    refine final_inner hlo ha' (hsum.symm.trans hm) hQ hV hsat he ?_ hrank
      (Finset.card_le_card hsub) hz hy hd' hp'
    rcases lt_or_ge e 13 with he' | he'
    · rcases small_orders he (by omega) (not_dvd_of_label hb0 hbn h420) with
        rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, threeWindows_not_orderNine h420 hb0 hbn h0 hsub hmiss⟩)
      · exact absurd (by norm_num) heD
      · omega
    · exact Or.inr (Or.inr he')
  have houter : 2 * leastWindow P (37 / 84) a 0 + leastWindow P (37 / 84) a 2 ≤ a := by
    by_contra! hsat
    obtain ⟨e, k, he, hk, hd', hp'⟩ := Row6.outerTriple_saturated hP h420 ha0 hs ht hb hsat
    obtain ⟨h₁, h₂⟩ := final_packing (E := 8) (by norm_num) (by exact_mod_cast he)
      (by exact_mod_cast hk) (by linarith) (by linarith) (by linarith) hd' hp'
    rcases h₂ with h | h <;> linarith
  exact (final_side_donor hP hd hcap (by linarith) ha' (by linarith)).ne hm


end Erdos361.Reciprocal
