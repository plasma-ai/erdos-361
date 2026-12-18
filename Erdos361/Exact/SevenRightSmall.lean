module

public import Erdos361.Exact.SevenRightSmallZero
import Erdos361.Exact.SevenRightRank
import Erdos361.Exact.SevenRightReverse
import Erdos361.Exact.SevenRightSat
import Erdos361.UpperBound.Rows.Row17.RankProfile
import all Erdos361.UpperBound.Rows.Row17.Saturated
import Mathlib.Tactic.Linarith

/-! # Sparse prefixes at small minimum scales below two fifths -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row17

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Normalize the target to six at order seven or three at order
nine. The normalized mass constraints rule out nine and force the
zero class to be full at seven. -/
private theorem seven_right_saturated (D : SevenRightData U S P a s)
    {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)} (he : e = 7 ∨ e = 9)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (h₀ : 0 ∈ C) (hc : 2 * C.card + 1 = e)
    (hmiss : b ∉ C + C) (htail : ∀ c ∈ C, LabelTail U S e c (11 / 24)) :
    SevenRightShape U S P s := by
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hmiss (by simpa using Finset.add_mem_add h₀ h₀)
  let _ : NeZero e := ⟨by omega⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (show 0 ≤ s by linarith only [D.hl]) e
  rcases he with rfl | rfl
  · obtain ⟨u, hu⟩ := units_seven b hb₀
    let f := mulLabels u
    have hj : f 6 = b := hu
    have hbn : ∀ᶠ n : ℕ in U, (n : ZMod 7) = f 6 := by simpa only [hj] using hb
    obtain ⟨B, hB, hB₀, hcard, hBmiss⟩ := normalize_support C f hj h₀ hmiss
    have hrows := seven_right_sat_rows D hL f hbn hB₀ (fun c h => htail _ ((hB c).mp h))
    refine Or.inr ⟨μ, lam, hL, ?_⟩
    simpa using seven_right_sat_seven hB₀ (by omega) hBmiss hrows
  · obtain ⟨n, hbn, hn, _⟩ := (hb.and D.hS).exists
    have hb' : b = 3 ∨ b = 6 := by
      rw [← hbn]
      exact target_nine ((by decide : 3 ∣ 60).trans hn) (by rwa [hbn])
    obtain ⟨u, hu⟩ := units_nine b hb'
    let f := mulLabels u
    have hj : f 3 = b := hu
    have hbn : ∀ᶠ n : ℕ in U, (n : ZMod 9) = f 3 := by simpa only [hj] using hb
    obtain ⟨B, hB, hB₀, hcard, hBmiss⟩ := normalize_support C f hj h₀ hmiss
    have hrows := seven_right_sat_rows D hL f hbn hB₀ (fun c h => htail _ ((hB c).mp h))
    exact (seven_right_sat_nine hB₀ (by omega) hBmiss hrows).elim

/-- The rank bound leaves only orders seven and nine. At zero
minimum scale we keep the strict margin in the tail height until
after the rank comparison. -/
private theorem seven_right_small_tail (D : SevenRightData U S P a s)
    {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)} {t : ℝ}
    (he : 7 ≤ e) (ho : Odd e) (hno : ¬ e ∣ 60)
    (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (ht : t ≤ 11 / 24)
    (ht0 : a = 0 → t < 11 / 24) (htail : ∀ c ∈ C, LabelTail U S e c t) :
    SevenRightShape U S P s := by
  by_cases hlarge : 11 ≤ e
  · exact (seven_right_ranks D hlarge ho hno hC₀ hcard hmiss hb ht ht0 htail).elim
  have hsmall : e = 7 ∨ e = 9 := by obtain ⟨k, hk⟩ := ho; omega
  apply seven_right_saturated D hsmall hb hC₀ hcard hmiss
  intro c hc ε hε
  filter_upwards [htail c hc ε hε] with n hn z hz hcut
  exact hn z hz ((mul_le_mul_of_nonneg_right (add_le_add_left ht ε) (Nat.cast_nonneg n)).trans hcut)

/-- Sparse prefixes with least scale through one tenth force the
order-seven alternative, including at the join. -/
theorem seven_right_small (D : SevenRightData U S P a s) (hs : Row17.SparsePrefix P s)
    (hu : a ≤ 1 / 10) : SevenRightShape U S P s := by
  rcases eq_or_lt_of_le D.ha with h | ha
  · subst a
    obtain ⟨e, b, C, he, ho, hno, hC₀, hcard, hmiss, hb, htail⟩ := seven_right_zero_tail D hs
    have ht : s + 1 / 20 < 11 / 24 := by linarith only [D.hu]
    exact seven_right_small_tail D he ho hno hC₀ hcard hmiss hb ht.le (fun _ => ht) htail
  · have hpair := seven_right_reverse D hs ha hu
    obtain ⟨e, b, C, he, ho, hno, _, hC₀, hcard, hmiss, hb, htail⟩ :=
      Row17.shortReversePair_tail D.hP (D.hS.mono fun _ hn => hn.1) ha hpair
    exact seven_right_small_tail D he ho hno hC₀ hcard hmiss hb le_rfl
      (fun h => (ha.ne' h).elim) htail

end Erdos361.Reciprocal
