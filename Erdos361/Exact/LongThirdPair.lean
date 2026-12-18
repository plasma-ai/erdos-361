module

public import Erdos361.Exact.LongThirdData
import Erdos361.Exact.LongThirdGap
import Erdos361.Exact.LongThirdKneser
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.SaturatedPair
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Pairs of windows on the extended one-third plateau -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Pad the support with zero masses to two thirds of the group, rounded
down. For opposite ranks the initial segments have combined size above
two thirds, so Kneser's bound forces a pair of total mass below a quarter. -/
private theorem long_third_pair_sum {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)}
    (he : 9 ≤ e) (hc : 2 * C.card + 1 = e) (μ : ZMod e → ℝ)
    (hz : ∀ c ∈ C, μ (b - c) = 0)
    (hp : ∀ i j : ZMod e, ∀ c ∈ C, c + (i + j) = b → μ i + μ j < 1 / 4) :
    ∑ r, μ r < (e : ℝ) / 12 := by
  classical
  let F := C.image fun c => b - c
  have hF : Fᶜ.card ≤ 2 * e / 3 := by
    rw [Finset.card_compl, ZMod.card, Finset.card_image_of_injective C sub_right_injective]
    omega
  obtain ⟨Q, hsub, hQ⟩ := Finset.exists_superset_card_eq hF (by rw [ZMod.card]; omega)
  let E := (Q.equivFinOfCardEq rfl).symm
  let raw (i : Fin Q.card) := -μ (E i).1
  let σ := Tuple.sort raw
  let r (i : Fin Q.card) := (E (σ i)).1
  let v (i : Fin Q.card) := μ (r i)
  have hinj : Function.Injective r := Subtype.val_injective.comp (E.injective.comp σ.injective)
  have hmono : Antitone v := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort raw hij)
  have hsum : ∑ q, μ q = ∑ i, v i := by
    have h : ∑ q ∈ Q, μ q = ∑ q, μ q := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq
      have hmem : q ∈ F := by
        by_contra hn
        exact hq (hsub (Finset.mem_compl.mpr hn))
      obtain ⟨c, hC, rfl⟩ := Finset.mem_image.mp hmem
      exact hz c hC
    rw [← h, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp (σ.trans E) (fun q : Q => μ q.1)).symm
  let I (i : Fin Q.card) := (Finset.Iic i).image r
  have hsize (i : Fin Q.card) : (I i).card = i.val + 1 := by
    unfold I
    rw [Finset.card_image_of_injective _ hinj, Fin.card_Iic]
  have hne (i : Fin Q.card) : (I i).Nonempty :=
    ⟨r i, Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr le_rfl)⟩
  have hslot (i : Fin Q.card) (x : ZMod e) (hx : x ∈ I i) : v i ≤ μ x := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact hmono (Finset.mem_Iic.mp hj)
  have hpair (i : Fin Q.card) : v i + v i.rev < 1 / 4 := by
    by_contra! h
    have hmiss (x : ZMod e) (hx : x ∈ I i) (y : ZMod e) (hy : y ∈ I i.rev)
        (c : ZMod e) (hC : c ∈ C) : c + (x + y) ≠ b := fun heq =>
      (hp x y c hC heq).not_ge (h.trans (add_le_add (hslot i x hx) (hslot i.rev y hy)))
    have hbound := long_third_kneser he hc (hne i) (hne i.rev) hmiss
    rw [hsize, hsize, Fin.val_rev] at hbound
    have := i.isLt
    omega
  have hnon : (Finset.univ : Finset (Fin Q.card)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have htotal := Finset.sum_lt_sum_of_nonempty hnon (fun i _ => hpair i)
  have hrev : (∑ i : Fin Q.card, v i.rev) = ∑ i, v i := Equiv.sum_comp Fin.revPerm v
  rw [Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at htotal
  have hsize' : 3 * (Q.card : ℝ) ≤ 2 * e := by exact_mod_cast (show 3 * Q.card ≤ 2 * e by omega)
  linarith only [hsum, htotal, hsize']

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Remove at most `3/40` from each supported label and double the
remaining masses. The gap bounds a single doubled mass by `7/30`.
Two labels hitting a reflected class satisfy the same bound together.
Thus the rank estimate applies, while the removed mass costs at most
`(3/40)(5e/9) = e/24`. -/
private theorem long_third_pair_tail (hP : StandingProfile U S P a)
    (hl : 1 / 3 ≤ s) (hu : s < 23 / 60) (hm : P s = 1 / 12)
    (hgap : ∃ B : ℝ, s < B ∧ P B = 1 / 12)
    {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (he : 9 ≤ e) (hc : 2 * C.card + 1 = e) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 / 2)) : False := by
  have he₀ : 0 < e := by omega
  let _ : NeZero e := ⟨he₀.ne'⟩
  have hs : 0 ≤ s := by linarith [hl]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  obtain ⟨B, hB, hPB⟩ := hgap
  have hclass := long_third_gap_of_eq hP hs hB (hPB.trans hm.symm) hL
  have hz (c : ZMod e) (hC : c ∈ C) : μ (b - c) = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (labelMass_nonneg hL _)
    have ht := labelTail_add_labelCost (by norm_num : (0 : ℝ) ≤ 1 / 2) (htail c hC)
      (labelCost_of_leastScale hP.le_atTop hL h)
    rw [add_sub_cancel] at ht
    linarith only [one_le_of_labelTail_target hP hb ht, (labelPacking he₀ hP hs hL h).1, h, hu]
  let v (i : ZMod e) := 2 * max 0 (μ i - 3 / 40)
  have hv (c : ZMod e) (hC : c ∈ C) : v (b - c) = 0 := by
    unfold v
    rw [hz c hC]
    norm_num
  have hp (i j : ZMod e) (c : ZMod e) (hC : c ∈ C) (heq : c + (i + j) = b) :
      v i + v j < 1 / 4 := by
    have hμ : μ i + μ j ≤ 2 * s - 1 / 2 := by
      by_cases hi : 0 < μ i
      · by_cases hj : 0 < μ j
        · have ht := labelTailRow hP hL hs he₀ hb ![i, j]
            (by intro k; fin_cases k <;> assumption) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by simpa [Fin.sum_univ_two, ← heq] using htail c hC)
          norm_num [Fin.sum_univ_two] at ht
          linarith only [ht]
        · linarith only [hclass i, le_of_not_gt hj, hl]
      · linarith only [hclass j, le_of_not_gt hi, hl]
    unfold v
    rw [max_def, max_def]
    split <;> split <;>
      linarith only [hclass i, hclass j, hμ, hu]
  have hsum := long_third_pair_sum he hc v hv hp
  let F := C.image fun c => b - c
  have hcard : 9 * (Fᶜ.card : ℝ) ≤ 5 * e := by
    have h : 9 * Fᶜ.card ≤ 5 * e := by
      unfold F
      rw [Finset.card_compl, ZMod.card, Finset.card_image_of_injective C sub_right_injective]
      omega
    exact_mod_cast h
  have hsupport (f : ZMod e → ℝ) (hf : ∀ c ∈ C, f (b - c) = 0) :
      ∑ r ∈ Fᶜ, f r = ∑ r, f r := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    simp only [Finset.mem_compl, not_not] at hr
    obtain ⟨c, hC, rfl⟩ := Finset.mem_image.mp hr
    exact hf c hC
  have hbound : ∑ r ∈ Fᶜ, 2 * μ r ≤ ∑ r ∈ Fᶜ, (v r + 3 / 20) := by
    apply Finset.sum_le_sum
    intro r _
    unfold v
    linarith only [le_max_right (0 : ℝ) (μ r - 3 / 40)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    hsupport μ hz, hsupport v hv, sum_labelMass hP.toIsProfile hL, hm] at hbound
  linarith only [hbound, hcard, hsum]

/-- A strict excess at any actual period would fill a saturated
odd quotient above one half. -/
theorem long_third_pair_of_gap (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 1 / 3 ≤ s) (hu : s < 23 / 60) (hm : P s = 1 / 12)
    (hgap : ∃ B : ℝ, s < B ∧ P B = 1 / 12) : LongThirdCap U S P := by
  intro y Y hy u v hu₀ hv₀ hbudget
  have heven : ∀ᶠ n : ℕ in U, Even n := hS.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn.1)
  have hpair {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) (hbudget : 2 * (x + z) ≤ 1 + Y) :
      windowMass P Y x + windowMass P Y z ≤ Y / 2 := by
    refine le_of_not_gt fun hexcess => ?_
    obtain ⟨e, b, A, B, _, _, θ, _, he, ho, _, _, _, _, _, _, hcard, _, _, hθ, htail⟩ :=
      saturatedWindowPair_profile hP heven hy hx hxz hbudget
        (add_sub_cancel _ _).symm (sub_pos.mpr hexcess)
    have hno : ¬ e ∣ 420 := by
      intro hd
      obtain ⟨n, hn, _, hs, _⟩ := (hS.and htail).exists
      exact hs.targetNotDvd (hd.trans hn.1)
    have he' : 9 ≤ e := by
      obtain ⟨k, hk⟩ := ho
      by_contra! h
      rcases show e = 1 ∨ e = 3 ∨ e = 5 ∨ e = 7 by omega with rfl | rfl | rfl | rfl <;>
        exact hno (by decide)
    refine long_third_pair_tail hP hl hu hm hgap he' hcard (htail.mono fun _ hn => hn.1) ?_
    have hcut : x + z - 3 * Y / 2 ≤ 1 / 2 := by linarith [hy.pos]
    intro c hc
    apply labelTail_of_error hP.le_atTop hθ
    filter_upwards [htail] with n hn
    intro w hw hbound
    exact hn.2.2 w (hw.symm ▸ hc)
      ((add_le_add_left (mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg n)) _).trans hbound.le)
  rcases le_total u v with h | h
  · exact hpair hu₀ h hbudget
  · rw [add_comm u v] at hbudget
    rw [add_comm]
    exact hpair hv₀ h hbudget

/-- The plateau below three eighths supplies a gap up to that cutoff. -/
theorem long_third_pair (D : LongThirdData U S P a s) : LongThirdCap U S P :=
  long_third_pair_of_gap D.hP D.hS D.hl.le (by linarith [D.hu]) D.hm ⟨_, D.hu, D.hb⟩

end Erdos361.Reciprocal
