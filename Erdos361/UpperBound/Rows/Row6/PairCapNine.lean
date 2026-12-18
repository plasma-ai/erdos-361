module

public import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Erdos361.Certificates.Row6PairCap.Cover
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 pair cap: order nine

A saturated pair of order nine on multiples of three has target label `3` or `6`, and its zero
label has a tail from `2u - Y ≤ 1/3` (`orderNine_saturatedPair_bounds`). After moving the
target to `3`, the label masses through `s = 37/84` satisfy the order-nine rows: tails of the
half support from `1/2`, the zero tail from `1/3`, and the deficit rows through label zero.
The certificate bounds them, so `P(s) ≤ 3/28`. -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.Row6

open Certificates.Row6PairCap (NineRows nineComplement nineSupports nineEligible nineCap)

/-- Negation carries the second nonzero multiple of three to the first one. -/
private theorem exists_nineRelabel {b : ZMod 9} (hb : b = 3 ∨ b = 6) :
    ∃ f : ZMod 9 ≃+ ZMod 9, f 3 = b := by
  rcases hb with rfl | rfl
  · exact ⟨AddEquiv.refl _, rfl⟩
  · let f : ZMod 9 ≃+ ZMod 9 :=
      { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg,
        right_inv := neg_neg, map_add' := neg_add }
    exact ⟨f, by decide +kernel⟩

/-- A label tail from a height persists from every larger height. -/
theorem labelTail_mono {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {c : ZMod e}
    {C C' : ℝ} (h : LabelTail l S e c C) (hC : C ≤ C') : LabelTail l S e c C' := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  intro z hz hzle
  exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith only [hC]) (Nat.cast_nonneg n)).trans
    hzle)

/-- The cast of the order-nine complement is the target `3` less the word sum. -/
private theorem cast_nineComplement (w : List ℕ) :
    ((nineComplement w : ℕ) : ZMod 9) = 3 - (w.sum : ZMod 9) := by
  have h := Nat.mod_lt w.sum (by norm_num : 0 < 9)
  rw [nineComplement, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
    ZMod.natCast_mod]
  change (3 : ZMod 9) + 9 - _ = _
  rw [show (9 : ZMod 9) = 0 from rfl, add_zero]

/-- **Row 6 pair cap, order nine.** A saturated pair of order nine within the budget, with
tails of its half support from `C ≤ 1/2`, gives `P(37/84) ≤ 3/28`. -/
theorem profile_le_of_nineSaturatedPair {l : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y u v C : ℝ} {y U V : ℕ → ℕ} {A B : Finset (ZMod 9)} {b : ZMod 9}
    (hP : StandingProfile l S P a) (hy : IsActualPeriod l S y Y)
    (hU : Tendsto (fun n => (U n : ℝ) / n) l (𝓝 u))
    (hV : Tendsto (fun n => (V n : ℝ) / n) l (𝓝 v)) (hv : v < 1)
    (h₃ : ∀ᶠ n in l, 3 ∣ n) (hb : ∀ᶠ n : ℕ in l, (n : ZMod 9) = b)
    (hb₀ : b ≠ 0) (hA : 0 ∈ A) (hAB : A ⊆ B)
    (hcard : 2 * (A + B).card + 1 = 9) (hmiss : b ∉ (A + B) + (A + B))
    (hsat : ∀ᶠ n in l, SaturatedWindowPair (S n) n (y n) (U n) (V n) 9 A B)
    (hbudget : 2 * (u + v) ≤ 1 + Y) (hC : C ≤ 1 / 2)
    (htail : ∀ c ∈ A + B, LabelTail l S 9 c C) :
    P (37 / 84) ≤ 3 / 28 := by
  classical
  -- The target label is `3` or `6`.
  have hbcast : (b.cast : ZMod 3) = 0 := by
    obtain ⟨n, hbn, hdn⟩ := (hb.and h₃).exists
    rw [← hbn, ZMod.cast_natCast (by decide : 3 ∣ 9)]
    exact (ZMod.natCast_eq_zero_iff n 3).mpr hdn
  have hcases : ∀ b : ZMod 9, b ≠ 0 → (b.cast : ZMod 3) = 0 → b = 3 ∨ b = 6 := by
    decide +kernel
  obtain ⟨f, hf⟩ := exists_nineRelabel (hcases b hb₀ hbcast)
  -- The zero label has a tail from `1/3`, and the half support from `1/2`.
  have hVn : ∀ᶠ n in l, V n ≤ n := by
    filter_upwards [hV.eventually (gt_mem_nhds hv), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hn₀
    have hn₀' : 0 < (n : ℝ) := by exact_mod_cast hn₀
    have hn' := (div_lt_iff₀ hn₀').mp hn
    exact_mod_cast (show (V n : ℝ) ≤ n by simpa using hn'.le)
  obtain ⟨_, _, hheight, htail₀⟩ :=
    orderNine_saturatedPair_bounds hP hy hU hV h₃ hVn hsat hbudget
  have hzero : LabelTail l S 9 0 (1 / 3) :=
    labelTail_mono htail₀ (by linarith only [hy.pos, hheight])
  have hhalf (c : ZMod 9) (hc : c ∈ A + B) : LabelTail l S 9 c (1 / 2) :=
    labelTail_mono (htail c hc) hC
  have hT₀ : 0 ∈ A + B := by simpa using Finset.add_mem_add hA (hAB hA)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) l (s := 37 / 84) (by norm_num) 9
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hμs (r : ZMod 9) : μ r ≤ 37 / 84 :=
    (labelMass_le_width (by decide) hP (by norm_num) hL r).trans
      (max_le (by norm_num) (by linarith only [ha]))
  have hμ₀ := labelTail_lowerWidth hP.le_atTop hL (by decide) (by norm_num) hzero
  have hTtail (c : ZMod 9) (hc : c ∈ A + B) : μ (b - c) = 0 :=
    labelMass_zero_of_complementTail hP (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1 - 37 / 84) hb hL (hhalf c hc)
  -- Relabel so that the target is `3`.
  let ν (r : ℕ) := μ (f (r : ZMod 9))
  let T := (Finset.range 9).filter fun r : ℕ => f (r : ZMod 9) ∈ A + B
  let Q := ((Finset.range 9).erase 0).filter fun r => 0 < ν r
  let m (r : ℕ) := if r = 0 then μ 0 - (37 / 84 - 1 / 3) else ν r
  have hf0 : f 0 = 0 := map_zero f
  have hQ₀ : 0 ∉ Q := by simp [Q]
  have hmν {r : ℕ} (hr : r ∈ Q) : m r = ν r :=
    ite_eq_right_iff.mpr fun h : r = 0 => absurd (h ▸ hr) hQ₀
  have hm₀ : m 0 = μ 0 - (37 / 84 - 1 / 3) := ite_eq_left rfl
  have hQν {r : ℕ} (hr : r ∈ Q) : 0 < ν r := (Finset.mem_filter.mp hr).2
  have hQlt {r : ℕ} (hr : r ∈ Q) : r < 9 :=
    Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
  have hmemT {r : ℕ} : r ∈ T ↔ r < 9 ∧ f (r : ZMod 9) ∈ A + B := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
  -- The relabeled complement of a word is the complement of its relabeled sum.
  have hfcomp (w : List ℕ) :
      f ((nineComplement w : ℕ) : ZMod 9) = b - ∑ i : Fin w.length, f (w.get i : ZMod 9) := by
    rw [cast_nineComplement, map_sub, hf, ← map_sum]
    congr 2
    rw [← Nat.cast_sum, ← List.sum_ofFn, List.ofFn_get]
  have hT : T ∈ nineSupports := by
    rw [nineSupports, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, hmemT.mpr ⟨by norm_num, by simpa [hf0] using hT₀⟩, ?_, ?_⟩
    · have hinj : Set.InjOn (fun r : ℕ => f (r : ZMod 9)) T := by
        intro r hr r' hr' h
        have h' := ZMod.val_cast_of_lt (hmemT.mp hr).1
        have h'' := ZMod.val_cast_of_lt (hmemT.mp hr').1
        rw [← h', ← h'', f.injective h]
      have himage : T.image (fun r : ℕ => f (r : ZMod 9)) = A + B := by
        ext c
        simp only [Finset.mem_image]
        refine ⟨fun ⟨r, hr, hrc⟩ => hrc ▸ (hmemT.mp hr).2, fun hc => ?_⟩
        refine ⟨(f.symm c).val, hmemT.mpr ⟨ZMod.val_lt _, ?_⟩, ?_⟩ <;>
          rw [ZMod.natCast_zmod_val, AddEquiv.apply_symm_apply]
        exact hc
      have := Finset.card_image_of_injOn hinj
      rw [himage] at this
      omega
    · intro r hr hr'
      have hc := (hmemT.mp hr').2
      have hsum : f ((nineComplement [r] : ℕ) : ZMod 9) = b - f (r : ZMod 9) := by
        simpa using hfcomp [r]
      have hcomp : nineComplement [r] = (3 + 9 - r) % 9 := by
        simp [nineComplement, Nat.mod_eq_of_lt (hmemT.mp hr).1]
      rw [← hcomp, hsum] at hc
      exact hmiss (by simpa using Finset.add_mem_add hc (hmemT.mp hr).2)
  have hQ : Q ⊆ nineEligible T := by
    intro r hr
    rw [nineEligible, Finset.mem_filter, Finset.mem_range]
    refine ⟨hQlt hr, fun h => hQ₀ (h ▸ hr), fun hcr => ?_⟩
    have hc := (hmemT.mp hcr).2
    have hcomp : nineComplement [r] = (3 + 9 - r) % 9 := by
      simp [nineComplement, Nat.mod_eq_of_lt (hQlt hr)]
    have hsum : f ((nineComplement [r] : ℕ) : ZMod 9) = b - f (r : ZMod 9) := by
      simpa using hfcomp [r]
    rw [← hcomp, hsum] at hc
    have h0 := hTtail _ hc
    rw [sub_sub_cancel] at h0
    exact (hQν hr).ne' h0
  -- The rows.
  have hposWord (w : List ℕ) (hw : ∀ r ∈ w, r ∈ Q.toList) :
      ∀ i : Fin w.length, 0 < μ (f (w.get i : ZMod 9)) :=
    fun i => hQν (Finset.mem_toList.mp (hw _ (List.get_mem w i)))
  have hsumMass (w : List ℕ) (hw : ∀ r ∈ w, r ∈ Q.toList) :
      ∑ i : Fin w.length, μ (f (w.get i : ZMod 9)) = (w.map m).sum := by
    rw [← List.sum_ofFn]
    have hfun : (fun i : Fin w.length => μ (f (w.get i : ZMod 9))) = m ∘ w.get :=
      funext fun i => (hmν (Finset.mem_toList.mp (hw _ (List.get_mem w i)))).symm
    rw [hfun, ← List.map_ofFn, List.ofFn_get]
  have hrows : NineRows T.toList Q.toList m := by
    constructor
    · intro r
      by_cases hr : r = 0
      · subst hr
        rw [hm₀]
        have := (le_max_right 0 (37 / 84 - 1 / 3)).trans hμ₀
        linarith
      · rw [show m r = ν r from ite_eq_right_iff.mpr fun h => absurd h hr]
        exact labelMass_nonneg hL _
    · rw [hm₀]
      linarith [hμs 0]
    · intro r hr
      rw [hmν (Finset.mem_toList.mp hr)]
      exact hμs _
    · intro w _ _ hw hwT
      have hc := (hmemT.mp (Finset.mem_toList.mp hwT)).2
      rw [hfcomp] at hc
      rw [← hsumMass w hw]
      by_cases h0 : nineComplement w = 0
      · have hcz : b - ∑ i : Fin w.length, f (w.get i : ZMod 9) = 0 := by
          rw [← hfcomp, h0, Nat.cast_zero, hf0]
        simp only [h0, ↓reduceIte]
        exact labelTailRow hP hL (by norm_num) (by decide) hb _ (hposWord w hw)
          (by norm_num) (by rw [hcz]; exact hzero)
      · simp only [h0, ↓reduceIte]
        exact labelTailRow hP hL (by norm_num) (by decide) hb _ (hposWord w hw)
          (by norm_num) (hhalf _ hc)
    · intro w hwlen _ hw h0
      have hcz : b - ∑ i : Fin w.length, f (w.get i : ZMod 9) = 0 := by
        rw [← hfcomp, h0, Nat.cast_zero, hf0]
      have hcost : LabelCost l S 9 (b - ∑ i : Fin w.length, f (w.get i : ZMod 9)) 0 := by
        rw [hcz]
        exact labelCost_zero (l := l) (S := S) 9
      have hdef := labelDeficitRow Shared.sumsetGrowth hP hL (by norm_num) (by decide) hb
        hwlen _ (hposWord w hw) (by norm_num) hcost hzero
      rw [hsumMass w hw, add_zero, max_eq_left (by norm_num : (1 / 3 : ℝ) - 37 / 84 ≤ 0),
        add_zero] at hdef
      rw [hm₀]
      linarith only [hdef]
  have hbound := nineCap hT hQ hrows
  -- The masses of the remaining labels vanish.
  have hsum₁ : (∑ r ∈ Finset.range 9, ν r) = μ 0 + ∑ r ∈ Q, m r := by
    have hsub : insert 0 Q ⊆ Finset.range 9 := by
      refine Finset.insert_subset_iff.mpr ⟨by decide, fun r hr => ?_⟩
      exact Finset.mem_range.mpr (hQlt hr)
    rw [← Finset.sum_subset hsub, Finset.sum_insert hQ₀]
    · rw [show ν 0 = μ 0 by simp [ν, hf0], Finset.sum_congr rfl (fun _ hr => (hmν hr).symm)]
    · intro r hr hnot
      refine le_antisymm (le_of_not_gt fun hp => hnot (Finset.mem_insert_of_mem ?_))
        (labelMass_nonneg hL _)
      have hr₀ : r ≠ 0 := fun heq => hnot (heq ▸ Finset.mem_insert_self _ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr₀, hr⟩, hp⟩
  have hsum₂ : (∑ r ∈ Finset.range 9, ν r) = ∑ r : ZMod 9, μ r := by
    rw [← Fin.sum_univ_eq_sum_range]
    rw [← Equiv.sum_comp ((ZMod.finEquiv 9).toEquiv.trans f.toEquiv) μ]
    apply Finset.sum_congr rfl
    intro i _
    change μ (f (i.val : ZMod 9)) = μ (f ((ZMod.finEquiv 9) i))
    rw [show (i.val : ZMod 9) = (ZMod.finEquiv 9) i from
      ZMod.natCast_zmod_val ((ZMod.finEquiv 9) i)]
  rw [sum_labelMass hP.toIsProfile hL] at hsum₂
  rw [Finset.sum_insert hQ₀, hm₀] at hbound
  norm_num at hsum₂ hbound
  linarith only [hsum₁, hsum₂, hbound]

end Erdos361.Row6
