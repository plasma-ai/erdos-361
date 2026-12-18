module

public import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.LabelRows
import Erdos361.Certificates.Cert6B.Cover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # The saturated order-nine cutoff at `11/26` -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361

/-- Negation transports the second nonzero multiple of three to the first one. -/
private theorem exists_orderNineRelabel {b : ZMod 9} (hb : b = 3 ∨ b = 6) :
    ∃ f : ZMod 9 ≃+ ZMod 9, f 3 = b := by
  rcases hb with rfl | rfl
  · exact ⟨AddEquiv.refl _, rfl⟩
  · let f : ZMod 9 ≃+ ZMod 9 :=
      { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg,
        right_inv := neg_neg, map_add' := neg_add }
    exact ⟨f, by decide +kernel⟩

/-- A saturated half support and its reflection account for every nonfixed label. -/
private theorem orderNine_complement_mem {T : Finset (ZMod 9)} {b z : ZMod 9}
    (hT : T.card = 4) (hmiss : b ∉ T + T) (hz : b - z = z) {r : ZMod 9} (hr : r ≠ z) :
    r ∈ T ∨ b - r ∈ T := by
  let R := T.image (b - ·)
  have hdis : Disjoint T R := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hy
    apply hmiss
    rw [← sub_add_cancel b y, heq]
    exact Finset.add_mem_add hx hy
  have hR : R.card = 4 := by
    rw [Finset.card_image_of_injective _ (sub_right_injective : Function.Injective (b - ·)), hT]
  have hzT : z ∉ T := by
    intro h
    apply hmiss
    have hsum := Finset.add_mem_add h h
    have hzz : b = z + z := by rw [← sub_add_cancel b z, hz]
    exact hzz ▸ hsum
  have hzR : z ∉ R := by
    intro h
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp h
    have heq : y = z := sub_right_injective (hyz.trans hz.symm)
    exact hzT (heq ▸ hy)
  have hc : T ∪ R = Finset.univ.erase z := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact (Finset.mem_union.mp hx).elim hzT hzR
    · rw [Finset.card_union_of_disjoint hdis, hT, hR, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, ZMod.card]
  have hm : r ∈ T ∪ R := hc ▸ Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩
  refine (Finset.mem_union.mp hm).imp_right fun h => ?_
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
  rwa [← heq, sub_sub_cancel]

/-- **Physical reduction.** A half support with a common complementary tail at cutoff `11/26`
and the order-nine zero tail yields the checked cap. -/
theorem profile_le_of_orderNineReceiver {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a C : ℝ} {b : ZMod 9} {T : Finset (ZMod 9)} {μ lam : ZMod 9 → ℝ}
    (hGrowth : Shared.SumsetGrowth) (hP : StandingProfile l S P a)
    (hL : LabelProfile l S (11 / 26) 9 μ lam)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod 9) = b) (hb₃ : b = 3 ∨ b = 6)
    (hT₀ : 0 ∈ T) (hT : T.card = 4) (hmiss : b ∉ T + T) (hC : C < 1 - 11 / 26)
    (htail : ∀ c ∈ T, LabelTail l S 9 c C) (hzero : LabelTail l S 9 0 (1 / 3)) :
    P (11 / 26) ≤ 209 / 2106 := by
  classical
  obtain ⟨f, hf⟩ := exists_orderNineRelabel hb₃
  let ν (r : ℕ) := μ (f (r : ZMod 9))
  let Q := ((Finset.range 9).erase 0).filter (fun r => 0 < ν r)
  let m (r : ℕ) := if r = 0 then μ 0 - (11 / 26 - 1 / 3) else ν r
  have hQ₀ : 0 ∉ Q := by simp [Q]
  have hQν {r : ℕ} (hr : r ∈ Q) : 0 < ν r := (Finset.mem_filter.mp hr).2
  have hmν {r : ℕ} (hr : r ∈ Q) : m r = ν r := by
    exact ite_eq_right (fun h : r = 0 => hQ₀ (h ▸ hr))
  have hm₀ : m 0 = μ 0 - (11 / 26 - 1 / 3) := ite_eq_left rfl
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hμ (r : ZMod 9) : μ r ≤ 11 / 26 :=
    (labelMass_le_width (by decide) hP (by norm_num) hL r).trans (max_le (by norm_num) (by linarith only [ha]))
  have hμ₀ := labelTail_lowerWidth hP.le_atTop hL (by decide) (by norm_num) hzero
  have hm (r : ℕ) : 0 ≤ m r := by
    by_cases hr : r = 0
    · subst r
      rw [hm₀]
      linarith [(le_max_right 0 (11 / 26 - 1 / 3)).trans hμ₀]
    · rw [show m r = ν r from ite_eq_right hr]
      exact labelMass_nonneg hL _
  have hTtail (c : ZMod 9) (hc : c ∈ T) : μ (b - c) = 0 :=
    labelMass_zero_of_complementTail hP (by norm_num) (by norm_num) hC hb hL (htail c hc)
  have h3 : 3 ∉ Q := by
    intro hr
    have heq : ν 3 = 0 := by
      change μ (f (3 : ZMod 9)) = 0
      rw [hf]
      simpa only [sub_zero] using hTtail 0 hT₀
    exact (hQν hr).ne' heq
  have hQ : Q ⊆ {1, 2, 4, 5, 6, 7, 8} := by
    intro r hr
    obtain ⟨hr₀, hr₉⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hr).1
    have hr₉ := Finset.mem_range.mp hr₉
    have hr₃ : r ≠ 3 := fun heq => h3 (heq ▸ hr)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hpair {r t : ℕ} (hrt : (3 : ZMod 9) - r = t) (hr₆ : (r : ZMod 9) ≠ 6) :
      ¬ (r ∈ Q ∧ t ∈ Q) := by
    rintro ⟨hr, ht⟩
    have hz : b - f 6 = f 6 := by rw [← hf, ← map_sub]; congr 1
    have hrz : f (r : ZMod 9) ≠ f 6 := fun h => hr₆ (f.injective h)
    have hrt' : b - f (r : ZMod 9) = f (t : ZMod 9) := by rw [← hf, ← map_sub, hrt]
    rcases orderNine_complement_mem hT hmiss hz hrz with hin | hin
    · have h := hTtail _ hin
      rw [hrt'] at h
      exact (hQν ht).ne' h
    · rw [hrt'] at hin
      have h := hTtail _ hin
      rw [← hrt', sub_sub_cancel] at h
      exact (hQν hr).ne' h
  have hword (w : List ℕ) (hlen : 2 ≤ w.length) (hw : w.sum % 9 = 3)
      (hmem : ∀ r ∈ w, r ∈ Q) :
      m 0 + (w.map m).sum ≤ 1 / 3 + max 0 ((w.length : ℝ) * (11 / 26) - 1) := by
    let r (i : Fin w.length) := f (w.get i : ZMod 9)
    have hcast : (w.sum : ZMod 9) = 3 := by
      rw [← ZMod.natCast_mod w.sum 9, hw]
      rfl
    have hsum : (∑ i, r i) = b := by
      rw [show (∑ i, r i) = f (∑ i : Fin w.length, (w.get i : ZMod 9)) from
        (map_sum f _ _).symm, ← hf]
      congr 1
      rw [← Nat.cast_sum, ← List.sum_ofFn, List.ofFn_get]
      exact hcast
    have hcost : LabelCost l S 9 (b - ∑ i, r i) 0 := by
      simpa only [hsum, sub_self] using labelCost_zero (l := l) (S := S) 9
    have hdef := labelDeficitRow hGrowth hP hL (by norm_num) (by decide) hb
      (show 1 ≤ w.length by omega) r (fun i => hQν (hmem _ (List.get_mem w i)))
      (by norm_num) hcost hzero
    have hmapped : (List.ofFn fun i => μ (r i)) = w.map m := by
      rw [show (fun i => μ (r i)) = m ∘ w.get from
        funext (fun i => (hmν (hmem _ (List.get_mem w i))).symm), ← List.map_ofFn, List.ofFn_get]
    rw [← List.sum_ofFn, hmapped, add_zero, max_eq_left (by norm_num : (1 / 3 : ℝ) - 11 / 26 ≤ 0),
      add_zero] at hdef
    rw [hm₀]
    linarith only [hdef]
  have hbound := Certificates.Cert6B.orderNineCap Q m hQ (hpair (by decide) (by decide)) (hpair (by decide) (by decide))
    (hpair (by decide) (by decide)) hm (by rw [hm₀]; linarith [hμ 0])
    (fun r hr => (hmν hr).trans_le (hμ _)) (fun w hw _ => hword w hw)
  have hsum₁ : (∑ r ∈ Finset.range 9, ν r) = μ 0 + ∑ r ∈ Q, m r := by
    have hsub : insert 0 Q ⊆ Finset.range 9 := by
      refine Finset.insert_subset_iff.mpr ⟨by decide, fun r hr => ?_⟩
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    rw [← Finset.sum_subset hsub, Finset.sum_insert hQ₀]
    · rw [show ν 0 = μ 0 by simp [ν], Finset.sum_congr rfl (fun _ hr => (hmν hr).symm)]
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
    rw [show (i.val : ZMod 9) = (ZMod.finEquiv 9) i from ZMod.natCast_zmod_val ((ZMod.finEquiv 9) i)]
  rw [sum_labelMass hP.toIsProfile hL] at hsum₂
  rw [hm₀] at hbound
  norm_num at hsum₂
  linarith only [hsum₁, hsum₂, hbound]

/-- **Order nine.** A saturated pair of cutoffs whose ceiling is below (1-s) gives the certified
order-nine prefix bound. -/
theorem profile_le_of_orderNineSaturatedPair {l : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y u v C : ℝ} {y U V : ℕ → ℕ}
    {A B : Finset (ZMod 9)} {b : ZMod 9}
    (hGrowth : Shared.SumsetGrowth) (hP : StandingProfile l S P a) (hy : IsActualPeriod l S y Y)
    (hU : Tendsto (fun n => (U n : ℝ) / n) l (𝓝 u))
    (hV : Tendsto (fun n => (V n : ℝ) / n) l (𝓝 v)) (hv : v < 1)
    (h₃ : ∀ᶠ n in l, 3 ∣ n) (hb : ∀ᶠ n : ℕ in l, (n : ZMod 9) = b)
    (hb₀ : b ≠ 0) (hA : 0 ∈ A) (hAB : A ⊆ B)
    (hcard : 2 * (A + B).card + 1 = 9) (hmiss : b ∉ (A + B) + (A + B))
    (hsat : ∀ᶠ n in l, SaturatedWindowPair (S n) n (y n) (U n) (V n) 9 A B)
    (hbudget : 2 * (u + v) ≤ 1 + Y) (hC : C < 1 - 11 / 26)
    (htail : ∀ c ∈ A + B, LabelTail l S 9 c C) :
    P (11 / 26) ≤ 209 / 2106 := by
  have hbcast : (b.cast : ZMod 3) = 0 := by
    obtain ⟨n, hbn, hdn⟩ := (hb.and h₃).exists
    rw [← hbn, ZMod.cast_natCast (by decide : 3 ∣ 9)]
    exact (ZMod.natCast_eq_zero_iff n 3).mpr hdn
  have hcases : ∀ b : ZMod 9, b ≠ 0 → (b.cast : ZMod 3) = 0 → b = 3 ∨ b = 6 := by
    decide +kernel
  have hVn : ∀ᶠ n in l, V n ≤ n := by
    filter_upwards [hV.eventually (gt_mem_nhds hv), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hn₀
    have hn₀' : 0 < (n : ℝ) := by exact_mod_cast hn₀
    have hn' := (div_lt_iff₀ hn₀').mp hn
    exact_mod_cast (show (V n : ℝ) ≤ n by simpa using hn'.le)
  obtain ⟨_, _, hheight, htail₀⟩ :=
    orderNine_saturatedPair_bounds hP hy hU hV h₃ hVn hsat hbudget
  have hc₀ : 2 * u - Y ≤ 1 / 3 := by linarith only [hy.pos, hheight]
  have hzero : LabelTail l S 9 0 (1 / 3) := by
    intro ε hε
    filter_upwards [htail₀ ε hε] with n hn
    intro z hz hzle
    apply hn z hz
    exact (mul_le_mul_of_nonneg_right (by linarith only [hc₀]) (Nat.cast_nonneg n)).trans hzle
  have hT₀ : 0 ∈ A + B := by simpa using Finset.add_mem_add hA (hAB hA)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) l (s := 11 / 26) (by norm_num) 9
  exact profile_le_of_orderNineReceiver hGrowth hP hL hb (hcases b hb₀ hbcast)
    hT₀ (by omega) hmiss hC htail hzero

end Erdos361
