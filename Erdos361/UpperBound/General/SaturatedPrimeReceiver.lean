module

public import Erdos361.Certificates.Cert6C.Domain
public import Erdos361.Certificates.Cert6C.Rows
public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.OriginalSmallMinima
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical rows for the saturated prime receiver certificate -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361

open Certificates.Cert6C

/-- Multiply by the negative inverse of the nonzero physical target label. -/
private def primeTargetRelabel {e : ℕ} [Fact e.Prime] {b : ZMod e} (hb : b ≠ 0) :
    ZMod e ≃+ ZMod e where
  toEquiv := Equiv.mulLeft₀ (-b⁻¹) (neg_ne_zero.mpr (inv_ne_zero hb))
  map_add' x y := mul_add (-b⁻¹) x y

/-- A half support at a prime quotient supplies the normalized physical receiver rows.
Relabel words by pulling them back to the physical quotient. -/
theorem exists_primeReceiverRows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s lo C zeroBound : ℝ} {e : ℕ} [Fact e.Prime] {b : ZMod e}
    {D : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (hs : 0 < s) (hs₁ : s < 1) (hlo : lo ≤ a) (has : a ≤ s) (hC : 0 ≤ C) (hCs : C < 1 - s)
    (hb₀ : b ≠ 0) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hzero : 0 ∈ D) (hcard : 2 * D.card + 1 = e) (hmiss : b ∉ D + D)
    (htails : ∀ c ∈ D, LabelTail U S e c C)
    (hzeroCap : ∀ {μ lam : ZMod e → ℝ}, LabelProfile U S s e μ lam → μ 0 ≤ zeroBound) :
    ∃ T Q : Finset ℕ, ∃ m : ℕ → ℝ,
      T ∈ halfSupports e ∧ Q ⊆ eligible e T ∧ ReceiverRows e T.toList Q.toList s lo C zeroBound m ∧
      m 0 + ∑ r ∈ Q, m r = (e : ℝ) * P s := by
  classical
  have he : 0 < e := (Fact.out : e.Prime).pos
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) hs.le e
  let σ : ZMod e ≃+ ZMod e := primeTargetRelabel hb₀
  have htarget : σ b = ((e - 1 : ℕ) : ZMod e) := by
    change -b⁻¹ * b = ((e - 1 : ℕ) : ZMod e)
    rw [neg_mul, inv_mul_cancel₀ hb₀, Nat.cast_sub (by omega : 1 ≤ e), ZMod.natCast_self,
      Nat.cast_one, zero_sub]
  let labels : ZMod e ↪ ℕ :=
    ⟨fun r => (σ r).val, fun _ _ h => σ.injective (ZMod.val_injective e h)⟩
  let actual (r : ℕ) : ZMod e := σ.symm (r : ZMod e)
  have hcast (r : ZMod e) : (labels r : ZMod e) = σ r := ZMod.natCast_zmod_val _
  have hactual (r : ZMod e) : actual (labels r) = r := by
    rw [show actual (labels r) = σ.symm (labels r : ZMod e) by rfl, hcast, σ.symm_apply_apply]
  have hactual_zero : actual 0 = 0 := by simp [actual]
  have hlabels_zero : labels 0 = 0 := by
    change (σ 0).val = 0
    simp
  have hlabels_lt (r : ZMod e) : labels r < e := ZMod.val_lt _
  let Qphys := (Finset.univ : Finset (ZMod e)).filter fun r => r ≠ 0 ∧ 0 < μ r
  let T := D.map labels
  let Q := Qphys.map labels
  let m (r : ℕ) := μ (actual r)
  have hm_zero : m 0 = μ 0 := congrArg μ hactual_zero
  have hmemT {r : ℕ} (hr : r ∈ T) : actual r ∈ D := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hr
    rwa [hactual]
  have hmemQ {r : ℕ} (hr : r ∈ Q) : actual r ≠ 0 ∧ 0 < m r := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hr
    simpa only [m, hactual] using (Finset.mem_filter.mp hc).2
  have hQlt {r : ℕ} (hr : r ∈ Q) : r < e := by
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hr
    exact hlabels_lt c
  have hcomp (r : ℕ) (hr : r < e) : actual (e - 1 - r) = b - actual r := by
    apply σ.injective
    simp only [actual, AddEquiv.apply_symm_apply, map_sub, htarget]
    exact Nat.cast_sub (by omega : r ≤ e - 1)
  have hT : T ∈ halfSupports e := by
    rw [halfSupports, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hr
      exact Finset.mem_range.mpr (hlabels_lt c)
    · exact Finset.mem_map.mpr ⟨0, hzero, hlabels_zero⟩
    · rw [show T.card = D.card by simp [T]]
      omega
    · intro r hr hcr
      have hrlt : r < e := by
        obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hr
        exact hlabels_lt c
      have hc := hmemT hcr
      rw [hcomp r hrlt] at hc
      exact hmiss (by simpa using Finset.add_mem_add hc (hmemT hr))
  have hQ : Q ⊆ eligible e T := by
    intro r hr
    have hpos := hmemQ hr
    rw [eligible, Finset.mem_filter, Finset.mem_range]
    refine ⟨hQlt hr, ?_, ?_⟩
    · rintro rfl
      exact hpos.1 hactual_zero
    · intro hcr
      have hc := hmemT hcr
      rw [hcomp r (hQlt hr)] at hc
      have hmass := labelMass_zero_of_complementTail hP hs.le hs₁.le
        hCs hb hL (htails _ hc)
      rw [sub_sub_cancel] at hmass
      exact (hpos.2.ne') hmass
  let lift (w : List ℕ) (i : Fin w.length) : ZMod e := actual (w.get i)
  have hsumCast (w : List ℕ) : (∑ i : Fin w.length, (w.get i : ZMod e)) = (w.sum : ZMod e) := by
    rw [← List.sum_ofFn]
    change (List.ofFn ((Nat.cast : ℕ → ZMod e) ∘ w.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get, Nat.cast_list_sum]
  have hsumLift (w : List ℕ) : σ (∑ i, lift w i) = (w.sum : ZMod e) := by
    rw [map_sum, ← hsumCast w]
    simp only [lift, actual, AddEquiv.apply_symm_apply]
  have hsumMass (w : List ℕ) : ∑ i, μ (lift w i) = (w.map m).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (m ∘ w.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  have hposWord (w : List ℕ) (hw : ∀ r ∈ w, r ∈ Q.toList) : ∀ i, 0 < μ (lift w i) :=
    fun i => (hmemQ (Finset.mem_toList.mp (hw _ (List.get_mem w i)))).2
  have htailWord (w : List ℕ) (hw : complement e w ∈ T.toList) :
      LabelTail U S e (b - ∑ i, lift w i) C := by
    have heq : actual ((e - 1 + e - w.sum % e) % e) = b - ∑ i, lift w i := by
      apply σ.injective
      simp only [actual, AddEquiv.apply_symm_apply, map_sub, htarget, hsumLift, ZMod.natCast_mod]
      rw [Nat.cast_sub (by have := Nat.mod_lt w.sum he; omega), Nat.cast_add, ZMod.natCast_self,
        add_zero, ZMod.natCast_mod]
    rw [← heq]
    exact htails _ (hmemT (Finset.mem_toList.mp hw))
  have hcostWord (w : List ℕ) (hw : w.sum % e = e - 1) :
      LabelCost U S e (b - ∑ i, lift w i) 0 := by
    have heq : ∑ i, lift w i = b := by
      apply σ.injective
      rw [hsumLift, htarget, ← ZMod.natCast_mod w.sum e, hw]
    simpa only [heq, sub_self] using labelCost_zero (l := U) (S := S) e
  have hrows : ReceiverRows e T.toList Q.toList s lo C zeroBound m := by
    constructor
    · exact fun r => labelMass_nonneg hL (actual r)
    · intro r _
      have h := labelMass_le_width he hP hs.le hL (actual r)
      rw [max_eq_right (sub_nonneg.mpr has)] at h
      linarith
    · intro w _ _ hw htw
      simpa only [hsumMass w] using
        labelTailRow hP hL hs.le he hb (lift w) (hposWord w hw) hC (htailWord w htw)
    · intro w hwlen _ hw htargetWord
      simpa only [hsumMass w, hm_zero, add_zero] using
        labelDeficitRow Shared.sumsetGrowth hP hL hs.le he hb hwlen (lift w)
          (hposWord w hw) (by norm_num) (hcostWord w htargetWord) (htails 0 hzero)
    · intro r w hwlen _ hw htargetWord hr
      let z := r :: w
      have hfirst : lift z ⟨0, by simp [z]⟩ = actual r := rfl
      have hleast : lo ≤ lam (actual r) :=
        hlo.trans (labelPacking he hP hs.le hL (hposWord z hw ⟨0, by simp [z]⟩)).2
      simpa only [hsumMass z, add_zero, sub_zero, z] using
        labelReceiverRow Shared.sumsetGrowth hP hL hs he hb hwlen (lift z) (hposWord z hw)
          (by norm_num) (hcostWord z htargetWord)
          (by rw [hfirst]; exact htails _ (hmemT (Finset.mem_toList.mp hr)))
          (by rw [hfirst]; exact hleast)
    · rw [hm_zero]
      exact hzeroCap hL
  refine ⟨T, Q, m, hT, hQ, hrows, ?_⟩
  have hmap : ∑ r ∈ Q, m r = ∑ r ∈ Qphys, μ r := by
    rw [show Q = Qphys.map labels by rfl, Finset.sum_map]
    simp only [m, hactual]
  have hzeroQ : 0 ∉ Qphys := by simp [Qphys]
  have hsumQ : ∑ r ∈ insert 0 Qphys, μ r = ∑ r, μ r := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    apply le_antisymm _ (labelMass_nonneg hL r)
    by_contra! hp
    have hr₀ : r ≠ 0 := fun heq => hr (heq ▸ Finset.mem_insert_self 0 Qphys)
    exact hr (Finset.mem_insert_of_mem (by simp [Qphys, hr₀, hp]))
  rw [hm_zero, hmap, ← Finset.sum_insert hzeroQ, hsumQ, sum_labelMass hP.toIsProfile hL]

/-- At `11/26`, the order-eleven refinement uses the absent short zero tail. -/
theorem exists_original_primeReceiverRows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo C : ℝ} {e : ℕ} [Fact e.Prime] {b : ZMod e}
    {A B : Finset (ZMod e)} {L R : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (hB : 37 / 364 < P (11 / 26))
    (hlo : lo ≤ a) (has : a ≤ 11 / 26) (hC : 0 ≤ C) (hCs : C < 1 - 11 / 26)
    (hb₀ : b ≠ 0)
    (hwin : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧
      SaturatedWindowPair (S n) n (leastPositive (S n)) (L n) (R n) e A B)
    (htails : ∀ c ∈ A + B, LabelTail U S e c C) :
    ∃ T Q : Finset ℕ, ∃ m : ℕ → ℝ,
      T ∈ halfSupports e ∧ Q ⊆ eligible e T ∧ OldRows e T.toList Q.toList lo C m ∧
      m 0 + ∑ r ∈ Q, m r = (e : ℝ) * P (11 / 26) := by
  obtain ⟨n, hbn, hfinite⟩ := hwin.exists
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hwin.mono fun _ hn => hn.1
  have hzero : 0 ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add hfinite.zero (hfinite.nested hfinite.zero)
  have hmiss : b ∉ (A + B) + (A + B) := by simpa only [hbn] using hfinite.omits
  refine exists_primeReceiverRows (s := 11 / 26)
    (zeroBound := if e = 11 then 11 / 26 - 1 / 13 else max 0 (11 / 26 - lo)) hP
    (by norm_num) (by norm_num) hlo has hC hCs hb₀ hb hzero hfinite.halfRank hmiss htails ?_
  intro μ lam hL
  by_cases h11 : e = 11
  · subst e
    obtain ⟨_, _, hNoTail, _⟩ := original_shortConductors_excluded hP h420 hB
    have hdvd : ∀ᶠ n : ℕ in U, 11 ∣ leastPositive (S n) := hwin.mono fun _ hn => hn.2.orderDvd
    have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
    have h := denseZeroClass_labelMass_le hP (by decide) (by norm_num) has hdvd hL hNoTail
    rw [ite_eq_left (rfl : (11 : ℕ) = 11)]
    exact h.trans (max_le (by norm_num) (by linarith))
  · rw [ite_eq_right h11]
    exact (labelMass_le_width (Fact.out : e.Prime).pos hP (by norm_num) hL 0).trans
      (max_le_max_left 0 (sub_le_sub_left hlo _))

end Erdos361
