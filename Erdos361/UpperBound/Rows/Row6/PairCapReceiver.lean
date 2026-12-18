module

public import Erdos361.Certificates.Cert6C.Domain
public import Erdos361.Certificates.Row6PairCap.Classes
public import Erdos361.Certificates.Row6PairCap.Rows
public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.Certificates.Row6PairCap.Cover
import Erdos361.Certificates.Row6PairCap.SmallCover
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 pair cap: the prime receiver rows

At a saturated prime quotient, the label masses through `s = 37/84` satisfy the receiver rows once
the target label is moved to `e - 1` by a unit. At order thirteen the certificate of the class
`(1/25, 149/320)`, of the class `(0, 37/84)` for tails from `37/84`, or of a small-scale class
`(l, C)` for tails from `C` at `a ≥ l`, then bounds `P(s)` by `3/28`. The rows hold at any actual
period. -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Row6

open Certificates.Cert6C (complement halfSupports eligible)
open Certificates.Row6PairCap (ReceiverRows receiverCapK0 receiverCapK25 receiverCap_of_mem
  smallClass_bounds smallClasses)

/-- Multiply by the negative inverse of the nonzero physical target label. -/
private def targetRelabel {e : ℕ} [Fact e.Prime] {b : ZMod e} (hb : b ≠ 0) :
    ZMod e ≃+ ZMod e where
  toEquiv := Equiv.mulLeft₀ (-b⁻¹) (neg_ne_zero.mpr (inv_ne_zero hb))
  map_add' x y := mul_add (-b⁻¹) x y

/-- **Receiver rows at `37/84`.** At a saturated prime quotient, the actual label masses
satisfy `ReceiverRows`. Words are relabeled by pulling them back to the physical
quotient, so the label profile and the integer progressions keep their labels. -/
theorem exists_receiverRows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo C : ℝ} {e : ℕ} [Fact e.Prime] {b : ZMod e}
    {A B : Finset (ZMod e)} {y L R : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hlo : lo ≤ a) (has : a ≤ 37 / 84) (hC : 0 ≤ C) (hCs : C < 1 - 37 / 84)
    (hb₀ : b ≠ 0)
    (hwin : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧
      SaturatedWindowPair (S n) n (y n) (L n) (R n) e A B)
    (htails : ∀ c ∈ A + B, LabelTail U S e c C) :
    ∃ T Q : Finset ℕ, ∃ m : ℕ → ℝ,
      T ∈ halfSupports e ∧ Q ⊆ eligible e T ∧ ReceiverRows e T.toList Q.toList lo C m ∧
      m 0 + ∑ r ∈ Q, m r = (e : ℝ) * P (37 / 84) := by
  classical
  let s : ℝ := 37 / 84
  have hs : 0 < s := by norm_num [s]
  have he : 0 < e := (Fact.out : e.Prime).pos
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) hs.le e
  obtain ⟨n, hbn, hfinite⟩ := hwin.exists
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hwin.mono fun _ hn => hn.1
  have hzero : 0 ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add hfinite.zero (hfinite.nested hfinite.zero)
  have hmiss : b ∉ (A + B) + (A + B) := by simpa only [hbn] using hfinite.omits
  let σ : ZMod e ≃+ ZMod e := targetRelabel hb₀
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
  let T := (A + B).map labels
  let Q := Qphys.map labels
  let m (r : ℕ) := μ (actual r)
  have hm_zero : m 0 = μ 0 := congrArg μ hactual_zero
  have hmemT {r : ℕ} (hr : r ∈ T) : actual r ∈ A + B := by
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
    · have h := hfinite.halfRank
      rw [show T.card = (A + B).card by simp [T]]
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
      have hmass := labelMass_zero_of_complementTail hP hs.le (by norm_num [s])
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
  have hrows : ReceiverRows e T.toList Q.toList lo C m := by
    constructor
    · exact fun r => labelMass_nonneg hL (actual r)
    · intro r _
      have h := labelMass_le_width he hP hs.le hL (actual r)
      rw [max_eq_right (sub_nonneg.mpr has)] at h
      linarith
    · intro w _ _ hw htw
      simpa only [hsumMass w, s] using
        labelTailRow hP hL hs.le he hb (lift w) (hposWord w hw) hC (htailWord w htw)
    · intro w hwlen _ hw htargetWord
      simpa only [hsumMass w, hm_zero, add_zero, s] using
        labelDeficitRow Shared.sumsetGrowth hP hL hs.le he hb hwlen (lift w)
          (hposWord w hw) (by norm_num) (hcostWord w htargetWord) (htails 0 hzero)
    · intro r w hwlen _ hw htargetWord hr
      let z := r :: w
      have hfirst : lift z ⟨0, by simp [z]⟩ = actual r := rfl
      have hleast : lo ≤ lam (actual r) :=
        hlo.trans (labelPacking he hP hs.le hL (hposWord z hw ⟨0, by simp [z]⟩)).2
      simpa only [hsumMass z, add_zero, sub_zero, s, z] using
        labelReceiverRow Shared.sumsetGrowth hP hL hs he hb hwlen (lift z) (hposWord z hw)
          (by norm_num) (hcostWord z htargetWord)
          (by rw [hfirst]; exact htails _ (hmemT (Finset.mem_toList.mp hr)))
          (by rw [hfirst]; exact hleast)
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

/-- **Row 6 pair cap, order thirteen.** A saturated pair of order thirteen with tails from
`149/320` gives `P(37/84) ≤ 3/28` for `a ≥ 1/25`. -/
theorem profile_le_of_receiverPair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {b : ZMod 13} {A B : Finset (ZMod 13)} {y L R : ℕ → ℕ}
    (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a) (has : a ≤ 37 / 84) (hb₀ : b ≠ 0)
    (hwin : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b ∧
      SaturatedWindowPair (S n) n (y n) (L n) (R n) 13 A B)
    (htails : ∀ c ∈ A + B, LabelTail U S 13 c (149 / 320)) :
    P (37 / 84) ≤ 3 / 28 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨T, Q, m, hT, hQ, hrows, hsum⟩ :=
    exists_receiverRows hP ha has (by norm_num) (by norm_num) hb₀ hwin htails
  have hcap := receiverCapK25 hT hQ hrows
  have hzero : 0 ∉ Q := fun hz => (Finset.mem_filter.mp (hQ hz)).2.1 rfl
  rw [Finset.sum_insert hzero, hsum] at hcap
  push_cast at hcap
  linarith

/-- **Row 6 pair cap, order thirteen, at any scale.** A saturated pair of order thirteen with
tails from `37/84` gives `P(37/84) ≤ 3/28`. -/
theorem profile_le_of_receiverPairK0 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {b : ZMod 13} {A B : Finset (ZMod 13)} {y L R : ℕ → ℕ}
    (hP : StandingProfile U S P a) (ha : 0 ≤ a) (has : a ≤ 37 / 84) (hb₀ : b ≠ 0)
    (hwin : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b ∧
      SaturatedWindowPair (S n) n (y n) (L n) (R n) 13 A B)
    (htails : ∀ c ∈ A + B, LabelTail U S 13 c (37 / 84)) :
    P (37 / 84) ≤ 3 / 28 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨T, Q, m, hT, hQ, hrows, hsum⟩ :=
    exists_receiverRows hP ha has (by norm_num) (by norm_num) hb₀ hwin htails
  have hcap := receiverCapK0 hT hQ hrows
  have hzero : 0 ∉ Q := fun hz => (Finset.mem_filter.mp (hQ hz)).2.1 rfl
  rw [Finset.sum_insert hzero, hsum] at hcap
  push_cast at hcap
  linarith

/-- **Row 6 pair cap, order thirteen, at a small-scale class.** A saturated pair of order
thirteen with tails from the height `C` of a small-scale class `(l, C)` gives
`P(37/84) ≤ 3/28` for `a ≥ l`. -/
theorem profile_le_of_receiverPairSmall {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {l C : Certificates.NQ} {b : ZMod 13} {A B : Finset (ZMod 13)}
    {y L R : ℕ → ℕ}
    (hlC : (l, C) ∈ smallClasses) (hP : StandingProfile U S P a) (ha : (l.val : ℝ) ≤ a)
    (has : a ≤ 37 / 84) (hb₀ : b ≠ 0)
    (hwin : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b ∧
      SaturatedWindowPair (S n) n (y n) (L n) (R n) 13 A B)
    (htails : ∀ c ∈ A + B, LabelTail U S 13 c C.val) :
    P (37 / 84) ≤ 3 / 28 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨-, -, hC, hCs, -, -⟩ := smallClass_bounds hlC
  obtain ⟨T, Q, m, hT, hQ, hrows, hsum⟩ :=
    exists_receiverRows hP ha has hC hCs hb₀ hwin htails
  have hcap := receiverCap_of_mem hlC hT hQ hrows
  have hzero : 0 ∉ Q := fun hz => (Finset.mem_filter.mp (hQ hz)).2.1 rfl
  rw [Finset.sum_insert hzero, hsum] at hcap
  push_cast at hcap
  linarith

end Erdos361.Row6
