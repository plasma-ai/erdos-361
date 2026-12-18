module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Rows.Row17.ZeroClass
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical rows for the small saturated quotients in Row 17 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row17

open Shared

/-- A forbidden word of positive-mass labels costs at least half the target scale. -/
theorem saturated_word_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e k : ℕ} {b c : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (htail : LabelTail U S e c (1 / 2))
    (r : Fin k → ZMod e) (hpos : ∀ i, 0 < μ (r i)) (hword : c + ∑ i, r i = b) :
    1 / 2 ≤ ∑ i, lam (r i) := by
  have hcost := labelCost_sum fun i => labelCost_of_leastScale hP.le_atTop hL (hpos i)
  have htarget := labelTail_add_labelCost (by norm_num) htail hcost
  rw [hword] at htarget
  linarith [one_le_of_labelTail_target hP hb htarget]

/-- Reflection at an omitted pure-word complement charges the missing zero width. -/
theorem saturated_zero_reflection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e h : ℕ} {b r : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam) (he : 0 < e) (hs : 0 ≤ s)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hmass : 0 < μ r) (hr : h • r = b) :
    μ 0 ≤ max ((1 - (h : ℝ) * lam r) / 2) (s - (1 - (h : ℝ) * lam r) / 2) := by
  obtain ⟨m, hm, hmlim⟩ := hL.least r hmass
  let v : ℕ → ℤ := fun n => (n : ℤ) - (h : ℤ) * m n
  apply zeroClass_reflection hP.le_atTop he hs hL (v := v)
  · filter_upwards [hb, hm, hP.omits] with n hbn hmn hn
    refine ⟨?_, ?_⟩
    · simpa [v, smul_eq_mul] using
        not_memInt_sub hn ((S n).nsmul_mem (mem_labelMembers.mp hmn.1).2.2.1 h)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have hclass := (mem_labelMembers.mp hmn.1).2.2.2
      change (((n : ℤ) - (h : ℤ) * m n : ℤ) : ZMod e) = 0
      push_cast
      rw [hbn, hclass, ← nsmul_eq_mul, hr, sub_self]
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hmlim.const_mul (h : ℝ))
    refine h.congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [v, sub_div, div_self hn', mul_div_assoc]

private theorem early_charge_finite {S : AddSubmonoid ℕ} {n e h E L m : ℕ} {r : ZMod e}
    (he : 0 < e) (hh : 1 ≤ h) (hn : n ∉ S) (hLE : L ≤ E) (hB : h * L ≤ n)
    (hr : h • r = (n : ZMod e)) (hm : ∀ z ∈ labelMembers S E e r, m ≤ z) :
    e * (h * (labelMembers S E e r).card + (labelMembers S E e 0).card) ≤
      max E (n - h * m) + h * (E - L) + (2 * h + 1) * e := by
  classical
  let A := labelMembers S L e r
  let R := labelMembers S E e r
  let B := labelMembers S E e (0 : ZMod e)
  let Y := OpenMathAgents.sumFinset (fun _ : Fin h => A)
  let D := Y.image (n - ·)
  let K := max E (n - h * m)
  have hA : A ⊆ R := fun z hz => by
    obtain ⟨hz₀, hzL, hzS, hzr⟩ := mem_labelMembers.mp hz
    exact mem_labelMembers.mpr ⟨hz₀, hzL.trans hLE, hzS, hzr⟩
  have hY : ∀ z ∈ Y, h * m ≤ z ∧ z ≤ n ∧ z ∈ S ∧ (z : ZMod e) = (n : ZMod e) := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hz
    have hf' (i : Fin h) := mem_labelMembers.mp (hf i)
    refine ⟨?_, ?_, S.sum_mem fun i _ => (hf' i).2.2.1, ?_⟩
    · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => hm (f i) (hA (hf i)))
    · refine le_trans ?_ hB
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hf' i).2.1)
    · rw [Nat.cast_sum, ← hr]
      calc ∑ i, (f i : ZMod e) = ∑ _i : Fin h, r :=
            Finset.sum_congr rfl fun i _ => (hf' i).2.2.2
        _ = h • r := by simp
  have hD : ∀ z ∈ D, z ≤ K ∧ (z : ZMod e) = 0 ∧ z ∉ S := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hmin, htop, hwS, hlabel⟩ := hY w hw
    refine ⟨(Nat.sub_le_sub_left hmin _).trans (le_max_right _ _), ?_, ?_⟩
    · rw [Nat.cast_sub htop, hlabel, sub_self]
    · intro hbad
      exact hn (by simpa only [Nat.sub_add_cancel htop] using S.add_mem hbad hwS)
  have hdisj : Disjoint D B := by
    rw [Finset.disjoint_left]
    exact fun z hzD hzB => (hD z hzD).2.2 (mem_labelMembers.mp hzB).2.2.1
  have hreflect : D.card = Y.card := by
    apply Finset.card_image_of_injOn
    intro j hj k hk hjk
    change n - j = n - k at hjk
    have hjn := (hY j hj).2.1
    have hkn := (hY k hk).2.1
    omega
  have hpacked := card_mul_le_of_same_label (lo := 0) (hi := K) he (D ∪ B) 0 (fun z hz => by
    rcases Finset.mem_union.mp hz with hzD | hzB
    · exact ⟨Nat.zero_le _, (hD z hzD).1, (hD z hzD).2.1⟩
    · have hz' := mem_labelMembers.mp hzB
      exact ⟨Nat.zero_le _, hz'.2.1.trans (le_max_left _ _), hz'.2.2.2⟩)
  rw [Finset.card_union_of_disjoint hdisj, hreflect, Nat.sub_zero] at hpacked
  have hgrow : h * A.card ≤ Y.card + h := by
    rcases A.eq_empty_or_nonempty with hA₀ | hA₀
    · simp [hA₀]
    · have hg := sumsetGrowth h (fun _ => A) hh (fun _ => hA₀)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hg
      change h * A.card ≤ Y.card + (h - 1) at hg
      omega
  have hshell := card_mul_le_of_same_label (lo := L) (hi := E) he (R \ A) r (fun z hz => by
    obtain ⟨hz, hzA⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hz0, hzE, hzS, hzr⟩ := mem_labelMembers.mp hz
    refine ⟨le_of_not_ge fun hzL => hzA (mem_labelMembers.mpr ⟨hz0, hzL, hzS, hzr⟩), hzE, hzr⟩)
  have hsumR : (R \ A).card + A.card = R.card := Finset.card_sdiff_add_card_eq_card hA
  change e * (h * R.card + B.card) ≤ K + h * (E - L) + (2 * h + 1) * e
  calc e * (h * R.card + B.card)
      = e * (h * A.card + B.card) + h * (e * (R \ A).card) := by rw [← hsumR]; ring
    _ ≤ e * (Y.card + B.card) + e * h + h * (E - L + e) := by
      have hg := Nat.mul_le_mul_left e (Nat.add_le_add_right hgrow B.card)
      have hs := Nat.mul_le_mul_left h hshell
      rw [Nat.add_right_comm Y.card h B.card, Nat.mul_add e (Y.card + B.card)] at hg
      omega
    _ ≤ K + h * (E - L) + (2 * h + 1) * e := by
      calc _ ≤ K + e + e * h + h * (E - L + e) := by omega
        _ = _ := by ring

/-- The early part of a positive label charges the zero deficit through its pure-word sums. -/
theorem saturated_early_charge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e h : ℕ} {b r : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam) (he : 0 < e) (hs : 0 ≤ s)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hmass : 0 < μ r) (hh : 1 ≤ h) (hr : h • r = b) :
    (h : ℝ) * (μ r - max 0 (s - 1 / h)) ≤ s - μ 0 + max 0 (1 - (h : ℝ) * lam r - s) := by
  obtain ⟨m, hm, hmlim⟩ := hL.least r hmass
  let u := min s (1 / (h : ℝ))
  let E (n : ℕ) := ⌊s * n⌋₊
  let L (n : ℕ) := ⌊u * n⌋₊
  let K (n : ℕ) := max (E n) (n - h * m n)
  have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hu : 0 ≤ u := le_min hs (by positivity)
  have hsU : s - u = max 0 (s - 1 / h) := by dsimp [u]; simp only [min_def, max_def]; split_ifs <;> linarith
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have hLlim : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 u) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hu))
  have hcost := (tendsto_const_nhds (x := (1 : ℝ))).sub (hmlim.const_mul (h : ℝ))
  have hK : Tendsto (fun n => (K n : ℝ) / n) U (𝓝 (max s (1 - (h : ℝ) * lam r))) := by
    refine (hE.max hcost).congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hEq : (K n : ℝ) = max (E n : ℝ) ((n : ℝ) - (h : ℝ) * m n) := by
      dsimp only [K]
      rw [Nat.cast_max]
      by_cases hc : h * m n ≤ n
      · rw [Nat.cast_sub hc, Nat.cast_mul]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, max_eq_left (Nat.cast_nonneg _), max_eq_left]
        have hc' : (n : ℝ) ≤ (h : ℝ) * m n := by exact_mod_cast (show n ≤ h * m n by omega)
        linarith [Nat.cast_nonneg (α := ℝ) (E n)]
    rw [hEq, ← max_div_div_right hn'.le, sub_div, div_self hn'.ne', mul_div_assoc]
  have hlim := (((hL.mass r).const_mul (h : ℝ)).add (hL.mass 0))
  have herr : Tendsto (fun n : ℕ => (((2 * h + 1) * e : ℕ) : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
  have hbound := le_of_tendsto_of_tendsto hlim
    ((hK.add ((hE.sub hLlim).const_mul (h : ℝ))).add herr) (by
      filter_upwards [hP.omits, hb, hm, hP.le_atTop (eventually_gt_atTop 0)] with n hn hbn hmn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hLE : L n ≤ E n := Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)
      have hB : h * L n ≤ n := by
        have hfloor := (Nat.floor_le (mul_nonneg hu hn'.le)).trans
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le)
        have hlast : (h : ℝ) * ((1 / (h : ℝ)) * n) = n := by field_simp
        exact_mod_cast (mul_le_mul_of_nonneg_left hfloor hh'.le).trans_eq hlast
      have hfinite := early_charge_finite he hh hn hLE hB (hr.trans hbn.symm) hmn.2
      have hc : (e : ℝ) * ((h : ℝ) * (labelMembers (S n) (E n) e r).card +
          (labelMembers (S n) (E n) e 0).card) ≤
          (K n : ℝ) + (h : ℝ) * ((E n : ℝ) - (L n : ℝ)) + (((2 * h + 1) * e : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hLE]
        exact_mod_cast hfinite
      convert div_le_div_of_nonneg_right hc hn'.le using 1 <;> dsimp only [E] <;> ring)
  rw [add_zero, hsU] at hbound
  have hhmax : max s (1 - (h : ℝ) * lam r) = s + max 0 (1 - (h : ℝ) * lam r - s) := by
    simp only [max_def]; split_ifs <;> linarith
  rw [hhmax] at hbound
  linarith

end Erdos361.Row17
