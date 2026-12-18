module

public import Erdos361.UpperBound.Anchors.A15.HighSevenTails
public import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Width bound from two nested seventh-power tail ranks -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A15

open Shared T6 Certificates.A15Powers

private theorem power_step {e : ℕ} {Q : Finset (ZMod e)} (hz : 0 ∈ Q) (h : ℕ) :
    sumFinset (fun _ : Fin h => Q) ⊆ sumFinset (fun _ : Fin (h + 1) => Q) := by
  intro r hr
  exact Finset.mem_add.mpr ⟨r, hr, 0, hz, add_zero r⟩

private theorem indicator_sum {e : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.range e) (c : ℝ) :
    (∑ i ∈ Finset.range e, if i ∈ B then c else 0) = (B.card : ℝ) * c := by
  rw [← Finset.sum_filter]
  have h : (Finset.range e).filter (· ∈ B) = B := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hr => ⟨hB hr, hr⟩⟩
  rw [h]
  simp

/-- The physical tails at lengths six and seven bound the anchor score in each larger order. -/
theorem high_seven_integral_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} (he : 0 < e) (hP : StandingProfile U S P a)
    (ha : 1 / 20 ≤ a) {b : ZMod e} {Q : Finset (ZMod e)} (hzero : 0 ∈ Q)
    (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q)) (haper : Aperiodic (sumFinset (fun _ : Fin 7 => Q)))
    (hrank : (e, Q.card) ∈ sevenIntegralRanks) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htails : ∀ h, 2 ≤ h → ∀ r ∈ sumFinset (fun _ : Fin h => Q),
      ProfileTail U S (1 : ZMod e) r (height (sevenGate e 0 Q.card) h).val) :
    P (921 / 3080) ≤ 3 / 56 := by
  have : NeZero e := ⟨he.ne'⟩
  let g := sevenGate e 0 Q.card
  let A : ℝ := 1 / 20
  let C : ℝ := 921 / 3080
  let f (h : ℕ) : ℝ := 1 - (height g h).val
  let W (h : ℕ) := sumFinset (fun _ : Fin h => Q)
  let B (h : ℕ) := (W h).image (fun r => (b - r).val)
  let c₆ := C - f 7
  let c₇ := f 7 - A
  have hC : 0 ≤ C := by norm_num [C]
  have hAC : A ≤ C := by norm_num [A, C]
  have hAcast : (g.scaleLo.val : ℝ) = A := by norm_num [g, sevenGate, A, Certificates.NQ.val_ofFrac]
  have hCcast : (g.cutoff.val : ℝ) = C := by norm_num [g, sevenGate, C, Certificates.NQ.val_ofFrac]
  have hfn (h : ℕ) : ((1 - (height g h).val : ℚ) : ℝ) = f h := by simp [f]
  have hn := sevenIntegral_bound hrank
  change g.cutoff.val ≤ 1 - (height g 6).val ∧ (1 - (height g 7).val) ≤ g.cutoff.val ∧
    g.scaleLo.val ≤ (1 - (height g 7).val) ∧ _ at hn
  have h6 : C ≤ f 6 := by
    rw [← hCcast, ← hfn]
    exact_mod_cast hn.1
  have h7 : f 7 ≤ C := by
    rw [← hCcast, ← hfn]
    exact_mod_cast hn.2.1
  have hA7 : A ≤ f 7 := by
    rw [← hAcast, ← hfn]
    exact_mod_cast hn.2.2.1
  have h₆₀ : 0 ≤ c₆ := sub_nonneg.mpr h7
  have h₇₀ : 0 ≤ c₇ := sub_nonneg.mpr hA7
  have hnum : (e : ℝ) * (C - A) - (6 * ((Q.card : ℝ) - 1) + 1) * c₆ -
      (7 * ((Q.card : ℝ) - 1) + 1) * c₇ ≤ (3 / 56 : ℝ) * e := by
    have hr := (Rat.cast_le (K := ℝ)).mpr hn.2.2.2
    push_cast at hr
    rw [hCcast, hAcast] at hr
    exact hr
  have hBsub (h : ℕ) : B h ⊆ Finset.range e := by
    intro r hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  have hBcard (h : ℕ) : (B h).card = (W h).card := by
    apply Finset.card_image_of_injective
    intro v u h
    apply sub_right_injective
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod e) h
  have hBzero {h : ℕ} (hh : W h ⊆ W 7) : 0 ∉ B h := by
    intro hm
    obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp hm
    have heq : b - v = 0 := by
      simpa only [ZMod.natCast_zmod_val, Nat.cast_zero] using congrArg (Nat.cast : ℕ → ZMod e) hval
    exact hmiss ((sub_eq_zero.mp heq).symm ▸ hh hv)
  have hW67 : W 6 ⊆ W 7 := power_step hzero 6
  have hBcount (h : ℕ) (hl : 1 ≤ h) (hu : h ≤ 7) :
      (h : ℝ) * ((Q.card : ℝ) - 1) + 1 ≤ (B h).card := by
    have hA : Aperiodic (W h) := (aperiodic_initial (fun _ : Fin 7 => Q) haper h hu)
    have hc := sum_card_le_of_aperiodic hl (fun _ : Fin h => Q) (fun _ => ⟨0, hzero⟩) hA
    have hc' : h * Q.card ≤ (W h).card + (h - 1) := by simpa [Finset.sum_const, mul_comm] using hc
    have hcR := (show (h : ℝ) * Q.card ≤ ((W h).card : ℝ) + ((h - 1 : ℕ) : ℝ) from by
      exact_mod_cast hc')
    rw [Nat.cast_sub hl, Nat.cast_one, ← hBcard] at hcR
    linarith only [hcR]
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData (u := 1) hP hC he
    (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod e)))
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hbase (i : ℕ) : w i ≤ C - A := by
    by_cases hi : i = 0
    · subst i
      simpa [w, A] using D.zero_mass.trans (sub_le_sub_left (le_min ha hAC) C)
    · by_cases hi' : i ∈ E
      · simp only [w, ite_eq_left (Or.inr hi')]
        exact (D.packing i hi').trans (sub_le_sub_left (ha.trans (first_height_ge_minimum D hP hi')) C)
      · simp only [w, ite_eq_right (not_or_intro hi hi')]
        exact sub_nonneg.mpr hAC
  have htailWidth (h : ℕ) (hh : 2 ≤ h) (hsub : W h ⊆ W 7) {i : ℕ} (hi : i ∈ B h) :
      w i ≤ max (C - f h) 0 := by
    have hi₀ : i ≠ 0 := fun h => hBzero hsub (h ▸ hi)
    by_cases hi' : i ∈ E
    · obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp hi
      have heq : (i : ZMod e) = b - v := by
        simpa only [ZMod.natCast_zmod_val] using (congrArg (Nat.cast : ℕ → ZMod e) hval).symm
      have hres : (∑ _ : Fin 1, (i : ZMod e)) + v = b := by simp [heq]
      have hH : (0 : ℝ) ≤ (height g h).val := by exact_mod_cast Certificates.NQ.val_nonneg _
      have htail' : ProfileTail U S ((1 : ℕ) : ZMod e) v (height g h).val := by
        simpa only [Nat.cast_one] using htails h hh v hv
      have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = b := by
        simpa only [Nat.cast_one, one_mul] using hb
      have hcost := word_width_le_of_tail D hP (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod e)))
        hH htail' hb' (fun _ : Fin 1 => i) (fun _ => hi') hres
      simp only [w, ite_eq_left (Or.inr hi')]
      apply le_max_of_le_left
      simp only [Fin.sum_univ_one, Nat.cast_one, one_mul] at hcost
      dsimp [f]
      linarith only [hcost]
    · simp only [w, ite_eq_right (not_or_intro hi₀ hi')]
      exact le_max_right _ _
  have hcredit (i : ℕ) (h : ℕ) (c : ℝ) (hc : 0 ≤ c) : (if i ∈ B h then c else 0) ≤ c := by
    split
    · rfl
    · exact hc
  have hrow (i : ℕ) :
      w i ≤ C - A - (if i ∈ B 6 then c₆ else 0) - (if i ∈ B 7 then c₇ else 0) := by
    by_cases hi₆ : i ∈ B 6
    · rw [ite_eq_left hi₆]
      have hi := htailWidth 6 (by decide) hW67 hi₆
      rw [max_eq_right (sub_nonpos.mpr h6)] at hi
      have h₇ := hcredit i 7 c₇ h₇₀
      dsimp [c₆, c₇] at *
      linarith only [hi, h₇]
    rw [ite_eq_right hi₆]
    by_cases hi₇ : i ∈ B 7
    · rw [ite_eq_left hi₇]
      have hi := htailWidth 7 (by decide) le_rfl hi₇
      rw [max_eq_left (sub_nonneg.mpr h7)] at hi
      dsimp [c₇]
      linarith only [hi]
    rw [ite_eq_right hi₇, sub_zero, sub_zero]
    exact hbase i
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr he
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ∑ i ∈ Finset.range e, w i = (e : ℝ) * P C := by
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  have hc := Finset.sum_le_sum (s := Finset.range e) (fun i _ => hrow i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum] at hc
  rw [indicator_sum (hBsub 6), indicator_sum (hBsub 7)] at hc
  have hsix := mul_le_mul_of_nonneg_right (hBcount 6 (by decide) (by decide)) h₆₀
  have hseven := mul_le_mul_of_nonneg_right (hBcount 7 (by decide) (by decide)) h₇₀
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  apply (mul_le_mul_iff_right₀ heR).mp
  change (e : ℝ) * P C ≤ (e : ℝ) * (3 / 56)
  rw [← mul_sub] at hc
  have hcharges := sub_le_sub (sub_le_sub (le_refl ((e : ℝ) * (C - A))) hsix) hseven
  exact hc.trans (hcharges.trans (hnum.trans_eq (mul_comm _ _)))

end Erdos361.A15
