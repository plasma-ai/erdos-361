module

public import Erdos361.UpperBound.Rows.Row16.R40DonorGates
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Reciprocal.LevGrowth
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical donors below trimmed cutoffs in the R40 cells -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row16

private theorem donor_no_hit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a L R : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    {d h : ℕ} (hd : 0 < d) (hd60 : d ∣ 60) (hdh : d ∣ h)
    {r : ZMod d} {L₀ : ℕ → ℕ} {R₀ : ℕ → ℝ}
    (hL : Tendsto (fun n => (L₀ n : ℝ) / n) U (𝓝 L))
    (hR : Tendsto (fun n => R₀ n / n) U (𝓝 R))
    (hm : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = h * r → L₀ n ≤ z → (z : ℝ) ≤ R₀ n → z ∈ S n)
    (hleft : L < 1) (hcase : 1 < R ∨ (d : ℝ) * a < R - L) : False := by
  have hclass : ∀ᶠ n : ℕ in U, (n : ZMod d) = h * r := by
    filter_upwards [hS] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd60.trans hn.1),
      (ZMod.natCast_eq_zero_iff h d).mpr hdh, zero_mul]
  have hitt : ∀ᶠ n in U, n ∈ S n := by
    rcases hcase with hright | hwidth
    · exact Shared.strictStraddle U S d (fun n => (L₀ n : ℝ)) R₀ L R hP.le_atTop hL hR
        hleft hright (by
          filter_upwards [hm, hclass] with n hm hc
          intro z hzlo hzhi hz
          exact hm z (hz.trans hc) (by exact_mod_cast hzlo) hzhi)
    · let y (n : ℕ) := d * leastPositive (S n)
      have hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 ((d : ℝ) * a)) := by
        simpa only [y, Nat.cast_mul, mul_div_assoc] using hP.scale.const_mul (d : ℝ)
      have hL' := hL.eventually (gt_mem_nhds hleft)
      have hW := hy.eventually_lt (hR.sub hL) hwidth
      filter_upwards [hS, hm, hclass, hL', hW, hP.le_atTop (eventually_gt_atTop 0)]
        with n hn hm hc hl hw hn₀
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
      have hy₀ : 0 < y n := Nat.mul_pos hd hn.2
      have hyt : y n ∈ S n := by
        simpa only [y, Nat.nsmul_eq_mul] using (S n).nsmul_mem (Row2.leastPositive_mem hn.2) d
      have hLn : L₀ n ≤ n := by
        have h := (div_lt_iff₀ hnR).mp hl
        rw [one_mul] at h
        exact_mod_cast h.le
      have hWn : (y n : ℝ) < R₀ n - L₀ n := by
        rw [← sub_div, div_lt_div_iff_of_pos_right hnR] at hw
        exact hw
      let z := L₀ n + (n - L₀ n) % y n
      let q := (n - L₀ n) / y n
      have hzn : z + y n * q = n := by
        have h := Nat.mod_add_div (n - L₀ n) (y n)
        dsimp [z, q]
        omega
      have hmod : (z : ZMod d) = n := by
        calc
          _ = (z : ZMod d) + (y n : ZMod d) * (q : ZMod d) := by
            rw [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _ : d ∣ y n), zero_mul, add_zero]
          _ = n := by rw [← Nat.cast_mul, ← Nat.cast_add, hzn]
      have hzL : L₀ n ≤ z := Nat.le_add_right _ _
      have hzR : (z : ℝ) ≤ R₀ n := by
        have hm : ((n - L₀ n) % y n : ℝ) < y n := by
          exact_mod_cast Nat.mod_lt (n - L₀ n) hy₀
        dsimp only [z]
        push_cast
        linarith only [hm, hWn]
      have hz := hm z (hmod.trans hc) hzL hzR
      have hpad : z + y n * q ∈ S n := (S n).add_mem hz
        (by simpa [smul_eq_mul, Nat.mul_comm] using (S n).nsmul_mem hyt q)
      rwa [hzn] at hpad
  obtain ⟨n, hn, hy⟩ := (hP.omits.and hitt).exists
  exact hn hy

/-- The R40 donor bridge for moving integer cutoffs. The donor consists of the
positive members between the retained cutoff and the trimmed upper cutoff.
With the retained-left formula the lower cutoff must be zero, so the donor
contains the actual least positive element. -/
theorem r40_donor_bound_atCutoffs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a p b z : ℝ} {retain : Bool} {A B : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hA : Tendsto (fun n => (A n : ℝ) / n) U (𝓝 p))
    (hB : Tendsto (fun n => (B n : ℝ) / n) U (𝓝 b)) (hAB : ∀ᶠ n in U, A n ≤ B n)
    (hkeep : retain = true → ∀ᶠ n in U, A n = 0)
    (gates : R40DonorGates retain a (if retain then a else p) b z) :
    P b - P p ≤ z := by
  classical
  by_contra! hz
  let m := P b - P p
  let X (n : ℕ) := (Finset.Ioc (A n) (B n)).filter (· ∈ S n)
  let lo (n : ℕ) := if hn : (X n).Nonempty then (X n).min' hn else 0
  let hi (n : ℕ) := (X n).sup id
  have hm₀ : 0 < m := gates.1.trans hz
  have hcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 m) := by
    apply ((Shared.profileAlongCutoffs U S P hP.toIsProfile B b hB).sub
      (Shared.profileAlongCutoffs U S P hP.toIsProfile A p hA)).congr'
    filter_upwards [hAB] with n hn
    rw [Shared.semigroupPrefixCard_eq_add (S n) hn, Nat.cast_add, add_div]
    dsimp [X]
    ring
  have hne : ∀ᶠ n in U, (X n).Nonempty := by
    filter_upwards [hcard.eventually (lt_mem_nhds hm₀)] with n hn
    by_contra! h
    rw [h] at hn
    simp at hn
  have hblock : ∀ᶠ n in U, lo n ∈ X n ∧ hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n) := by
    filter_upwards [hne] with n hn
    have hlo : lo n = (X n).min' hn := dite_eq_left hn
    refine ⟨?_, ?_, ?_⟩
    · rw [hlo]
      exact Finset.min'_mem _ _
    · simpa [hi] using Finset.sup_mem_of_nonempty (f := id) hn
    · intro u hu
      exact Finset.mem_Icc.mpr ⟨by rw [hlo]; exact Finset.min'_le _ _ hu, Finset.le_sup (f := id) hu⟩
  have hcap : ∀ᶠ n in U, (B n : ℝ) / n ≤ b + 1 :=
    (hB.eventually (gt_mem_nhds (by linarith : b < b + 1))).mono fun _ hn => hn.le
  have hfBound : ∀ᶠ n in U, (lo n : ℝ) / n ∈ Set.Icc 0 (b + 1) := by
    filter_upwards [hblock, hcap] with n hn hc
    have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn.1).1).2
    exact ⟨by positivity, (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)).trans hc⟩
  have hwBound : ∀ᶠ n in U, ((hi n - lo n : ℕ) : ℝ) / n ∈ Set.Icc 0 (b + 1) := by
    filter_upwards [hblock, hcap] with n hn hc
    have hle := (Nat.sub_le (hi n) (lo n)).trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn.2.1).1).2
    exact ⟨by positivity, (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)).trans hc⟩
  obtain ⟨f, _, _, hf⟩ := Shared.boundedTendsto U (fun n => (lo n : ℝ) / n) 0 (b + 1) hfBound
  obtain ⟨w, _, _, hw⟩ := Shared.boundedTendsto U (fun n => ((hi n - lo n : ℕ) : ℝ) / n) 0 (b + 1) hwBound
  have hfb : f + w ≤ b := by
    apply le_of_tendsto_of_tendsto (hf.add hw) hB
    filter_upwards [hblock] with n hn
    have hlohi := (Finset.mem_Icc.mp (hn.2.2 hn.1)).2
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hlohi]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn.2.1).1).2) (by positivity)
  have hpf : p ≤ f := by
    apply le_of_tendsto_of_tendsto hA hf
    filter_upwards [hblock] with n hn
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn.1).1).1.le) (by positivity)
  have hfa (h : retain = true) : f = a := by
    apply tendsto_nhds_unique hf
    apply hP.scale.congr'
    filter_upwards [hblock, hkeep h, hS, hne] with n hn ha hx hne
    obtain ⟨hI, hSlo⟩ := Finset.mem_filter.mp hn.1
    have hle : leastPositive (S n) ≤ lo n :=
      Nat.sInf_le ⟨(Nat.zero_le (A n)).trans_lt (Finset.mem_Ioc.mp hI).1, hSlo⟩
    have hxX : leastPositive (S n) ∈ X n := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨by rw [ha]; exact hx.2, hle.trans (Finset.mem_Ioc.mp hI).2⟩, Row2.leastPositive_mem hx.2⟩
    have hlo : lo n = (X n).min' hne := dite_eq_left hne
    have hrev : lo n ≤ leastPositive (S n) := by rw [hlo]; exact Finset.min'_le _ _ hxX
    rw [le_antisymm hrev hle]
  have hvf : (if retain then a else p) ≤ f := by
    cases h : retain
    · simpa only [Bool.false_eq_true, ite_false] using hpf
    · exact (hfa h).ge
  have hkeep' (h : retain = true) : f = (if retain then a else p) := by rw [h]; exact hfa h
  obtain ⟨d, k, r, hd, hk, hdW, hkW, _, hspan, hspan', hmem, hlim⟩ :=
    Shared.levLimitingBlock U X lo hi m f w hP.le_atTop hblock hcard hm₀ hf hw
  have hd₅ : d ≤ 5 := by
    have hdk : (d : ℝ) ≤ (5 : ℝ) ∨ (6 : ℝ) ≤ d := by
      rcases le_or_gt d 5 with h | h
      · exact Or.inl (Nat.cast_le.mpr h)
      · exact Or.inr (Nat.cast_le.mpr (show 6 ≤ d by omega))
    rcases hdk with h | h
    · exact_mod_cast h
    · have hD := (le_div_iff₀ hm₀).mp hdW
      have hM := mul_le_mul_of_nonneg_right h hm₀.le
      linarith only [hD, hM, gates.2.1, hvf, hfb, hz]
  have hd60 : d ∣ 60 := by interval_cases d <;> decide
  obtain ⟨h, hh, hdiv, hl, hr⟩ :=
    r40_donor_interval gates hz.le hvf hfb hkeep' (by omega) (by omega) hspan hspan'
  let g (n : ℕ) := levEndpoint ((hi n - lo n) / d) (X n).card
  let L₀ (n : ℕ) := h * lo n + d * g n
  let R₀ (n : ℕ) : ℝ := (h * hi n : ℕ) - (d * g n : ℕ)
  have hL : Tendsto (fun n => (L₀ n : ℝ) / n) U (𝓝 (r40LevLeft f w m d k h)) := (hlim h).1
  have hR : Tendsto (fun n => R₀ n / n) U (𝓝 (r40LevRight f w m d k h)) := by
    simpa only [R₀, sub_div, r40LevRight] using (hlim h).2
  have hin : ∀ᶠ n : ℕ in U, ∀ u : ℕ, (u : ZMod d) = h * r → L₀ n ≤ u → (u : ℝ) ≤ R₀ n → u ∈ S n := by
    filter_upwards [hmem h hh] with n hn
    intro u hr huL huR
    have hu : u + d * g n ≤ h * hi n := by
      have h : (u : ℝ) + (d * g n : ℕ) ≤ (h * hi n : ℕ) := by dsimp [R₀] at huR; linarith only [huR]
      exact_mod_cast h
    obtain ⟨xs, _, hxs, rfl⟩ := Reciprocal.mem_repeatedSumset.mp (hn u hr huL hu)
    exact (S n).list_sum_mem fun x hx => (Finset.mem_filter.mp (hxs x hx)).2
  exact donor_no_hit hP hS (by omega) hd60 hdiv hL hR hin hl hr

/-- The R40 donor bridge for fixed real cutoffs, with equality allowed at the
window and donor endpoints. -/
theorem r40_donor_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a p b z : ℝ} {retain : Bool}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hp : 0 ≤ p) (hpb : p ≤ b) (hkeep : retain = true → p = 0)
    (gates : R40DonorGates retain a (if retain then a else p) b z) :
    P b - P p ≤ z := by
  apply r40_donor_bound_atCutoffs hP hS
    (A := fun n => ⌊p * n⌋₊) (B := fun n => ⌊b * n⌋₊)
    (Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hp)))
    (Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (hp.trans hpb))))
    (Eventually.of_forall fun _ => Nat.floor_le_floor (mul_le_mul_of_nonneg_right hpb (by positivity)))
    _ gates
  intro h
  exact Eventually.of_forall fun _ => by simp [hkeep h]

end Erdos361.Row16
