module

public import Erdos361.UpperBound.Outer.LowBands.Band5DonorFloors
public import Erdos361.UpperBound.Outer.LowBands.Band5DonorMass
import Erdos361.UpperBound.Outer.LowBands.Band5LateDonor
import Erdos361.UpperBound.Outer.LowBands.Band5ThreeDonor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Closing the band-five donor scales in the profile -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real real_top)
open Certificates.BandsCoupled (real_divNat real_nsmul)

private theorem band5_donorFloor_profile_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hbig : 1 / 42 < P (4 / 21)) {c : Band5DonorFloor} (hc : c ∈ band5DonorFloors)
    (ha : real c.cell.lo ≤ a) (ha' : a ≤ real c.cell.hi) :
    P (4 / 21 - (c.cell.rows - 1 : ℕ) * a) < real c.floor := by
  simp only [band5DonorFloors, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [real, NQ.val, NQ.den] at ha ha' ⊢
  · exact band5_threeDonor_lt hP hn ha ha'
  · exact band5_threeDonor_second_lt hP hn ha ha'
  · exact band5_twoDonor_first_lt hP hn ha ha'
  · exact band5_middleDonor_lt hP hn ha ha'
  · exact lt_of_not_ge fun hv => hbig.not_ge (band5_lateDonor_first_le hP ha ha' hv)
  · exact lt_of_not_ge fun hv => hbig.not_ge (band5_lateDonor_second_le hP ha ha' hv)

/-- Under an excess at the join, the terminal mass stays below every applicable physical donor
floor. Thus an excessive row sum cannot occur on any of these intervals. -/
theorem band5_eventually_below_donorFloors {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (hbig : 1 / 42 < P (4 / 21)) :
    ∀ᶠ n : ℕ in U, ∀ c ∈ band5DonorFloors,
      real c.cell.lo < (leastPositive (S n) : ℝ) / n →
      (leastPositive (S n) : ℝ) / n ≤ real c.cell.hi → ∀ D : ℕ,
      correctedBandRowMass (S n) 5 n (leastPositive (S n)) ⌊bandJoin 5 * n⌋₊ D
        (c.cell.rows - 1) < real c.floor := by
  let x (n : ℕ) := leastPositive (S n)
  let A (n : ℕ) := (x n : ℝ) / n
  let Q (n : ℕ) (c : Band5DonorFloor) := real c.cell.lo < A n → A n ≤ real c.cell.hi →
    ∀ D : ℕ, correctedBandRowMass (S n) 5 n (x n) ⌊bandJoin 5 * n⌋₊ D
      (c.cell.rows - 1) < real c.floor
  change ∀ᶠ n : ℕ in U, ∀ c ∈ band5DonorFloors, Q n c
  have hsingle (c : Band5DonorFloor) (hc : c ∈ band5DonorFloors) :
      ∀ᶠ n : ℕ in U, Q n c := by
    rcases lt_or_ge a (real c.cell.lo) with ha | ha
    · filter_upwards [hP.scale.eventually (gt_mem_nhds ha)] with n hscale hlo _ _
      exact False.elim (hlo.not_gt hscale)
    rcases le_or_gt a (real c.cell.hi) with ha' | ha'
    swap
    · filter_upwards [hP.scale.eventually (lt_mem_nhds ha')] with n hscale _ hhi _
      exact False.elim (hhi.not_gt hscale)
    have hcheck := List.all_eq_true.mp band5DonorFloors_checked c hc
    simp only [Bool.and_eq_true] at hcheck
    have hs := hcheck.1
    simp only [Band5TerminalCell.check, Bool.and_eq_true, Nat.blt_eq] at hs
    obtain ⟨⟨⟨hrows, _⟩, hlo⟩, hhi⟩ := hs
    have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
    have hlow := le_real hlo
    rw [real_divNat, real_top, hjoin] at hlow
    have ha₀ : 0 < a := ((div_pos (by norm_num) (by positivity)).trans_le hlow).trans_le ha
    have hhigh := le_real hhi
    rw [real_nsmul, real_top, hjoin] at hhigh
    have hwide : ((c.cell.rows - 1 : ℕ) : ℝ) * a < 4 / 21 := by
      have hm : ((c.cell.rows - 1 : ℕ) : ℝ) < c.cell.rows := by
        exact_mod_cast (show c.cell.rows - 1 < c.cell.rows by omega)
      exact (mul_lt_mul_of_pos_right hm ha₀).trans_le
        ((mul_le_mul_of_nonneg_left ha' (by positivity)).trans hhigh)
    have hprofile := band5_donorFloor_profile_lt hP hn hbig hc ha ha'
    have hmass := band5_donorMass_eventually_lt hP hx hwide hprofile
    filter_upwards [hmass, hx, hP.le_atTop (eventually_gt_atTop 0)] with n hmass hx₀ hn₀ hlo' hhi' D
    have hAn : 0 < A n := div_pos (by exact_mod_cast hx₀) (by exact_mod_cast hn₀)
    have hfloor := band5Terminal_floor hcheck.1 hAn hlo' hhi'
    exact hmass (hfloor.trans (by omega)) D
  have hall (cs : List Band5DonorFloor) (hcs : cs ⊆ band5DonorFloors) :
      ∀ᶠ n : ℕ in U, ∀ c ∈ cs, Q n c := by
    induction cs with
    | nil => exact Eventually.of_forall fun n c h => False.elim (List.not_mem_nil h)
    | cons c cs ih =>
      filter_upwards [hsingle c (hcs List.mem_cons_self), ih (fun d hd => hcs (List.mem_cons_of_mem _ hd))]
        with n h₁ h₂ d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h₁
      · exact h₂ d hd
  exact hall band5DonorFloors (fun _ h => h)

end Erdos361
