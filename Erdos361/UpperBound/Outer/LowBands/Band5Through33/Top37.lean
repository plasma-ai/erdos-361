module

public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band5Top.Sound
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Band 5 direct top comparison at order 37 -/

@[expose] public section

namespace Erdos361

open Filter Certificates.LowBandsDense

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem band5Top37_check0 : Band5Top.check 37 1 (List.range' 1 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem band5Top37_check1 : Band5Top.check 37 1 (List.range' 7 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem band5Top37_check2 : Band5Top.check 37 1 (List.range' 13 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem band5Top37_check3 : Band5Top.check 37 1 (List.range' 19 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem band5Top37_check4 : Band5Top.check 37 1 (List.range' 25 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem band5Top37_check5 : Band5Top.check 37 1 (List.range' 31 6) = true := by
  decide +kernel

private theorem band5Top37_checked : Band5Top.check 37 1 (List.range' 1 36) = true := by
  have h01 : Band5Top.check 37 1 (List.range' 1 12) = true :=
    Band5Top.check_range_append band5Top37_check0 band5Top37_check1
  have h23 : Band5Top.check 37 1 (List.range' 13 12) = true :=
    Band5Top.check_range_append band5Top37_check2 band5Top37_check3
  have h45 : Band5Top.check 37 1 (List.range' 25 12) = true :=
    Band5Top.check_range_append band5Top37_check4 band5Top37_check5
  have h03 : Band5Top.check 37 1 (List.range' 1 24) = true :=
    Band5Top.check_range_append h01 h23
  exact Band5Top.check_range_append h03 h45

private theorem band5Top37_cap (b : ℕ) (hb : b ∣ 37) (hbl : b < 37) :
    TopCap 37 b 5 (4 / 21) (1 / 42) := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 37)).mp hb with rfl | rfl
  · intro A hA hmiss μ hrows
    exact (Band5Top.topCap_of_check (by decide) band5Top37_checked hA hmiss hrows).resolve_right
      (by norm_num)
  · exact (lt_irrefl _ hbl).elim

/-- An aperiodic top quotient of order 37 bounds the Band 5 join profile. -/
theorem band5_top_thirtyseven_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21)
    (hrow : ∀ᶠ n : ℕ in U, 37 ∣ leastPositive (S n) ∧ ¬ 37 ∣ n ∧
      Support 37 5 (rowResidues (S n) 37 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 37 ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod 37)) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 37 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 37
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 37
  obtain ⟨n, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hrow.and (hA.and hb)).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile hP (by decide : 0 < 37) ht ha (hrow.mono fun _ h => h.1)
    hL hA (hb.mono fun _ h => h.trans hbn.symm)
  have hsum := sum_le_of_topCap (fun c hcd hcl _ => band5Top37_cap c hcd hcl) hdn hS hmiss hrows
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  exact le_of_mul_le_mul_left hsum (by positivity)

end Erdos361
