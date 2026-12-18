module

public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band5Top.Sound
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Band 5 direct top comparison at order 29 -/

@[expose] public section

namespace Erdos361

open Filter Certificates.LowBandsDense

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check29_1_part0 : Band5Top.check 29 1 (List.range' 1 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check29_1_part1 : Band5Top.check 29 1 (List.range' 7 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check29_1_part2 : Band5Top.check 29 1 (List.range' 13 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check29_1_part3 : Band5Top.check 29 1 (List.range' 19 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check29_1_part4 : Band5Top.check 29 1 (List.range' 25 4) = true := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
private theorem check29_1 :
    Band5Top.check 29 1 (List.range' 1 (29 - 1)) = true := by
  exact Band5Top.check_range_append
    (Band5Top.check_range_append check29_1_part0 check29_1_part1)
    (Band5Top.check_range_append check29_1_part2
      (Band5Top.check_range_append check29_1_part3 check29_1_part4))

attribute [local irreducible] Band5Top.check in
private theorem band5_top29Cap (b : ℕ) (hb : b ∣ 29) (hbl : b < 29) :
    TopCap 29 b 5 (4 / 21) (1 / 42) := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 29)).mp hb with rfl | rfl
  · intro A hA hmiss μ hrows
    exact (Band5Top.topCap_of_check (by decide) check29_1 hA hmiss hrows).resolve_right
      (by norm_num)
  · exact (lt_irrefl _ hbl).elim

/-- An aperiodic top quotient of order 29 bounds the Band 5 join profile. -/
theorem band5_top29_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21)
    (hrow : ∀ᶠ n : ℕ in U, 29 ∣ leastPositive (S n) ∧ ¬ 29 ∣ n ∧
      Support 29 5 (rowResidues (S n) 29 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 29 ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod 29)) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 29 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 29
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 29
  obtain ⟨n, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hrow.and (hA.and hb)).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile hP (by decide : 0 < 29) ht ha (hrow.mono fun _ h => h.1)
    hL hA (hb.mono fun _ h => h.trans hbn.symm)
  have hsum := sum_le_of_topCap (fun c hcd hcl _ => band5_top29Cap c hcd hcl) hdn hS hmiss hrows
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  exact le_of_mul_le_mul_left hsum (by positivity)

end Erdos361
