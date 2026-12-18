module

public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band5Top.Sound
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Band 5 direct top comparison at order 32 -/

@[expose] public section

namespace Erdos361

open Filter Certificates.LowBandsDense

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_4_part0 : Band5Top.check 32 4 (List.range' 1 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_4_part1 : Band5Top.check 32 4 (List.range' 7 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_4_part2 : Band5Top.check 32 4 (List.range' 13 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_4_part3 : Band5Top.check 32 4 (List.range' 19 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_4_part4 : Band5Top.check 32 4 (List.range' 25 7) = true := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
private theorem check32_4 :
    Band5Top.check 32 4 (List.range' 1 (32 - 1)) = true := by
  exact Band5Top.check_range_append
    (Band5Top.check_range_append check32_4_part0 check32_4_part1)
    (Band5Top.check_range_append check32_4_part2
      (Band5Top.check_range_append check32_4_part3 check32_4_part4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_8_part0 : Band5Top.check 32 8 (List.range' 1 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_8_part1 : Band5Top.check 32 8 (List.range' 7 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_8_part2 : Band5Top.check 32 8 (List.range' 13 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_8_part3 : Band5Top.check 32 8 (List.range' 19 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_8_part4 : Band5Top.check 32 8 (List.range' 25 7) = true := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
private theorem check32_8 :
    Band5Top.check 32 8 (List.range' 1 (32 - 1)) = true := by
  exact Band5Top.check_range_append
    (Band5Top.check_range_append check32_8_part0 check32_8_part1)
    (Band5Top.check_range_append check32_8_part2
      (Band5Top.check_range_append check32_8_part3 check32_8_part4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_16_part0 : Band5Top.check 32 16 (List.range' 1 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_16_part1 : Band5Top.check 32 16 (List.range' 7 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_16_part2 : Band5Top.check 32 16 (List.range' 13 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_16_part3 : Band5Top.check 32 16 (List.range' 19 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check32_16_part4 : Band5Top.check 32 16 (List.range' 25 7) = true := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
private theorem check32_16 :
    Band5Top.check 32 16 (List.range' 1 (32 - 1)) = true := by
  exact Band5Top.check_range_append
    (Band5Top.check_range_append check32_16_part0 check32_16_part1)
    (Band5Top.check_range_append check32_16_part2
      (Band5Top.check_range_append check32_16_part3 check32_16_part4))

private theorem order32_target : ∀ c : Fin 32, c.val ∣ 32 → 4 ∣ c.val →
    c.val = 4 ∨ c.val = 8 ∨ c.val = 16 := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
private theorem band5_top32Cap (b : ℕ) (hb : b ∣ 32) (hbl : b < 32) (hb₄ : 4 ∣ b) :
    TopCap 32 b 5 (4 / 21) (1 / 42) := by
  have htarget := order32_target ⟨b, hbl⟩ hb hb₄
  have hcheck : Band5Top.check 32 b (List.range' 1 (32 - 1)) = true := by
    rcases htarget with rfl | rfl | rfl
    · exact check32_4
    · exact check32_8
    · exact check32_16
  intro A hA hmiss μ hrows
  exact (Band5Top.topCap_of_check (by decide) hcheck hA hmiss hrows).resolve_right (by norm_num)

/-- An aperiodic top quotient of order 32 bounds the Band 5 join profile. -/
theorem band5_top32_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21) (hn : ∀ᶠ n in U, 420 ∣ n)
    (hrow : ∀ᶠ n : ℕ in U, 32 ∣ leastPositive (S n) ∧ ¬ 32 ∣ n ∧
      Support 32 5 (rowResidues (S n) 32 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 32 ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod 32)) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 32 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 32
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 32
  obtain ⟨n, hn, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile hP (by decide : 0 < 32) ht ha (hrow.mono fun _ h => h.1)
    hL hA (hb.mono fun _ h => h.trans hbn.symm)
  have hsum := sum_le_of_topCap (fun c hcd hcl hgc => band5_top32Cap c hcd hcl
    (hgc 4 (by decide) ((by decide : 4 ∣ 420).trans hn))) hdn hS hmiss hrows
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  exact le_of_mul_le_mul_left hsum (by positivity)

end Erdos361
