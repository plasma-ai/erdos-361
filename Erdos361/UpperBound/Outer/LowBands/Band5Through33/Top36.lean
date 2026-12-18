module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Sound
public import Erdos361.UpperBound.Outer.LowBands.Quotient
public import Erdos361.UpperBound.Shared.Profile

import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Outer.LowBands.Packing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

import Erdos361.UpperBound.Shared.Triples

/-! # Direct Band 5 bound for the actual fivefold top order 36 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense

open Erdos361

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check36_12 : Band5Top.check 36 12 (List.range' 1 35) = true := by
  decide +kernel

private theorem target36_unique : ∀ b ∈ List.range 36, b ∣ 36 → 12 ∣ b → b = 12 := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
theorem band5_top36Cap {b : ℕ} (hbd : b ∣ 36) (hbl : b < 36) (hg : 12 ∣ b) :
    TopCap 36 b 5 (4 / 21) (1 / 42) := by
  have hb := target36_unique b (List.mem_range.mpr hbl) hbd hg
  subst b
  intro A hA hmiss μ hrows
  exact (Band5Top.topCap_of_check (by norm_num) check36_12 hA hmiss hrows).resolve_right (by norm_num)

end Erdos361.Certificates.LowBandsDense

namespace Erdos361

open Filter Certificates.LowBandsDense

theorem band5_top36_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hrow : ∀ᶠ n : ℕ in U, 36 ∣ leastPositive (S n) ∧ ¬ 36 ∣ n ∧
      Support 36 5 (rowResidues (S n) 36 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 36 ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod 36)) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 36 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 36
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 36
  obtain ⟨n, hn, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile hP (by norm_num : 0 < 36) ht ha (hrow.mono fun _ h => h.1) hL hA
    (hb.mono fun _ h => h.trans hbn.symm)
  have hsum := sum_le_of_topCap (fun c hcd hcl hgc => band5_top36Cap hcd hcl
    (hgc 12 (by decide) ((by decide : 12 ∣ 420).trans hn))) hdn hS hmiss hrows
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  exact le_of_mul_le_mul_left hsum (by positivity)

end Erdos361
