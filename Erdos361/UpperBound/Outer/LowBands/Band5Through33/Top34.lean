module

public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band5Top.Sound
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The direct band-five top cap at order 34 -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check34_first : Band5Top.check 34 2 (List.range' 1 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check34_second : Band5Top.check 34 2 (List.range' 5 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check34_third : Band5Top.check 34 2 (List.range' 7 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check34_fourth : Band5Top.check 34 2 (List.range' 12 22) = true := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
private theorem check34_2 : Band5Top.check 34 2 (List.range' 1 (34 - 1)) = true := by
  exact Band5Top.check_range_append
    (Band5Top.check_range_append check34_first check34_second)
    (Band5Top.check_range_append check34_third check34_fourth)

private theorem order34_target : ∀ c : Fin 34, c.val ∣ 34 → 2 ∣ c.val → c.val = 2 := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
private theorem band5_top34Cap {b : ℕ} (hbd : b ∣ 34) (hbl : b < 34) (hb₂ : 2 ∣ b) :
    TopCap 34 b 5 (4 / 21) (1 / 42) := by
  have hb : b = 2 := order34_target ⟨b, hbl⟩ hbd hb₂
  subst b
  intro A hA hmiss μ hrows
  exact (Band5Top.topCap_of_check (by decide) check34_2 hA hmiss hrows).resolve_right (by norm_num)

/-- A missing order-34 top quotient forces the band-five join bound. -/
theorem band5_top34_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21) (hn : ∀ᶠ n in U, 420 ∣ n)
    (hrow : ∀ᶠ n : ℕ in U, 34 ∣ leastPositive (S n) ∧ ¬ 34 ∣ n ∧
      Support 34 5 (rowResidues (S n) 34 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 34 ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod 34)) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 34 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 34
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 34
  obtain ⟨n, hn, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile hP (by decide : 0 < (34 : ℕ)) ht ha
    (hrow.mono fun _ h => h.1) hL hA (hb.mono fun _ h => h.trans hbn.symm)
  have hsum := sum_le_of_topCap (fun _ hcd hcl hgc => band5_top34Cap hcd hcl
    (hgc 2 (by decide) ((by decide : 2 ∣ 420).trans hn))) hdn hS hmiss hrows
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  exact le_of_mul_le_mul_left hsum (by positivity)

end Erdos361
