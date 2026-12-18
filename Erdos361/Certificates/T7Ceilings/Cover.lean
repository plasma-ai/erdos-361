module

public import Erdos361.Certificates.T7Ceilings.Rows
import Erdos361.Certificates.T7Ceilings.Sound
import Erdos361.Certificates.T7Ceilings.Supports8
import Erdos361.Certificates.T7Ceilings.Supports9
import Erdos361.Certificates.T7Ceilings.Supports11
import Erdos361.Certificates.T7Ceilings.Supports13
import Mathlib.Tactic.NormNum

/-!
# The zero-label ceilings at 23/60

`ceilings_bound`: at the indices `e = 8, 9, 11, 13`, with targets `4, 3, 10, 12` and ceilings
`7/20, 7/20, 7/30, 2/15`, nonnegative label masses that satisfy the rows `CeilingRows` have total
at most `e/12`. The modules `Supports8` to `Supports13` list
every support of each index with its dual certificate or rejecting word, and `bound_of_index`
applies them.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Ceilings

/-- **The zero-label ceilings at `23/60`.** At the indices `8, 9, 11, 13`, with targets
`4, 3, 10, 12` and ceilings `7/20, 7/20, 7/30, 2/15`, nonnegative masses that satisfy the rows
`CeilingRows` have `∑ μ ≤ e/12`. -/
theorem ceilings_bound {e b : ℕ} [NeZero e] {c : ℝ}
    (hebc : e = 8 ∧ b = 4 ∧ c = 7 / 20 ∨ e = 9 ∧ b = 3 ∧ c = 7 / 20 ∨
      e = 11 ∧ b = 10 ∧ c = 7 / 30 ∨ e = 13 ∧ b = 12 ∧ c = 2 / 15)
    {μ : ZMod e → ℝ} (hμ : ∀ r, 0 ≤ μ r) (hrows : CeilingRows e b c μ) : ∑ r, μ r ≤ e / 12 := by
  rcases hebc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact bound_of_index (cn := 42) supports8_ok hμ
      (by rwa [show ((42 : ℕ) : ℝ) / 120 = 7 / 20 by norm_num])
  · exact bound_of_index (cn := 42) supports9_ok hμ
      (by rwa [show ((42 : ℕ) : ℝ) / 120 = 7 / 20 by norm_num])
  · exact bound_of_index (cn := 28) supports11_ok hμ
      (by rwa [show ((28 : ℕ) : ℝ) / 120 = 7 / 30 by norm_num])
  · exact bound_of_index (cn := 16) supports13_ok hμ
      (by rwa [show ((16 : ℕ) : ℝ) / 120 = 2 / 15 by norm_num])

/-- Check the costs of the existing supports at a different packing bound. -/
private def packingOK (e c packing : ℕ) (branches : List Branch) : Bool :=
  branches.all fun branch =>
    match branch with
    | .dual _ scale rows => Nat.ble (Kernel.cost c rows packing) (Nat.mul 10 (Nat.mul e scale))
    | .reject _ _ => true

/-- The support, rows and loads of a checked index are independent of the packing bound. -/
private theorem indexOK_of_packing {e b c packing : ℕ} {branches : List Branch}
    (hok : indexOK e b c branches = true) (hp : packingOK e c packing branches = true) :
    indexOK e b c branches packing = true := by
  simp only [indexOK, Bool.and_eq_true, List.all_eq_true] at hok ⊢
  refine ⟨hok.1, fun branch hbr => ?_⟩
  have hbase := hok.2 branch hbr
  unfold packingOK at hp
  have hcost := List.all_eq_true.mp hp branch hbr
  cases branch with
  | reject => exact hbase
  | dual =>
    simp only [branchOK, Bool.and_eq_true] at hbase ⊢
    exact ⟨hbase.1, hcost⟩

/-- The duals at orders eight, nine and thirteen pass with the packing bound `23/60`,
using no positive lower bound on the least scale. -/
theorem smallCeilings_bound {e b : ℕ} [NeZero e] {c : ℝ}
    (hebc : e = 8 ∧ b = 4 ∧ c = 7 / 20 ∨ e = 9 ∧ b = 3 ∧ c = 7 / 20 ∨
      e = 13 ∧ b = 12 ∧ c = 2 / 15)
    {μ : ZMod e → ℝ} (hμ : ∀ r, 0 ≤ μ r) (hrows : CeilingRows e b c μ (46 / 120)) :
    ∑ r, μ r ≤ e / 12 := by
  rcases hebc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hok := indexOK_of_packing supports8_ok
      (show packingOK 8 42 46 supports8 = true by decide +kernel)
    exact bound_of_index hok hμ (by rwa [show ((42 : ℕ) : ℝ) / 120 = 7 / 20 by norm_num])
  · have hok := indexOK_of_packing supports9_ok
      (show packingOK 9 42 46 supports9 = true by decide +kernel)
    exact bound_of_index hok hμ (by rwa [show ((42 : ℕ) : ℝ) / 120 = 7 / 20 by norm_num])
  · have hok := indexOK_of_packing supports13_ok
      (show packingOK 13 16 46 supports13 = true by decide +kernel)
    exact bound_of_index hok hμ (by rwa [show ((16 : ℕ) : ℝ) / 120 = 2 / 15 by norm_num])

end Erdos361.Certificates.T7Ceilings
