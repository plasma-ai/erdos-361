module

public import Erdos361.Certificates.T6HighShell.First

/-! # The affine donor checks in the second high strip -/

@[expose] public section

namespace Erdos361.Certificates.T6HighShell

/-- The closed shell constraints on maximum, minimum scale, and donor mass. -/
def secondShellRows (d k : ℕ) : List (Bound 3) :=
  [⟨![0, 1, 0], 1223 / 23100⟩,
    ⟨![0, -1, 0], -(1 / 20)⟩,
    ⟨![1, 4, 0], 921 / 3080⟩,
    ⟨![-1, 1, (d : ℚ) * k], 0⟩, ⟨![1, -1, -(d * ((k : ℚ) + 1))], 0⟩,
    ⟨![0, -(11 / 12), -1], -(3 / 56)⟩]

private def secondShellTypeOK (d k : ℕ) : Bool :=
  let s := d
  let first := firstArity s k
  let base := secondShellRows d k
  infeasible (leftRow d k first :: base) &&
    (List.range' first (20 + 1 - first)).all fun h =>
      if h % s = 0 then infeasible (rightRow d k h :: leftRow d k (h + s) :: base)
      else true

private def secondShellOK : Bool :=
  (List.range' 1 6).all fun d => (List.range' 1 (6 / d)).all (secondShellTypeOK d)

/-- A representative ordinary seam in the second donor strip. -/
theorem secondShell_sample :
    infeasible (rightRow 1 1 18 :: leftRow 1 1 19 :: secondShellRows 1 1) = true := by decide +kernel

private theorem checked : secondShellOK = true := by decide +kernel

private theorem secondShell_type_checked {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hdk : d * k ≤ 6) : secondShellTypeOK d k = true := by
  have hcheck := checked
  have hD := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hd' : d ∈ List.range' 1 6 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hK : k ≤ 6 / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm] using hdk)
  have hk' : k ∈ List.range' 1 (6 / d) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp hcheck d hd') k hk'

/-- The initial interval cannot lie entirely above the target. -/
theorem secondShell_left {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 6) :
    infeasible (leftRow d k (firstArity d k) :: secondShellRows d k) = true :=
  (Bool.and_eq_true_iff.mp (secondShell_type_checked hd hk hdk)).1

/-- Two consecutive compatible donor arities cannot enclose the omitted target. -/
theorem secondShell_seam {d k h : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 6)
    (hh : firstArity d k ≤ h) (hh' : h ≤ 20)
    (hdvd : d ∣ h) :
    infeasible (rightRow d k h :: leftRow d k (h + d) :: secondShellRows d k) = true := by
  have hm : h ∈ List.range' (firstArity d k)
      (20 + 1 - firstArity d k) :=
    List.mem_range'_1.mpr ⟨hh, by omega⟩
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (secondShell_type_checked hd hk hdk)).2 h hm
  simpa only [Nat.mod_eq_zero_of_dvd hdvd, ite_true] using h

end Erdos361.Certificates.T6HighShell
