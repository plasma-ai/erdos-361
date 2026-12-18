module

public import Erdos361.Certificates.T6HighShell.Trim

/-! # Translate-compatible arities in the diverging high growth case -/

@[expose] public section

namespace Erdos361.Certificates.T6HighShell

/-- The closed constraints on the donor maximum, minimum scale and mass. -/
def thirdShellRows (d k : ℕ) : List (Bound 3) :=
  [⟨![0, 1, 0], 921 / 15400⟩, ⟨![0, -1, 0], -(1223 / 23100)⟩,
    ⟨![1, 4, 0], 921 / 3080⟩,
    ⟨![-1, 1, (d : ℚ) * k], 0⟩, ⟨![1, -1, -(d * ((k : ℚ) + 1))], 0⟩,
    ⟨![0, -(7 / 8), -1], -(3 / 56)⟩]

/-- The two seams at which the affine donor inequalities can hold. -/
def thirdSeam (d k h : ℕ) : Bool := (d == 1 && k == 1 && h == 16) || (d == 3 && k == 1 && h == 15)

private def thirdShellTypeOK (d k : ℕ) : Bool :=
  let first := firstArity d k
  let base := thirdShellRows d k
  infeasible (leftRow d k first :: base) &&
    (List.range' first (19 - first)).all fun h =>
      if h % d = 0 then thirdSeam d k h || infeasible (rightRow d k h :: leftRow d k (h + d) :: base)
      else true

private def thirdShellOK : Bool :=
  (List.range' 1 4).all fun d => (List.range' 1 (4 / d)).all (thirdShellTypeOK d)

/-- One of the rejected unit-step donor seams. -/
theorem thirdShell_sample :
    infeasible (rightRow 1 1 17 :: leftRow 1 1 18 :: thirdShellRows 1 1) = true := by decide +kernel

private theorem checked : thirdShellOK = true := by decide +kernel

private theorem thirdShell_type_checked {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hdk : d * k ≤ 4) : thirdShellTypeOK d k = true := by
  have hD := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hd' : d ∈ List.range' 1 4 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hK : k ≤ 4 / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm] using hdk)
  have hk' : k ∈ List.range' 1 (4 / d) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp checked d hd') k hk'

/-- The first compatible arity cannot lie entirely above the target. -/
theorem thirdShell_left {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 4) :
    infeasible (leftRow d k (firstArity d k) :: thirdShellRows d k) = true :=
  (Bool.and_eq_true_iff.mp (thirdShell_type_checked hd hk hdk)).1

/-- Except for the two retained seams, consecutive arities cannot enclose the target. -/
theorem thirdShell_seam {d k h : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 4)
    (hh : firstArity d k ≤ h) (hh' : h ≤ 18) (hdvd : d ∣ h) :
    thirdSeam d k h = true ∨ infeasible (rightRow d k h :: leftRow d k (h + d) :: thirdShellRows d k) = true := by
  have hm : h ∈ List.range' (firstArity d k) (19 - firstArity d k) :=
    List.mem_range'_1.mpr ⟨hh, by omega⟩
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (thirdShell_type_checked hd hk hdk)).2 h hm
  exact Bool.or_eq_true_iff.mp (by simpa only [Nat.mod_eq_zero_of_dvd hdvd, ite_true] using h)

end Erdos361.Certificates.T6HighShell
