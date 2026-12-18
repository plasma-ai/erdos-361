module

public import Erdos361.Certificates.T6HighShell.Trim

/-! # The affine donor checks in the first high strip -/

@[expose] public section

namespace Erdos361.Certificates.T6HighShell

/-- Through `S/6` the first high donor contains two multiples of the minimum. -/
def firstShellPeriod (early : Bool) (d : ℕ) : ℕ := if early then 1 else d

/-- Upper bound on the last arity before a compatible crossing. -/
def firstShellCap (early : Bool) : ℕ := if early then 23 else 20

/-- The closed shell constraints on maximum, minimum scale, and donor mass. -/
def firstShellRows (early : Bool) (d k : ℕ) : List (Bound 3) :=
  [⟨![0, 1, 0], if early then 307 / 6160 else 1 / 20⟩,
    ⟨![0, -1, 0], -(if early then 1223 / 29260 else 307 / 6160)⟩,
    ⟨![1, 4, 0], 921 / 3080⟩,
    ⟨![-1, 1, (d : ℚ) * k], 0⟩, ⟨![1, -1, -(d * ((k : ℚ) + 1))], 0⟩,
    ⟨![0, -(41 / 44), -1], -(3 / 56)⟩]

private def firstShellTypeOK (early : Bool) (d k : ℕ) : Bool :=
  let s := firstShellPeriod early d
  let first := firstArity s k
  let base := firstShellRows early d k
  infeasible (leftRow d k first :: base) &&
    (List.range' first (firstShellCap early + 1 - first)).all fun h =>
      if h % s = 0 then infeasible (rightRow d k h :: leftRow d k (h + s) :: base)
      else true

private def firstShellOK (early : Bool) : Bool :=
  (List.range' 1 7).all fun d => (List.range' 1 (7 / d)).all (firstShellTypeOK early d)

/-- A representative ordinary seam in the first donor strip. -/
theorem firstShell_sample :
    infeasible (rightRow 1 1 18 :: leftRow 1 1 19 :: firstShellRows true 1 1) = true := by decide +kernel

private theorem checkedEarly : firstShellOK true = true := by decide +kernel

private theorem checkedLate : firstShellOK false = true := by decide +kernel

private theorem firstShell_type_checked {early : Bool} {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hdk : d * k ≤ 7) : firstShellTypeOK early d k = true := by
  have hcheck : firstShellOK early = true := by
    cases early
    · exact checkedLate
    · exact checkedEarly
  have hD := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hd' : d ∈ List.range' 1 7 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hK : k ≤ 7 / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm] using hdk)
  have hk' : k ∈ List.range' 1 (7 / d) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp hcheck d hd') k hk'

/-- The first applicable donor arity is at least twice the Lev parameter. -/
theorem firstArity_ge_seven {s k : ℕ} (hs : 0 < s) (hs' : s ≤ 7) (hk : k ≤ 7) :
    2 * k ≤ firstArity s k := by
  have h : ∀ (s k : Fin 8), 0 < s.val → 2 * k.val ≤ firstArity s.val k.val := by decide +kernel
  exact h ⟨s, by omega⟩ ⟨k, by omega⟩ hs

/-- The initial interval cannot lie entirely above the target. -/
theorem firstShell_left {early : Bool} {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 7) :
    infeasible (leftRow d k (firstArity (firstShellPeriod early d) k) :: firstShellRows early d k) = true :=
  (Bool.and_eq_true_iff.mp (firstShell_type_checked hd hk hdk)).1

/-- Two consecutive compatible donor arities cannot enclose the omitted target. -/
theorem firstShell_seam {early : Bool} {d k h : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 7)
    (hh : firstArity (firstShellPeriod early d) k ≤ h) (hh' : h ≤ firstShellCap early)
    (hdvd : firstShellPeriod early d ∣ h) :
    infeasible (rightRow d k h :: leftRow d k (h + firstShellPeriod early d) :: firstShellRows early d k) = true := by
  have hm : h ∈ List.range' (firstArity (firstShellPeriod early d) k)
      (firstShellCap early + 1 - firstArity (firstShellPeriod early d) k) :=
    List.mem_range'_1.mpr ⟨hh, by omega⟩
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (firstShell_type_checked hd hk hdk)).2 h hm
  simpa only [Nat.mod_eq_zero_of_dvd hdvd, ite_true] using h

end Erdos361.Certificates.T6HighShell
