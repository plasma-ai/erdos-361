module

public import Erdos361.Certificates.T6HighShell.Trim

/-! # The complete affine comparison on the highest high strip -/

@[expose] public section

namespace Erdos361.Certificates.T6HighShell

private def trimTypeOK (d k : ℕ) : Bool :=
  let first := firstArity d k
  infeasible (leftRow d k first :: trimBase d k) &&
    (List.range' first (17 - first)).all fun h =>
      if h % d = 0 then infeasible (rightRow d k h :: leftRow d k (h + d) :: trimBase d k)
      else true

private def trimOrderOK (d : ℕ) : Bool := (List.range' 1 (5 / d)).all (trimTypeOK d)

private theorem checked : (List.range' 1 5).all trimOrderOK = true := by decide +kernel

private theorem trim_type_checked {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 5) :
    trimTypeOK d k = true := by
  have hD := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hd' : d ∈ List.range' 1 5 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hK : k ≤ 5 / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm] using hdk)
  have hk' : k ∈ List.range' 1 (5 / d) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp checked d hd') k hk'

/-- No retained step and parameter allow the first compatible left endpoint
to lie above the target. -/
theorem trim_first {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 5) :
    infeasible (leftRow d k (firstArity d k) :: trimBase d k) = true :=
  (Bool.and_eq_true_iff.mp (trim_type_checked hd hk hdk)).1

/-- The two consecutive endpoints around the omitted target are infeasible
at each compatible integer arity at most sixteen. -/
theorem trim_seam {d k h : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 5)
    (hh : firstArity d k ≤ h) (hh' : h ≤ 16) (hdiv : d ∣ h) :
    infeasible (rightRow d k h :: leftRow d k (h + d) :: trimBase d k) = true := by
  have hm : h ∈ List.range' (firstArity d k) (17 - firstArity d k) :=
    List.mem_range'_1.mpr ⟨hh, by omega⟩
  have hcheck := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (trim_type_checked hd hk hdk)).2 h hm
  simpa only [Nat.mod_eq_zero_of_dvd hdiv, ite_true] using hcheck

end Erdos361.Certificates.T6HighShell
