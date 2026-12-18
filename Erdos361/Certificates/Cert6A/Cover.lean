module

public import Erdos361.Certificates.Cert6A.Rows
import Erdos361.Certificates.Cert6A.Data
import Erdos361.Certificates.Cert6A.Sound
import Mathlib.Tactic.NormNum

/-! # Certified rank bounds and conductor endpoints at eleven and thirteen -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Cert6A

/-- The triangular rank bound as a rational number. -/
def triangular (p J : ℕ) : ℚ :=
  (J : ℚ) * ((J : ℚ) + 1) / (2 * ((p : ℚ) - 1))

/-- The kernel numeral for the rank bound has the specified rational value. -/
private theorem rankBound_val {p J : ℕ} (hp : 1 < p) :
    (rankBound p J).val = triangular p J := by
  have hden : 0 < 2 * (p - 1) := by omega
  rw [rankBound, Nat.mul_eq, Nat.mul_eq, NQ.val_ofFrac _ hden, triangular]
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
  rfl

/-- A zipped row table with complete rank coverage supplies the triangular bound. -/
private theorem lower_of_table {p J : ℕ} {rows : List (ℕ × List WeightedRow)} {v : ℕ → ℝ}
    (hp : 1 < p) (hJ : J < p) (hcover : rows.map Prod.fst = List.range p)
    (hrows : rows.all (fun (j, rs) => dualOK p j rs) = true) (hv : RankRows p J v) :
    (triangular p J : ℝ) ≤ ∑ j ∈ Finset.range J, v j := by
  have hmem : J ∈ rows.map Prod.fst := hcover ▸ List.mem_range.mpr hJ
  obtain ⟨⟨j, rs⟩, hrs, rfl⟩ := List.mem_map.mp hmem
  simpa only [rankBound_val hp] using dualOK_sound (List.all_eq_true.mp hrows (j, rs) hrs) hv

/-- All possible prefix ranks at orders 11 and 13 satisfy the triangular lower bound. -/
theorem primeRamp {p J : ℕ} (hp : p = 11 ∨ p = 13) (hJ : J < p) {v : ℕ → ℝ}
    (hv : RankRows p J v) : (triangular p J : ℝ) ≤ ∑ j ∈ Finset.range J, v j := by
  rcases hp with rfl | rfl
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows11_ok hv
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows13_ok hv

/-- At the cutoff `11/26` each rank envelope lies below the sharper prime-specific cap
at both ends of the vacancy interval. -/
theorem primeEndpoints {p J : ℕ} (hp : p = 11 ∨ p = 13) (hJ : J < p) :
    let L := (triangular p J : ℝ)
    max (((J : ℝ) + 1) * (11 / 26) - L)
      (((J : ℝ) + 1) * (11 / 26) - L + (L - 1) * (if p = 11 then 2 / 13 else 12 / 91))
      ≤ (p : ℝ) * (if p = 11 then 29 / 286 else 37 / 364) := by
  have hm : J ∈ List.range p := List.mem_range.mpr hJ
  dsimp only
  rcases hp with rfl | rfl
  · obtain ⟨h₀, hC⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp endpoints11_ok J hm)
    have h₀' := endpointOK_sound h₀
    have hC' := endpointOK_sound hC
    rw [rankBound_val (by norm_num : 1 < 11)] at h₀' hC'
    norm_num [NQ.val, NQ.den] at h₀' hC' ⊢
    exact ⟨h₀', hC'⟩
  · obtain ⟨h₀, hC⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp endpoints13_ok J hm)
    have h₀' := endpointOK_sound h₀
    have hC' := endpointOK_sound hC
    rw [rankBound_val (by norm_num : 1 < 13)] at h₀' hC'
    norm_num [NQ.val, NQ.den] at h₀' hC' ⊢
    exact ⟨h₀', hC'⟩

end Erdos361.Certificates.Cert6A
