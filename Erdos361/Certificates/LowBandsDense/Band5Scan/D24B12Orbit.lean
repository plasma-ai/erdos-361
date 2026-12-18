module

public import Erdos361.Certificates.LowBandsDense.Band5OrbitWitness
import Erdos361.Certificates.LowBandsDense.Band5SeedHit
import Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12.B0002
import Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12.B0003
import Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12.B0004
import Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12.B0007

/-! # Checked orbit representatives at order 24 and target 12 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12Orbit

open Band5FastEnumeration

def representatives : List ℕ :=
  [0, 1, 2, 3, 4, 6, 8, 12]

private def multipliers : List ℕ :=
  [1, 1, 1, 1, 1, 5, 1, 7, 1, 11, 5, 11, 1, 13, 7, 5,
   5, 17, 7, 19, 5, 7, 11, 23]

private theorem witnesses (j : ℕ) (hj : j < 24) :
    ∃ u : ℕ, u.Coprime 24 ∧ u * 12 % 24 = 12 ∧ u * j % 24 ∈ representatives := by
  have hall : (List.range 24).all (fun i =>
      let u := multipliers[i]?.getD 0
      decide (u.Coprime 24 ∧ u * 12 % 24 = 12 ∧ u * i % 24 ∈ representatives)) = true := by
    decide +kernel
  exact ⟨multipliers[j]?.getD 0, of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))⟩

theorem checked_of_roots (h : ∀ r ∈ representatives, checkPrefix 24 12 r [] = true) (j : ZMod 24) :
    ∃ τ : ZMod 24 ≃+ ZMod 24, τ 12 = 12 ∧ checkPrefix 24 12 (τ j).val [] = true :=
  certifiedOrbit_of_witnesses (by decide) representatives witnesses h j

theorem checked (j : ZMod 24) :
    ∃ τ : ZMod 24 ≃+ ZMod 24, τ 12 = 12 ∧ checkPrefix 24 12 (τ j).val [] = true := by
  refine checked_of_roots ?_ j
  intro r hr
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkPrefix_root_of_visit D24B12.check00024
  · exact checkPrefix_root_of_visit D24B12.check00031
  · exact checkPrefix_root_of_visit D24B12.check00036
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_root_of_visit D24B12.check00060
  · exact checkPrefix_of_seedHit (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12Orbit
