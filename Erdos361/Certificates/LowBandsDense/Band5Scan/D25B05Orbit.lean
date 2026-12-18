module

public import Erdos361.Certificates.LowBandsDense.Band5OrbitWitness
import Erdos361.Certificates.LowBandsDense.Band5SeedHit
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.B0005
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.B0006
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.B0007
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05.B0009

/-! # Checked orbit representatives at order 25 and target 5 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05Orbit

open Band5FastEnumeration

def representatives : List ℕ :=
  [0, 1, 2, 3, 4, 5, 10, 15, 20]

private def multipliers : List ℕ :=
  [1, 1, 1, 1, 1, 1, 21, 11, 16, 6, 1, 16, 21, 6, 11, 1,
   11, 6, 21, 16, 1, 6, 16, 11, 21]

private theorem witnesses (j : ℕ) (hj : j < 25) :
    ∃ u : ℕ, u.Coprime 25 ∧ u * 5 % 25 = 5 ∧ u * j % 25 ∈ representatives := by
  have hall : (List.range 25).all (fun i =>
      let u := multipliers[i]?.getD 0
      decide (u.Coprime 25 ∧ u * 5 % 25 = 5 ∧ u * i % 25 ∈ representatives)) = true := by
    decide +kernel
  exact ⟨multipliers[j]?.getD 0, of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))⟩

theorem checked_of_roots (h : ∀ r ∈ representatives, checkPrefix 25 5 r [] = true) (j : ZMod 25) :
    ∃ τ : ZMod 25 ≃+ ZMod 25, τ 5 = 5 ∧ checkPrefix 25 5 (τ j).val [] = true :=
  certifiedOrbit_of_witnesses (by decide) representatives witnesses h j

theorem checked (j : ZMod 25) :
    ∃ τ : ZMod 25 ≃+ ZMod 25, τ 5 = 5 ∧ checkPrefix 25 5 (τ j).val [] = true := by
  refine checked_of_roots ?_ j
  intro r hr
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkPrefix_root_of_visit D25B05.check00044
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_root_of_visit D25B05.check00052
  · exact checkPrefix_root_of_visit D25B05.check00059
  · exact checkPrefix_root_of_visit D25B05.check00066
  · exact checkPrefix_root_of_visit D25B05.check00077
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_of_seedHit (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05Orbit
