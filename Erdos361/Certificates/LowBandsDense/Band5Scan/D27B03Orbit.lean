module

public import Erdos361.Certificates.LowBandsDense.Band5OrbitWitness
import Erdos361.Certificates.LowBandsDense.Band5SeedHit
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0005
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0008
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0009
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0012
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0016
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0018
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0021
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0022
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0025
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0037
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03.B0046

/-! # Checked orbit representatives at order 27 and target 3 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03Orbit

open Band5FastEnumeration

def representatives : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 18, 21, 24]

private def multipliers : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 19, 10, 1, 19, 10, 1,
   19, 10, 1, 10, 19, 1, 10, 19, 1, 10, 19]

private theorem witnesses (j : ℕ) (hj : j < 27) :
    ∃ u : ℕ, u.Coprime 27 ∧ u * 3 % 27 = 3 ∧ u * j % 27 ∈ representatives := by
  have hall : (List.range 27).all (fun i =>
      let u := multipliers[i]?.getD 0
      decide (u.Coprime 27 ∧ u * 3 % 27 = 3 ∧ u * i % 27 ∈ representatives)) = true := by
    decide +kernel
  exact ⟨multipliers[j]?.getD 0, of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))⟩

theorem checked_of_roots (h : ∀ r ∈ representatives, checkPrefix 27 3 r [] = true) (j : ZMod 27) :
    ∃ τ : ZMod 27 ≃+ ZMod 27, τ 3 = 3 ∧ checkPrefix 27 3 (τ j).val [] = true :=
  certifiedOrbit_of_witnesses (by decide) representatives witnesses h j

theorem checked (j : ZMod 27) :
    ∃ τ : ZMod 27 ≃+ ZMod 27, τ 3 = 3 ∧ checkPrefix 27 3 (τ j).val [] = true := by
  refine checked_of_roots ?_ j
  intro r hr
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkPrefix_root_of_visit D27B03.check00055
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_root_of_visit D27B03.check00078
  · exact checkPrefix_root_of_visit D27B03.check00087
  · exact checkPrefix_root_of_visit D27B03.check00112
  · exact checkPrefix_root_of_visit D27B03.check00141
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_root_of_visit D27B03.check00162
  · exact checkPrefix_root_of_visit D27B03.check00192
  · exact checkPrefix_root_of_visit D27B03.check00199
  · exact checkPrefix_root_of_visit D27B03.check00232
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_root_of_visit D27B03.check00336
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_root_of_visit D27B03.check00419

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03Orbit
