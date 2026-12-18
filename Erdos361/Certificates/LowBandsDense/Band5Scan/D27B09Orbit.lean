module

public import Erdos361.Certificates.LowBandsDense.Band5OrbitWitness
import Erdos361.Certificates.LowBandsDense.Band5SeedHit
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0005
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0008
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0010
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09.B0051

/-! # Checked orbit representatives at order 27 and target 9 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09Orbit

open Band5FastEnumeration

def representatives : List ℕ :=
  [0, 1, 2, 3, 9, 18, 24]

private def multipliers : List ℕ :=
  [1, 1, 1, 1, 7, 22, 4, 4, 7, 1, 19, 10, 7, 25, 4, 7,
   22, 16, 1, 10, 19, 4, 16, 13, 1, 13, 25]

private theorem witnesses (j : ℕ) (hj : j < 27) :
    ∃ u : ℕ, u.Coprime 27 ∧ u * 9 % 27 = 9 ∧ u * j % 27 ∈ representatives := by
  have hall : (List.range 27).all (fun i =>
      let u := multipliers[i]?.getD 0
      decide (u.Coprime 27 ∧ u * 9 % 27 = 9 ∧ u * i % 27 ∈ representatives)) = true := by
    decide +kernel
  exact ⟨multipliers[j]?.getD 0, of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))⟩

theorem checked_of_roots (h : ∀ r ∈ representatives, checkPrefix 27 9 r [] = true) (j : ZMod 27) :
    ∃ τ : ZMod 27 ≃+ ZMod 27, τ 9 = 9 ∧ checkPrefix 27 9 (τ j).val [] = true :=
  certifiedOrbit_of_witnesses (by decide) representatives witnesses h j

theorem checked (j : ZMod 27) :
    ∃ τ : ZMod 27 ≃+ ZMod 27, τ 9 = 9 ∧ checkPrefix 27 9 (τ j).val [] = true := by
  refine checked_of_roots ?_ j
  intro r hr
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkPrefix_root_of_visit D27B09.check00055
  · exact checkPrefix_root_of_visit D27B09.check00082
  · exact checkPrefix_root_of_visit D27B09.check00104
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_root_of_visit D27B09.check00457

end Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09Orbit
