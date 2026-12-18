module

public import Erdos361.Certificates.LowBandsDense.Band5OrbitWitness
import Erdos361.Certificates.LowBandsDense.Band5SeedHit
import Erdos361.Certificates.LowBandsDense.Band5Scan.D18B06.B0000

/-! # Checked orbit representatives at order 18 and target 6 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D18B06Orbit

open Band5FastEnumeration

def representatives : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 9, 12, 15]

private def multipliers : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 13, 7, 1, 13, 7, 1, 7, 13, 1,
   7, 13]

private theorem witnesses (j : ℕ) (hj : j < 18) :
    ∃ u : ℕ, u.Coprime 18 ∧ u * 6 % 18 = 6 ∧ u * j % 18 ∈ representatives := by
  have hall : (List.range 18).all (fun i =>
      let u := multipliers[i]?.getD 0
      decide (u.Coprime 18 ∧ u * 6 % 18 = 6 ∧ u * i % 18 ∈ representatives)) = true := by
    decide +kernel
  exact ⟨multipliers[j]?.getD 0, of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))⟩

theorem checked_of_roots (h : ∀ r ∈ representatives, checkPrefix 18 6 r [] = true) (j : ZMod 18) :
    ∃ τ : ZMod 18 ≃+ ZMod 18, τ 6 = 6 ∧ checkPrefix 18 6 (τ j).val [] = true :=
  certifiedOrbit_of_witnesses (by decide) representatives witnesses h j

theorem checked (j : ZMod 18) :
    ∃ τ : ZMod 18 ≃+ ZMod 18, τ 6 = 6 ∧ checkPrefix 18 6 (τ j).val [] = true := by
  refine checked_of_roots ?_ j
  intro r hr
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkPrefix_root_of_visit D18B06.check00000
  · exact checkPrefix_root_of_visit D18B06.check00001
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_root_of_visit D18B06.check00004
  · exact checkPrefix_root_of_visit D18B06.check00005
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_root_of_visit D18B06.check00009
  · exact checkPrefix_of_seedHit (by decide +kernel)
  · exact checkPrefix_of_seedHit (by decide +kernel)

end Erdos361.Certificates.LowBandsDense.Band5Scan.D18B06Orbit
