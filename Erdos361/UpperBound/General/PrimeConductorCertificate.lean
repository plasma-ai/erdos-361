module

public import Erdos361.UpperBound.General.PrimeConductor
import Erdos361.Certificates.Cert6A.Cover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Prime conductor bounds from `Cert6A` -/

@[expose] public section

open scoped BigOperators

namespace Erdos361

/-- The checked rank-word dual bounds the sorted least-cost vector of either prime. -/
theorem primeRankLower_certified {p J : ℕ} (hp : p = 11 ∨ p = 13) (hJ : J ≤ p - 1) :
    PrimeRankLower p J (primeConductorRankBound p J) := by
  classical
  intro v hv hv₀ hword
  let w (j : ℕ) := if hj : j < J then v ⟨j, hj⟩ else 0
  have hw (j : ℕ) (hj : j < J) : w j = v ⟨j, hj⟩ := dite_eq_left hj
  have hrows : Certificates.Cert6A.RankRows p J w := by
    refine ⟨fun j hj => (hw j hj).symm ▸ hv₀ ⟨j, hj⟩, ?_, ?_⟩
    · intro i j hij hj
      rw [hw i (hij.trans_lt hj), hw j hj]
      exact hv hij
    · intro rs hne hrs hsum
      let r (i : Fin rs.length) : Fin J := ⟨rs.get i, hrs _ (List.get_mem rs i)⟩
      have hmap₁ : (List.ofFn fun i => (r i).val + 1) = rs.map Nat.succ := by
        rw [show (fun i => (r i).val + 1) = Nat.succ ∘ rs.get from rfl, ← List.map_ofFn,
          List.ofFn_get]
      have hmap₂ : (List.ofFn fun i => v (r i)) = rs.map w := by
        rw [show (fun i => v (r i)) = w ∘ rs.get from funext (fun i => (hw _ (r i).isLt).symm),
          ← List.map_ofFn, List.ofFn_get]
      have hlen : 1 ≤ rs.length := List.length_pos_iff.mpr hne
      have hn := hword rs.length hlen r (by simpa only [← List.sum_ofFn, hmap₁] using hsum)
      simpa only [← List.sum_ofFn, hmap₂] using hn
  have hsum := Certificates.Cert6A.primeRamp hp (by omega : J < p) hrows
  change (primeConductorRankBound p J : ℝ) ≤ _ at hsum
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  simpa only [hw _ (Fin.isLt _)] using hsum

/-- The prime ceilings at `11/26` follow from the kernel-checked rank duals and vacancy endpoint
comparisons. -/
theorem profile_le_of_original_primeConductor_certified
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {p : ℕ}
    [Fact p.Prime] (hp : p = 11 ∨ p = 13) (hGrowth : Shared.SumsetGrowth)
    (hP : StandingProfile U S P a)
    (htail : LabelTail U S p 0 (if p = 11 then 2 / 13 else 12 / 91)) :
    P (11 / 26) ≤ if p = 11 then 29 / 286 else 37 / 364 :=
  profile_le_of_original_primeConductorRanks hp hGrowth hP htail
    (fun _ hJ => primeRankLower_certified hp hJ)
    (fun _ hJ => Certificates.Cert6A.primeEndpoints hp (by omega))

end Erdos361
