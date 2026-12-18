module

public import Erdos361.Certificates.Ranks.Sound
import Erdos361.Certificates.Ranks.Bounds
import Erdos361.Certificates.T3PairRanks.Data0
import Erdos361.Certificates.T3PairRanks.Data1
import Erdos361.Certificates.T3PairRanks.Data2
import Erdos361.Certificates.T3PairRanks.Data3
import Erdos361.Certificates.T3PairRanks.Data4
import Erdos361.Certificates.T3PairRanks.Data5
import Erdos361.Certificates.T3PairRanks.Large
import Erdos361.Certificates.T3PairRanks.Sound

/-!
# The pair-cap rank bound at every odd order from eleven

`pairCap_rank_bound` bounds the rank objective of the moving half-pair bound at class 30
for every odd order `e ≥ 11` that does not divide 30. The checked witnesses of the six data
chunks cover `e ≤ 199`, and `pairCap_large_bound` covers `e ≥ 201`.
-/

@[expose] public section

namespace Erdos361.Certificates.T3PairRanks

open Ranks

private theorem finite_bound {first e m : ℕ} {s L : ℝ} {z : ℕ → ℝ}
    {chunk : List (List Witness)} (hok : ordersOK pairCapOK 30 first chunk = true)
    (hlen : chunk.length = 16) (hfirst : first ≤ e) (he : e < first + 32) (hodd : e % 2 = 1)
    (hfodd : first % 2 = 1) (hmod : ¬e ∣ 30) (hm : m ≤ (e - 1) / 2) (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 11 / 24) (hL : 11 / 20 ≤ L) (hz : RankCosts 30 e m L z) :
    (m + 1 : ℝ) * s - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * (3 * s - 1 / 2) / 7 := by
  let i := (e - first) / 2
  have heq : first + 2 * i = e := by omega
  obtain ⟨w, hw⟩ := ordersOK_find hok (show i < chunk.length by omega) (heq.symm ▸ hmod)
    (heq.symm ▸ hm)
  exact pairCapOK_sound (by omega) hlo hhi hL hz (heq ▸ hw)

/-- **The pair-cap rank bound.** At every odd order `e ≥ 11` with `e ∤ 30`, rank costs with
budget `L ≥ 11/20` bound the objective of `m ≤ (e - 1)/2` ranks and the zero label by
`e (3s - 1/2)/7` for every cutoff `s ∈ [2/5, 11/24]`. -/
theorem pairCap_rank_bound {e m : ℕ} {s L : ℝ} {z : ℕ → ℝ} (he : 11 ≤ e) (hodd : e % 2 = 1)
    (hmod : ¬e ∣ 30) (hm : m ≤ (e - 1) / 2) (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24)
    (hL : 11 / 20 ≤ L) (hz : RankCosts 30 e m L z) :
    (m + 1 : ℝ) * s - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * (3 * s - 1 / 2) / 7 := by
  by_cases h₀ : e < 43
  · exact finite_bound chunk0_ok (by decide +kernel) he h₀ hodd (by decide) hmod hm hlo hhi hL hz
  by_cases h₁ : e < 75
  · exact finite_bound chunk1_ok (by decide +kernel) (by omega) h₁ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₂ : e < 107
  · exact finite_bound chunk2_ok (by decide +kernel) (by omega) h₂ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₃ : e < 139
  · exact finite_bound chunk3_ok (by decide +kernel) (by omega) h₃ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₄ : e < 171
  · exact finite_bound chunk4_ok (by decide +kernel) (by omega) h₄ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₅ : e < 201
  · -- The last chunk holds the fifteen orders `171, …, 199`.
    let i := (e - 171) / 2
    have heq : 171 + 2 * i = e := by omega
    obtain ⟨w, hw⟩ := ordersOK_find chunk5_ok (show i < chunk5.length by
      have : chunk5.length = 15 := by decide +kernel
      omega) (heq.symm ▸ hmod) (heq.symm ▸ hm)
    exact pairCapOK_sound (by omega) hlo hhi hL hz (heq ▸ hw)
  exact pairCap_large_bound (by omega) hodd hm hlo hhi hL hz

end Erdos361.Certificates.T3PairRanks
