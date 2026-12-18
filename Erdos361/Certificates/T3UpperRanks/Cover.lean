module

public import Erdos361.Certificates.Ranks.Sound
import Erdos361.Certificates.Ranks.Bounds
import Erdos361.Certificates.T3UpperRanks.Data0
import Erdos361.Certificates.T3UpperRanks.Data1
import Erdos361.Certificates.T3UpperRanks.Data2
import Erdos361.Certificates.T3UpperRanks.Data3
import Erdos361.Certificates.T3UpperRanks.Data4
import Erdos361.Certificates.T3UpperRanks.Data5
import Erdos361.Certificates.T3UpperRanks.Data6
import Erdos361.Certificates.T3UpperRanks.Data7
import Erdos361.Certificates.T3UpperRanks.Data8
import Erdos361.Certificates.T3UpperRanks.Large
import Erdos361.Certificates.T3UpperRanks.Sound

/-!
# The upper rank bound at every odd order from fifteen

`upper_rank_bound` bounds the rank objective of the half-pair bound of row 18 at class 210
by `e s/4` for every odd order `e ≥ 15` that does not divide 210 and every cutoff `s ∈ [2/5, 4/9]`.
The checked witnesses of the nine data chunks cover `e ≤ 301`, and `upper_large_bound` covers
`e ≥ 303`. Orders 9, 11 and 13 fail the rank test at `4/9` and use the receiver certificates.
-/

@[expose] public section

namespace Erdos361.Certificates.T3UpperRanks

open Ranks

private theorem finite_bound {first e m : ℕ} {s L : ℝ} {z : ℕ → ℝ}
    {chunk : List (List Witness)} (hok : ordersOK upperOK 210 first chunk = true)
    (hlen : chunk.length = 16) (hfirst : first ≤ e) (he : e < first + 32) (hodd : e % 2 = 1)
    (hfodd : first % 2 = 1) (hmod : ¬e ∣ 210) (hm : m ≤ (e - 1) / 2) (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 4 / 9) (hL : 1 - s ≤ L) (hz : RankCosts 210 e m L z) :
    (m + 1 : ℝ) * s - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * s / 4 := by
  let i := (e - first) / 2
  have heq : first + 2 * i = e := by omega
  obtain ⟨w, hw⟩ := ordersOK_find hok (show i < chunk.length by omega) (heq.symm ▸ hmod)
    (heq.symm ▸ hm)
  exact upperOK_sound (by omega) hlo hhi hL hz (heq ▸ hw)

/-- **The upper rank bound.** At every odd order `e ≥ 15` with `e ∤ 210`, rank costs with
budget `L ≥ 1 - s` bound the objective of `m ≤ (e - 1)/2` ranks and the zero label by `e s/4`
for every cutoff `s ∈ [2/5, 4/9]`. -/
theorem upper_rank_bound {e m : ℕ} {s L : ℝ} {z : ℕ → ℝ} (he : 15 ≤ e) (hodd : e % 2 = 1)
    (hmod : ¬e ∣ 210) (hm : m ≤ (e - 1) / 2) (hlo : 2 / 5 ≤ s) (hhi : s ≤ 4 / 9)
    (hL : 1 - s ≤ L) (hz : RankCosts 210 e m L z) :
    (m + 1 : ℝ) * s - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * s / 4 := by
  by_cases h₀ : e < 47
  · exact finite_bound chunk0_ok (by decide +kernel) he h₀ hodd (by decide) hmod hm hlo hhi hL hz
  by_cases h₁ : e < 79
  · exact finite_bound chunk1_ok (by decide +kernel) (by omega) h₁ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₂ : e < 111
  · exact finite_bound chunk2_ok (by decide +kernel) (by omega) h₂ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₃ : e < 143
  · exact finite_bound chunk3_ok (by decide +kernel) (by omega) h₃ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₄ : e < 175
  · exact finite_bound chunk4_ok (by decide +kernel) (by omega) h₄ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₅ : e < 207
  · exact finite_bound chunk5_ok (by decide +kernel) (by omega) h₅ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₆ : e < 239
  · exact finite_bound chunk6_ok (by decide +kernel) (by omega) h₆ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₇ : e < 271
  · exact finite_bound chunk7_ok (by decide +kernel) (by omega) h₇ hodd (by decide) hmod hm hlo
      hhi hL hz
  by_cases h₈ : e < 303
  · exact finite_bound chunk8_ok (by decide +kernel) (by omega) h₈ hodd (by decide) hmod hm hlo
      hhi hL hz
  exact upper_large_bound (by omega) hodd hm hlo hhi hL hz

end Erdos361.Certificates.T3UpperRanks
