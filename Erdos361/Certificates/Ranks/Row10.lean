module

public import Erdos361.Certificates.Ranks.Bounds
import Erdos361.Certificates.Ranks.Row10Data0
import Erdos361.Certificates.Ranks.Row10Data1
import Erdos361.Certificates.Ranks.Row10Data2
import Erdos361.Certificates.Ranks.Row10Data3
import Erdos361.Certificates.Ranks.Row10Data4
import Erdos361.Certificates.Ranks.Row10Data5
import Erdos361.Certificates.Ranks.Row10Data6
import Erdos361.Certificates.Ranks.Row10Data7
import Erdos361.Certificates.Ranks.Row10Data8
import Erdos361.Certificates.Ranks.Row10Data9
import Erdos361.Certificates.Ranks.Row10Data10
import Erdos361.Certificates.Ranks.Row10Data11
import Erdos361.Certificates.Ranks.Row10Data12

/-! # The rank bound for row 10 at odd orders from seven through 249 -/

@[expose] public section

namespace Erdos361.Certificates.Ranks

private theorem row10_witness {e m : ℕ} (he : 7 ≤ e) (he' : e ≤ 249) (hodd : e % 2 = 1)
    (hm : m ≤ (e - 1) / 2) : ∃ w, row10OK e m w = true := by
  have hmod : ¬e ∣ 6 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 6) hd; omega
  have inChunk {first count : ℕ} {chunk : List (List Witness)}
      (hok : ordersOK row10OK 6 first chunk = true) (hlen : chunk.length = count)
      (hoddfirst : first % 2 = 1) (hstart : first ≤ e) (hstop : e < first + 2 * count) :
      ∃ w, row10OK e m w = true := by
    let i := (e - first) / 2
    have heq : first + 2 * i = e := by omega
    have hi : i < chunk.length := by omega
    obtain ⟨w, hw⟩ := ordersOK_find hok hi (heq.symm ▸ hmod) (heq.symm ▸ hm)
    exact ⟨w, heq ▸ hw⟩
  by_cases h0 : e ≤ 25
  · exact inChunk (count := 10) row10Chunk0_ok (by decide +kernel) (by decide) he (by omega)
  by_cases h1 : e ≤ 45
  · exact inChunk (count := 10) row10Chunk1_ok (by decide +kernel) (by decide) (by omega) (by omega)
  by_cases h2 : e ≤ 65
  · exact inChunk (count := 10) row10Chunk2_ok (by decide +kernel) (by decide) (by omega) (by omega)
  by_cases h3 : e ≤ 85
  · exact inChunk (count := 10) row10Chunk3_ok (by decide +kernel) (by decide) (by omega) (by omega)
  by_cases h4 : e ≤ 105
  · exact inChunk (count := 10) row10Chunk4_ok (by decide +kernel) (by decide) (by omega) (by omega)
  by_cases h5 : e ≤ 125
  · exact inChunk (count := 10) row10Chunk5_ok (by decide +kernel) (by decide) (by omega) (by omega)
  by_cases h6 : e ≤ 145
  · exact inChunk (count := 10) row10Chunk6_ok (by decide +kernel) (by decide) (by omega) (by omega)
  by_cases h7 : e ≤ 165
  · exact inChunk (count := 10) row10Chunk7_ok (by decide +kernel) (by decide) (by omega) (by omega)
  by_cases h8 : e ≤ 185
  · exact inChunk (count := 10) row10Chunk8_ok (by decide +kernel) (by decide) (by omega) (by omega)
  by_cases h9 : e ≤ 205
  · exact inChunk (count := 10) row10Chunk9_ok (by decide +kernel) (by decide) (by omega) (by omega)
  by_cases h10 : e ≤ 225
  · exact inChunk (count := 10) row10Chunk10_ok (by decide +kernel) (by decide) (by omega) (by omega)
  by_cases h11 : e ≤ 245
  · exact inChunk (count := 10) row10Chunk11_ok (by decide +kernel) (by decide) (by omega) (by omega)
  exact inChunk (count := 2) row10Chunk12_ok (by decide +kernel) (by decide) (by omega) (by omega)

/-- At odd orders `7` to `249`, rank costs and a zero-residue charge of `2 / 25`
give the row 10 ramp throughout the upper cutoff strip. -/
theorem row10_finite_bound {e m : ℕ} {c L : ℝ} {z : ℕ → ℝ}
    (he : 7 ≤ e) (he' : e ≤ 249) (hodd : e % 2 = 1)
    (hm : m ≤ (e - 1) / 2) (hlo : 9 / 22 ≤ c) (hhi : c ≤ 17 / 36) (hL : 29 / 50 ≤ L)
    (hz : RankCosts 6 e m L z) :
    (m + 1 : ℝ) * c - 2 / 25 - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * (2 * c - 1 / 4) / 5 := by
  obtain ⟨w, hw⟩ := row10_witness he he' hodd hm
  exact row10OK_sound (by omega) hlo hhi hL hz hw

end Erdos361.Certificates.Ranks
