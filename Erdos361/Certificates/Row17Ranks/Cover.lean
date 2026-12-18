module

public import Erdos361.Certificates.Row17Ranks.Sound
import Erdos361.Certificates.Row17Ranks.Data0
import Erdos361.Certificates.Row17Ranks.Data1
import Erdos361.Certificates.Row17Ranks.Data2
import Erdos361.Certificates.Row17Ranks.Data3
import Erdos361.Certificates.Row17Ranks.Data4
import Erdos361.Certificates.Row17Ranks.Data5
import Erdos361.Certificates.Row17Ranks.Data6
import Erdos361.Certificates.Row17Ranks.Data7
import Erdos361.Certificates.Row17Ranks.Data8

/-! # Coverage of the finite Row 17 rank orders -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row17Ranks

private theorem lookup {first count e : ℕ} {chunk : List OrderRecord}
    (hOK : ordersOK first chunk = true) (hlen : chunk.length = count) (hfirst : first % 2 = 1)
    (he : first ≤ e) (he' : e < first + 2 * count) (hodd : Odd e) (hno : ¬ e ∣ 60) :
    ∃ r, orderOK e r = true := by
  let i := (e - first) / 2
  have hidx : first + 2 * i = e := by
    obtain ⟨k, hk⟩ := hodd
    dsimp [i]
    omega
  have himem : i ∈ List.range chunk.length := List.mem_range.mpr (by omega)
  have hcell := List.all_eq_true.mp hOK i himem
  change (Nat.beq (Nat.mod 60 (first + 2 * i)) 0 ||
    orderOK (first + 2 * i) (chunk[i]?.getD ⟨0, 0⟩)) = true at hcell
  rw [hidx] at hcell
  rcases Bool.or_eq_true_iff.mp hcell with hbad | hgood
  · exact (hno (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hbad))).elim
  · exact ⟨_, hgood⟩

/-- The higher finite odd orders all obey the central seven-ramp upper bound. -/
theorem finite_bound {e m : ℕ} {s P : ℝ} {z : ℕ → ℝ} (he : 11 ≤ e) (he' : e ≤ 499)
    (hodd : Odd e) (hno : ¬ e ∣ 60) (hm : m ≤ (e - 1) / 2)
    (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5) (hz : Ranks.RankCosts 60 e m (13 / 24) z)
    (hp : (e : ℝ) * P ≤ (m + 1 : ℝ) * s - ∑ j ∈ Finset.Icc 1 m, z j) : P ≤ (3 * s - 1 / 2) / 7 := by
  have hpar : e % 2 = 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hc : ∃ r, orderOK e r = true := by
    by_cases h₀ : e ≤ 65
    · exact lookup (count := 28) chunk0_ok (by decide +kernel) (by decide) he (by omega) hodd hno
    by_cases h₁ : e ≤ 121
    · exact lookup (count := 28) chunk1_ok (by decide +kernel) (by decide) (by omega) (by omega) hodd hno
    by_cases h₂ : e ≤ 177
    · exact lookup (count := 28) chunk2_ok (by decide +kernel) (by decide) (by omega) (by omega) hodd hno
    by_cases h₃ : e ≤ 233
    · exact lookup (count := 28) chunk3_ok (by decide +kernel) (by decide) (by omega) (by omega) hodd hno
    by_cases h₄ : e ≤ 289
    · exact lookup (count := 28) chunk4_ok (by decide +kernel) (by decide) (by omega) (by omega) hodd hno
    by_cases h₅ : e ≤ 345
    · exact lookup (count := 28) chunk5_ok (by decide +kernel) (by decide) (by omega) (by omega) hodd hno
    by_cases h₆ : e ≤ 401
    · exact lookup (count := 28) chunk6_ok (by decide +kernel) (by decide) (by omega) (by omega) hodd hno
    by_cases h₇ : e ≤ 457
    · exact lookup (count := 28) chunk7_ok (by decide +kernel) (by decide) (by omega) (by omega) hodd hno
    exact lookup (count := 21) chunk8_ok (by decide +kernel) (by decide) (by omega) (by omega) hodd hno
  obtain ⟨r, hr⟩ := hc
  exact orderOK_sound (by omega) hm hs₀ hs₁ hz hp hr

end Erdos361.Certificates.Row17Ranks
