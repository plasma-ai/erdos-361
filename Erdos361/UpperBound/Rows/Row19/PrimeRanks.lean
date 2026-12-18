module

public import Erdos361.Certificates.T4PrimeRanks.Cover
public import Erdos361.UpperBound.Rows.Row19.Conductor
public import Erdos361.UpperBound.Rows.Row19.Cutoffs
import Erdos361.Certificates.T4Conductor.Data
import Erdos361.UpperBound.General.PrimeConductorCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-! # The conductor orders of the low-scale row 19 strips -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Row19

/-- The checked rank-word duals bound the sorted vacancy vector at the primes from 17 to 47. -/
theorem primeRankLower_t4 {p J : ℕ} (hp : p ∈ Certificates.T4PrimeRanks.primes)
    (hJ : J ≤ p - 1) : PrimeRankLower p J (primeConductorRankBound p J) := by
  classical
  have hJp : J < p := by
    simp only [Certificates.T4PrimeRanks.primes, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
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
  have hsum := Certificates.T4PrimeRanks.primeRamp hp hJp hrows
  change (primeConductorRankBound p J : ℝ) ≤ _ at hsum
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  simpa only [hw _ (Fin.isLt _)] using hsum

/-- The quotient orders guarded by conductor comparisons in the low-scale strips. -/
def lowGuards : Finset ℕ := {8, 9, 11, 13, 17, 19, 23, 29, 31, 43, 47}

/-- Every guarded order has a conductor comparison. -/
theorem conductorOrder_of_mem {e : ℕ} (he : e ∈ lowGuards) : ConductorOrder e := by
  have hprime {p : ℕ} (hp : p ∈ Certificates.T4PrimeRanks.primes) (hp' : p.Prime) :
      ConductorOrder p :=
    Or.inr (Or.inr ⟨hp', fun J hJ => primeRankLower_t4 hp hJ⟩)
  simp only [lowGuards, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨by norm_num, fun J hJ => primeRankLower_certified (Or.inl rfl) hJ⟩)
  · exact Or.inr (Or.inr ⟨by norm_num, fun J hJ => primeRankLower_certified (Or.inr rfl) hJ⟩)
  all_goals exact hprime (by simp [Certificates.T4PrimeRanks.primes]) (by norm_num)

/-- An affine function bounded at the four corners of a rectangle is bounded on it. -/
theorem le_of_corners {α β γ s₀ s₁ d₀ d₁ s d : ℝ} (hs₀ : s₀ ≤ s) (hs₁ : s ≤ s₁) (hd₀ : d₀ ≤ d)
    (hd₁ : d ≤ d₁) (h00 : α * s₀ + β * d₀ ≤ γ) (h01 : α * s₀ + β * d₁ ≤ γ)
    (h10 : α * s₁ + β * d₀ ≤ γ) (h11 : α * s₁ + β * d₁ ≤ γ) : α * s + β * d ≤ γ := by
  rcases le_total 0 α with ha | ha <;> rcases le_total 0 β with hb | hb
  · linarith [mul_le_mul_of_nonneg_left hs₁ ha, mul_le_mul_of_nonneg_left hd₁ hb]
  · linarith [mul_le_mul_of_nonneg_left hs₁ ha, mul_le_mul_of_nonpos_left hd₀ hb]
  · linarith [mul_le_mul_of_nonpos_left hs₀ ha, mul_le_mul_of_nonneg_left hd₁ hb]
  · linarith [mul_le_mul_of_nonpos_left hs₀ ha, mul_le_mul_of_nonpos_left hd₀ hb]

/-- **Corners.** At every guarded order the conductor bound lies below `e` times the ramp
on `[2/9, 19/80]` for heights through `1/4`. -/
theorem conductor_le_ramp {e k : ℕ} (he : e ∈ lowGuards)
    (hk : k ≤ conductorTop e) {s D : ℝ} (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (hD : 0 ≤ D)
    (hD' : D ≤ 1 / 4) :
    max (s - D / 2) (D / 2) + k * s - (1 - D) * conductorRank e k ≤ e * ramp s := by
  have hcases := he
  simp only [lowGuards, Finset.mem_insert, Finset.mem_singleton] at hcases
  have hcheck := List.all_eq_true.mp Certificates.T4Conductor.corners_ok e (by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have htop : Certificates.T4Conductor.top e = conductorTop e := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have he2 : 2 ≤ e := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hk' := List.all_eq_true.mp hcheck k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at hk'
  obtain ⟨⟨⟨c00, c01⟩, c10⟩, c11⟩ := hk'
  have v00 := Certificates.T4Conductor.cornerOK_sound c00
  have v01 := Certificates.T4Conductor.cornerOK_sound c01
  have v10 := Certificates.T4Conductor.cornerOK_sound c10
  have v11 := Certificates.T4Conductor.cornerOK_sound c11
  generalize hq : (Certificates.T4Conductor.rankQ e k).val = q at v00 v01 v10 v11
  have hrank : conductorRank e k = (q : ℝ) := by
    rw [← hq, conductorRank, Certificates.T4Conductor.rankQ_val e k he2]
    split_ifs <;> simp [primeConductorRankBound]
  norm_num [Certificates.NQ.val, Certificates.NQ.den, Certificates.NQ.ofNat] at v00 v01 v10 v11
  have cast {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h
  rw [hrank]
  unfold ramp
  have hb₁ := le_of_corners (α := 1 + k - 3 * e / 11) (β := (q : ℝ) - 1 / 2)
    (γ := q - 3 * e / 110) hs hs' hD hD'
    (by have := cast (show (1 + k - 3 * e / 11) * (2 / 9 : ℚ) + (q - 1 / 2) * 0 ≤
          q - 3 * e / 110 by linarith [v00.1]); push_cast at this; linarith)
    (by have := cast (show (1 + k - 3 * e / 11) * (2 / 9 : ℚ) + (q - 1 / 2) * (1 / 4) ≤
          q - 3 * e / 110 by linarith [v01.1]); push_cast at this; linarith)
    (by have := cast (show (1 + k - 3 * e / 11) * (19 / 80 : ℚ) + (q - 1 / 2) * 0 ≤
          q - 3 * e / 110 by linarith [v10.1]); push_cast at this; linarith)
    (by have := cast (show (1 + k - 3 * e / 11) * (19 / 80 : ℚ) + (q - 1 / 2) * (1 / 4) ≤
          q - 3 * e / 110 by linarith [v11.1]); push_cast at this; linarith)
  have hb₂ := le_of_corners (α := k - 3 * e / 11) (β := (q : ℝ) + 1 / 2)
    (γ := q - 3 * e / 110) hs hs' hD hD'
    (by have := cast (show (k - 3 * e / 11) * (2 / 9 : ℚ) + (q + 1 / 2) * 0 ≤
          q - 3 * e / 110 by linarith [v00.2]); push_cast at this; linarith)
    (by have := cast (show (k - 3 * e / 11) * (2 / 9 : ℚ) + (q + 1 / 2) * (1 / 4) ≤
          q - 3 * e / 110 by linarith [v01.2]); push_cast at this; linarith)
    (by have := cast (show (k - 3 * e / 11) * (19 / 80 : ℚ) + (q + 1 / 2) * 0 ≤
          q - 3 * e / 110 by linarith [v10.2]); push_cast at this; linarith)
    (by have := cast (show (k - 3 * e / 11) * (19 / 80 : ℚ) + (q + 1 / 2) * (1 / 4) ≤
          q - 3 * e / 110 by linarith [v11.2]); push_cast at this; linarith)
  rcases le_total (s - D / 2) (D / 2) with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

end Erdos361.Row19
