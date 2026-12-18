module

public import Erdos361.CycleArithmeticRemoval
public import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Natural bounds for uniform cycle removal

The deletion density is the reciprocal of a positive natural. The graph
threshold can then also be chosen as a reciprocal of a natural, uniformly
over the tested arities. The natural regularity bound uses an integer
majorant for the initial logarithm in Szemerédi regularity.
-/

open scoped Function

public section

namespace Erdos361

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private def regularityBound (R l : ℕ) : ℕ :=
  let m := (SzemerediRegularity.stepBound^[4 * R ^ 5]) (max 7 (max l (100 * R ^ 5 + 1)))
  m * 16 ^ m

private theorem primrec_regularityBound : Primrec₂ regularityBound := by
  unfold regularityBound
  have hR : Primrec (fun p : ℕ × ℕ => p.1 ^ 5) := primrec_pow.comp Primrec.fst (.const 5)
  have hstep : Primrec SzemerediRegularity.stepBound :=
    Primrec.nat_mul.comp .id (primrec_pow.comp (.const 4) .id)
  have hm := Primrec.nat_iterate (Primrec.nat_mul.comp (.const 4) hR)
    (Primrec.nat_max.comp (.const 7) (Primrec.nat_max.comp Primrec.snd
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 100) hR) (.const 1))))
    (hstep.comp₂ Primrec₂.right)
  exact Primrec.nat_mul.comp hm (primrec_pow.comp (.const 16) hm)

private theorem szemeredi_bound_le (R l : ℕ) (hR : 0 < R) :
    SzemerediRegularity.bound (1 / (R : ℝ)) l ≤ regularityBound R l := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hfloor : ⌊4 / (1 / (R : ℝ)) ^ 5⌋₊ = 4 * R ^ 5 := by
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
    exact_mod_cast Nat.floor_natCast (R := ℝ) (4 * R ^ 5)
  let s : ℕ := 100 * R ^ 5 + 1
  have hpow : (100 : ℝ) * R ^ 5 < (4 : ℝ)^s := by
    exact_mod_cast (Nat.lt_succ_self (100 * R ^ 5)).trans (Nat.lt_pow_self (a := 4) (by decide))
  have hlog : Real.log (100 / (1 / (R : ℝ)) ^ 5) / Real.log 4 < s := by
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 4))]
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < 100 * R ^ 5) hpow
    rwa [Real.log_pow] at h
  have hinitial : SzemerediRegularity.initialBound (1 / (R : ℝ)) l ≤ max 7 (max l s) := by
    unfold SzemerediRegularity.initialBound
    exact max_le_max le_rfl (max_le_max le_rfl (Nat.floor_lt' (by positivity : s ≠ 0) |>.mpr hlog))
  unfold SzemerediRegularity.bound regularityBound
  rw [hfloor]
  have hm := (SzemerediRegularity.stepBound_mono.iterate (4 * R ^ 5)) hinitial
  exact Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide) hm)

private def cycleBudgetDen (K W : ℕ) : ℕ :=
  4 * (K + 1)^3 * W

/-- The reciprocal of this natural is a common threshold for all arities
from three through `K`, at arithmetic deletion density `1/W`. -/
def computableRemovalDen (K W : ℕ) : ℕ :=
  let B := cycleBudgetDen K W
  let F := (4 * B^2)^K
  let R := 8 * B + 2 * K * F
  let l := 4 * B
  let b := regularityBound R l
  (l + 1)^K + 2 * F * (2 * (b + 1))^K

theorem primrec_computableRemovalDen : Primrec₂ computableRemovalDen := by
  unfold computableRemovalDen cycleBudgetDen
  have hK := (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
  have hB := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 4)
      (primrec_pow.comp (Primrec.nat_add.comp hK (.const 1)) (.const 3))) Primrec.snd
  have hF := primrec_pow.comp
    (Primrec.nat_mul.comp (.const 4) (primrec_pow.comp hB (.const 2))) hK
  have hR := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 8) hB)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) hK) hF)
  have hl := Primrec.nat_mul.comp (.const 4) hB
  have hb := primrec_regularityBound.comp hR hl
  exact Primrec.nat_add.comp (primrec_pow.comp (Primrec.nat_add.comp hl (.const 1)) hK)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) hF)
      (primrec_pow.comp
        (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp hb (.const 1))) hK))

theorem computableRemovalDen_pos (K : ℕ) {W : ℕ} (hW : 0 < W) :
    0 < computableRemovalDen K W := by
  unfold computableRemovalDen cycleBudgetDen
  positivity

/-- The same rational threshold controls arithmetic removal on every finite
abelian group for each of the tested arities. -/
theorem arithmetic_removal_computable {K W k : ℕ} [NeZero k]
    (hW : 0 < W) (hk : 3 ≤ k) (hK : k ≤ K)
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Fin k → Finset G)
    (hcount : ((zeroSumTuples A).card : ℝ) <
      (1 / (computableRemovalDen K W : ℝ)) * (Fintype.card G : ℝ) ^ (k - 1)) :
    ∃ D : Fin k → Finset G, (∀ i, ((D i).card : ℝ) ≤ (1 / (W : ℝ)) * Fintype.card G) ∧
      ∀ x : Fin k → G, (∀ i, x i ∈ A i ∧ x i ∉ D i) → (∑ i, x i) ≠ 0 := by
  apply arithmetic_removal_of_layered_cycle_removal _ A hcount
  let B := cycleBudgetDen K W
  let F := (4 * B^2)^K
  let R := 8 * B + 2 * K * F
  let l := 4 * B
  let b := regularityBound R l
  let U := computableRemovalDen K W
  have hB : 0 < B := by dsimp [B, cycleBudgetDen]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hF' : (0 : ℝ) < F := by exact_mod_cast hF
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hU' : (0 : ℝ) < U := by exact_mod_cast computableRemovalDen_pos K hW
  have he1 : (1 : ℝ) / B ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h : 4 ≤ B := by
      unfold B cycleBudgetDen
      exact (Nat.le_mul_of_pos_right 4 (by positivity)).trans (Nat.le_mul_of_pos_right _ hW)
    have h : 2 ≤ B := (by decide : 2 ≤ 4).trans h
    exact_mod_cast h
  have hη : (1 / (B : ℝ)) * (k : ℝ)^2 + 2 * (1 / (B : ℝ)) * k ≤
      (1 / (W : ℝ)) / k := by
    have hKr : (k : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hK.trans (Nat.le_succ K)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hsq : (k : ℝ)^2 ≤ ((K : ℝ) + 1)^3 := by
      calc
        _ ≤ ((K : ℝ) + 1)^2 := by gcongr
        _ ≤ ((K : ℝ) + 1)^3 := pow_le_pow_right₀ hK1 (by decide)
    have hcub : (k : ℝ)^3 ≤ ((K : ℝ) + 1)^3 := by gcongr
    have hbase : (B : ℝ) = 4 * ((K : ℝ) + 1)^3 * W := by
      simp [B, cycleBudgetDen]
    field_simp
    rw [hbase]
    nlinarith [mul_le_mul_of_nonneg_left hsq hW'.le, mul_le_mul_of_nonneg_left hcub hW'.le]
  have hρbudget : (1 : ℝ) / R ≤ (1 / B) / 8 := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have h : B * 8 ≤ R := by simp [R, Nat.mul_comm]
    exact_mod_cast h
  have hFk : (1 : ℝ) / F ≤ ((1 / B) / 4)^k * (1 / B)^k := by
    rw [div_div, ← mul_pow, div_mul_div_comm, one_mul, div_pow, one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have hb4 : (B : ℝ) * 4 * B = 4 * (B : ℝ)^2 := by ring
    rw [hb4]
    rw [show (F : ℝ) = (4 * (B : ℝ)^2)^K by simp [F]]
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have h4B : (1 : ℝ) ≤ 4 * (B : ℝ)^2 := by
      calc
        1 ≤ (B : ℝ)^2 := one_le_pow₀ hB1
        _ ≤ 4 * (B : ℝ)^2 := by linarith [sq_nonneg (B : ℝ)]
    exact pow_le_pow_right₀ h4B hK
  have hρfactor : (k : ℝ) * (1 / R) ≤ 1 / (2 * F) := by
    have h : 2 * k * F ≤ R :=
      (Nat.mul_le_mul_right F (Nat.mul_le_mul_left 2 hK)).trans (Nat.le_add_left _ _)
    have h' : 2 * (k : ℝ) * F ≤ R := by exact_mod_cast h
    field_simp
    nlinarith
  have hfactor : (1 : ℝ) / (2 * F) ≤
      ((1 / B) / 4)^k * (1 / B)^k - k * (1 / R) := by
    have htwo : (1 : ℝ) / F = 2 * (1 / (2 * F)) := by field_simp
    linarith
  have hl : 4 / (1 / (B : ℝ)) ≤ (l : ℝ) := by simp [l]
  refine layered_cycle_removal_of_bounds hk (by positivity) he1 (by positivity) hη
    (by positivity) hρbudget ((by positivity : (0 : ℝ) < 1 / (2 * F)).trans_le hfactor)
    hl (szemeredi_bound_le R l hR) ?_ ?_ G
  · intro n hn
    rw [one_div_mul_eq_div, div_le_one hU']
    have hpow : n^k ≤ (l + 1)^K :=
      (Nat.pow_le_pow_left (hn.trans (Nat.le_succ l)) k).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hK)
    have hU : n^k ≤ U := by
      change n^k ≤ (l + 1)^K + 2 * F * (2 * (b + 1))^K
      exact hpow.trans (Nat.le_add_right _ _)
    exact_mod_cast hU
  · intro n
    have hU : 2 * F * (2 * (b + 1))^k ≤ U := by
      change _ ≤ (l + 1)^K + 2 * F * (2 * (b + 1))^K
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hK)).trans
        (Nat.le_add_left _ _)
    have hUreal : 2 * (F : ℝ) * (2 * ((b : ℝ) + 1))^k ≤ U := by exact_mod_cast hU
    calc
      1 / (U : ℝ) * (n : ℝ)^k ≤
          (1 / (2 * (F : ℝ) * (2 * ((b : ℝ) + 1))^k)) * (n : ℝ)^k :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hUreal) (by positivity)
      _ = (1 / (2 * (F : ℝ))) * ((n : ℝ) / (2 * ((b : ℝ) + 1)))^k := by
        rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (by positivity)

end Erdos361
