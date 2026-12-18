module

public import Erdos361.UpperBound.Rows.Row20.Small
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite reversal through the first minimum-scale interval -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open Shared

/-- The tripled-pair estimate, uniform over the integer windows up to the
anchor. The error is measured in units of the least positive element, including when
its limiting normalized scale is zero. -/
def TinyTripledGateAt (s : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      ramp s < P s → benchmark < P anchor → 0 ≤ a → a ≤ 1 / 135 →
      ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ u v : ℕ, u ≤ ⌊anchor * n⌋₊ → v ≤ ⌊anchor * n⌋₊ →
        3 * (u + v) + 1 ≤ n + leastPositive (S n) →
        ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) +
          ((rowResidues (S n) (leastPositive (S n)) v).card : ℝ) ≤
          (13 / 34 + η) * leastPositive (S n)

/-- The uniform tripled-pair estimate for every cutoff of the ramp. -/
def TinyTripledGate : Prop := ∀ s, left ≤ s → s ≤ right → TinyTripledGateAt s

private theorem finite_reverse_of_budget {S : AddSubmonoid ℕ} {n y T₀ T k : ℕ} {rate : ℝ}
    (hy : y ∈ S) (hy0 : 0 < y) (hT : T ≤ T₀) (hfit : k * y ≤ T)
    (hbudget : 2 * T + y ≤ (n + y - 1) / 3 + k * y)
    (hgate : ∀ u v : ℕ, u ≤ T₀ → v ≤ T₀ → 3 * (u + v) + 1 ≤ n + y →
      ((rowResidues S y u).card : ℝ) + ((rowResidues S y v).card : ℝ) ≤ rate * y) :
    (semigroupPrefixCard S T : ℝ) ≤ semigroupPrefixCard S (T - k * y) +
      (rate / 2) * ((k * y : ℕ) : ℝ) := by
  apply Row2.finite_reverse hy hy0 hfit
  intro i hi
  apply hgate _ _ ((Nat.sub_le _ _).trans hT) ((Nat.sub_le _ _).trans hT)
  have hleft := Nat.mul_le_mul_right y hi.le
  have hright := Nat.mul_le_mul_right y (show k - 1 - i ≤ k by omega)
  have hpair : i * y + (k - 1 - i) * y + y = k * y := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    congr 1
    omega
  have hdiv := Nat.div_add_mod (n + y - 1) 3
  omega

private theorem finite_remainder {S : AddSubmonoid ℕ} {n y T : ℕ} {η : ℝ}
    (hy : y ∈ S) (hy0 : 0 < y) (hη : 0 ≤ η)
    (hspan : (n + y - 1) / 3 ≤ 2 * T) (hfit : T + 2 * y ≤ (n + y - 1) / 3)
    (hgate : ∀ u v : ℕ, u ≤ T → v ≤ T → 3 * (u + v) + 1 ≤ n + y →
      ((rowResidues S y u).card : ℝ) + ((rowResidues S y v).card : ℝ) ≤ (13 / 34 + η) * y) :
    (semigroupPrefixCard S T : ℝ) ≤ semigroupPrefixCard S (n / 3 - T) +
      (13 / 34) / 2 * (2 * T - (n : ℝ) / 3 + (5 / 3 - 13 / 34) * y) + η / 2 * T + 2 := by
  let G := (n + y - 1) / 3
  let F := 2 * T - G + y
  let K := F / y + 1
  let W := K * y
  let r := W - F
  let d := (y - r + 1) / 2
  change G ≤ 2 * T at hspan
  change T + 2 * y ≤ G at hfit
  have hG := Nat.div_add_mod (n + y - 1) 3
  have hG' := Nat.mod_lt (n + y - 1) (by decide : 0 < 3)
  have hn := Nat.div_add_mod n 3
  have hn' := Nat.mod_lt n (by decide : 0 < 3)
  have hF : F + G = 2 * T + y := by dsimp [F]; omega
  have hW : F < W ∧ W ≤ F + y := by
    have hdiv := Nat.div_add_mod F y
    have hmod := Nat.mod_lt F hy0
    have hw : W = y * (F / y) + y := by dsimp [W, K]; ring
    omega
  have hWT : W ≤ T := by omega
  have hr : F + r = W := by dsimp [r]; omega
  have hry : r ≤ y := by omega
  have hd : y - r ≤ 2 * d ∧ 2 * d ≤ y - r + 1 := by dsimp [d]; omega
  have hK : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hW' : (K - 1) * y + y = W := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hK]
  have hu₀ : T - W ≤ n / 3 - T := by omega
  have hu₁ : T - d - (K - 1) * y ≤ n / 3 - T := by omega
  have hT₀ := finite_reverse_of_budget hy hy0 le_rfl (k := K) hWT
    (by change 2 * T + y ≤ G + W; omega) hgate
  have hT₁ := finite_reverse_of_budget hy hy0 (Nat.sub_le T d) (k := K - 1)
    (by omega) (by change 2 * (T - d) + y ≤ G + (K - 1) * y; omega) hgate
  have hT₂ := semigroupPrefixCard_le_add S (Nat.sub_le T d)
  have hT₂' : (semigroupPrefixCard S T : ℝ) ≤ semigroupPrefixCard S (T - d) + d := by
    have hTd : T - (T - d) ≤ d := by omega
    exact_mod_cast hT₂.trans (Nat.add_le_add_left hTd _)
  have hu₀' : (semigroupPrefixCard S (T - W) : ℝ) ≤ semigroupPrefixCard S (n / 3 - T) := by
    exact_mod_cast semigroupPrefixCard_mono S hu₀
  have hu₁' : (semigroupPrefixCard S (T - d - (K - 1) * y) : ℝ) ≤
      semigroupPrefixCard S (n / 3 - T) := by
    exact_mod_cast semigroupPrefixCard_mono S hu₁
  have hη₀ := mul_le_mul_of_nonneg_left (show (W : ℝ) ≤ T by exact_mod_cast hWT)
    (show 0 ≤ η / 2 by linarith)
  have hη₁ := mul_le_mul_of_nonneg_left
    (show (((K - 1) * y : ℕ) : ℝ) ≤ T by exact_mod_cast (show (K - 1) * y ≤ T by omega))
    (show 0 ≤ η / 2 by linarith)
  have hr' : (F : ℝ) + r = W := by exact_mod_cast hr
  have hW'' : (((K - 1) * y : ℕ) : ℝ) + y = W := by exact_mod_cast hW'
  have hd' : (2 : ℝ) * d ≤ y - (r : ℝ) + 1 := by
    have h : (2 : ℝ) * d + r ≤ y + 1 := by exact_mod_cast (show 2 * d + r ≤ y + 1 by omega)
    linarith
  have h₀ : (semigroupPrefixCard S T : ℝ) ≤ semigroupPrefixCard S (n / 3 - T) +
      (13 / 34) / 2 * F + (13 / 34) / 2 * r + η / 2 * T := by
    change _ ≤ _ + _ * (W : ℝ) at hT₀
    linarith
  have h₁ : (semigroupPrefixCard S T : ℝ) ≤ semigroupPrefixCard S (n / 3 - T) +
      (13 / 34) / 2 * F + (1 - 13 / 34) / 2 * ((y : ℝ) - r) + η / 2 * T + 1 := by
    linarith
  have hF' : (F : ℝ) + G = 2 * T + y := by exact_mod_cast hF
  have hG'' : (n : ℝ) + y ≤ 3 * G + 3 := by exact_mod_cast (show n + y ≤ 3 * G + 3 by omega)
  linarith [mul_le_mul_of_nonneg_left h₀ (by norm_num : 0 ≤ (1 - 13 / 34 : ℝ)),
    mul_le_mul_of_nonneg_left h₁ (by norm_num : 0 ≤ (13 / 34 : ℝ))]

/-- The two integer reverse arrangements give the tiny-scale remainder from the
uniform tripled-pair gate, even when the minimum scale tends to zero. -/
theorem tinyReverseRemainder_of_gate {s : ℝ} (hgate : TinyTripledGateAt s) : TinyReverseRemainderAt s := by
  intro U S P a hP hS hex hexA ha₀ ha₁
  let y (n : ℕ) := leastPositive (S n)
  let T (n : ℕ) := ⌊anchor * n⌋₊
  let N (n : ℕ) := n / 3
  have hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 a) := hP.scale
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 anchor) :=
    tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (by norm_num [anchor])))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (1 / 3)) := by
    apply tendsto_div_of_abs_sub_le (K := 1) hP.le_atTop
    filter_upwards with n
    have h₁ : (N n : ℝ) * 3 + (n % 3 : ℕ) = n := by
      exact_mod_cast (show N n * 3 + n % 3 = n by simpa [N, mul_comm] using Nat.div_add_mod n 3)
    have h₂ : ((n % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show n % 3 ≤ 2 by omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (n % 3)]
  obtain ⟨-, hq⟩ := Row2.sub_cutoff_limit hP.le_atTop hN hT (by norm_num [anchor])
  have hqP := profileAlongCutoffs U S P hP.toIsProfile (fun n => N n - T n) _ hq
  have hTP := profileAlongCutoffs U S P hP.toIsProfile T _ hT
  have hsmall := hy.eventually (gt_mem_nhds (show a < 1 / 100 by linarith))
  have htwo : Tendsto (fun n : ℕ => (2 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mono_left hP.le_atTop
  apply le_of_forall_pos_le_add
  intro ε hε
  have hfinite := hgate U S P a hP hS hex hexA ha₀ ha₁ ε hε
  have hb := (((hT.const_mul 2).sub (tendsto_const_nhds (x := (1 / 3 : ℝ)))).add
    (hy.const_mul (5 / 3 - 13 / 34))).const_mul (13 / 34 / 2)
  have hlimit := ((hqP.add hb).add (hT.const_mul (ε / 2))).add htwo
  have hcount := le_of_tendsto_of_tendsto hTP hlimit (by
    filter_upwards [hS, hfinite, hsmall, hP.le_atTop (eventually_ge_atTop 1000)] with n hSn hn hsmallN hn₀
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hyN : (y n : ℝ) < n / 100 := ((div_lt_iff₀ hn').mp hsmallN).trans_eq (by ring)
    have hnum : (1000 : ℝ) ≤ n := by exact_mod_cast hn₀
    have hTlo := (abs_le.mp (abs_floor_sub_le (show 0 ≤ anchor by norm_num [anchor]) n)).1
    have hThi := Nat.floor_le (mul_nonneg (show 0 ≤ anchor by norm_num [anchor]) (Nat.cast_nonneg n))
    change -(2 : ℝ) ≤ (T n : ℝ) - anchor * n at hTlo
    change (T n : ℝ) ≤ anchor * n at hThi
    have hspan : (n + y n - 1) / 3 ≤ 2 * T n := by
      have h : n + y n ≤ 6 * T n := by
        exact_mod_cast (show (n : ℝ) + y n ≤ 6 * T n by norm_num [anchor] at hTlo; linarith)
      omega
    have hfit : T n + 2 * y n ≤ (n + y n - 1) / 3 := by
      have h : 3 * T n + 6 * y n + 1 ≤ n := by
        exact_mod_cast (show 3 * (T n : ℝ) + 6 * y n + 1 ≤ n by norm_num [anchor] at hThi; linarith)
      omega
    have hc := finite_remainder (Row2.leastPositive_mem hSn.2) hSn.2 hε.le hspan hfit hn
    refine (div_le_div_of_nonneg_right hc hn'.le).trans_eq ?_
    dsimp [N]
    field_simp
    ring)
  norm_num [anchor] at hcount ⊢
  linarith

end Erdos361.Row20
