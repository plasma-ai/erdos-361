module

public import Erdos361.UpperBound.Rows.Row20.Small
import Erdos361.Exact.ElevenSideLeftSmallCaps
import Erdos361.Certificates.Row20SmallMesh.Data
import Erdos361.UpperBound.Anchors.A15.PureSixGates
import all Erdos361.UpperBound.Rows.Row20.Tiny
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Positive small scales on the left order-eleven ramp

At the anchor the finite reversals and the mesh use the sparse bound only
at two cutoffs below the left endpoint. The moving cutoff enters through
the exclusion of order-eleven cores in the finite window bounds.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open A15 Row20 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The two finite reversals above the residual prefix at one third minus the anchor. -/
private theorem tiny_remainder (hgate : ElevenLeftWindows U S (13 / 34))
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₁ : a ≤ 1 / 135) :
    P anchor - P (1 / 3 - anchor) ≤
      (13 / 34) * (2 * anchor - 1 / 3 + (5 / 3 - 13 / 34) / 135) / 2 := by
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
  have hb := (((hT.const_mul 2).sub (tendsto_const_nhds (x := (1 / 3 : ℝ)))).add
    (hy.const_mul (5 / 3 - 13 / 34))).const_mul (13 / 34 / 2)
  have hlimit := (hqP.add hb).add htwo
  have hcount := le_of_tendsto_of_tendsto hTP hlimit (by
    filter_upwards [hS, hgate, hsmall, hP.le_atTop (eventually_ge_atTop 1000)] with n hSn hn hsmallN hn₀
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
    have hc := finite_remainder (Row2.leastPositive_mem hSn.2) hSn.2 (le_refl (0 : ℝ)) hspan hfit
      (by simpa using hn)
    simp only [zero_div, zero_mul, add_zero] at hc
    refine (div_le_div_of_nonneg_right hc hn'.le).trans_eq ?_
    dsimp [N]
    field_simp
    ring)
  norm_num [anchor] at hcount ⊢
  linarith

/-- A positive limiting minimum permits inward trimming of the tripled pairs. -/
private theorem mesh_tripled (hcap : ElevenLeftWindows U S (3 / 8))
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a)
    (t u : ℝ) (ht : 0 ≤ t) (htA : t ≤ anchor) (hu : 0 ≤ u) (huA : u ≤ anchor)
    (hb : 3 * (t + u) ≤ 1 + a) :
    windowMass P a t + windowMass P a u ≤ 3 * a / 8 := by
  let x := fun n => leastPositive (S n)
  have hx := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let t' : Fin 6 → ℝ := ![t, u, t, u, t, u]
  have hne (i : Fin 6) : 0 ≤ t' i := by fin_cases i <;> first | exact ht | exact hu
  have hsum : ∑ i, t' i ≤ 1 + a := by simp [t', Fin.sum_univ_six]; linarith only [hb]
  obtain ⟨W, hW, -, hbud, hord, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 6 t'
    hP.toIsProfile hx hone (by linarith only [ha]) hne hsum
  rw [show 3 * a / 8 = 3 / 8 * a by ring]
  apply le_of_tendsto_of_tendsto ((hmass 0).add (hmass 1)) (hx.tendsto.const_mul (3 / 8))
  filter_upwards [hcap, hbud] with n hn hbn
  have heq (i j : Fin 6) (he : t' i = t' j) : W i n = W j n :=
    le_antisymm (hord i j he.le n) (hord j i he.ge n)
  rw [Fin.sum_univ_six] at hbn
  have hbn' : 3 * (W 0 n + W 1 n) + 1 ≤ n + leastPositive (S n) := by
    have h₂ := heq 2 0 rfl
    have h₃ := heq 3 1 rfl
    have h₄ := heq 4 0 rfl
    have h₅ := heq 5 1 rfl
    change W 0 n + W 1 n + W 2 n + W 3 n + W 4 n + W 5 n + 1 ≤
      n + leastPositive (S n) at hbn
    omega
  have ht' : W 0 n ≤ ⌊anchor * n⌋₊ := Nat.le_floor
    ((hW 0 n).trans (mul_le_mul_of_nonneg_right htA (Nat.cast_nonneg n)))
  have hu' : W 1 n ≤ ⌊anchor * n⌋₊ := Nat.le_floor
    ((hW 1 n).trans (mul_le_mul_of_nonneg_right huA (Nat.cast_nonneg n)))
  have hcmp := hn (W 0 n) (W 1 n) ht' hu' hbn'
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hcmp (Nat.cast_nonneg n)

/-- A maximizer with a positive small minimum cannot reach the ramp and
exceed the benchmark at the anchor. -/
theorem eleven_side_left_small {s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 83 / 280 < s) (hu : s < 3 / 10) (hm : P s = (3 * s - 3 / 10) / 11)
    (hex : benchmark < P anchor)
    (hsparse : ∀ t, 1 / 30 ≤ t → t ≤ s → P t ≤ sparseScore t)
    (ha : 0 < a) (har : a ≤ shortStart) : False := by
  apply hex.not_ge
  rcases le_total a (1 / 135) with hlo | hlo
  · have hprefix := hsparse (1 / 3 - anchor) (by norm_num [anchor])
      (by norm_num [anchor]; linarith)
    have hgate := eleven_side_left_caps_tiny hP hS hl.le hu.le hm hex ha hlo
    have hrem := tiny_remainder hgate hP hS hlo
    linarith only [tiny_score_lt, hprefix, hrem]
  · obtain ⟨k, d, price, hk, hd₀, hd₁, hbud, hprice, hq, hscore⟩ :=
      Erdos361.Certificates.Row20SmallMesh.cover a hlo har
    have hgate := eleven_side_left_caps_small hP hS hl.le hu.le hm hex ha hlo har
    have htrip := mesh_tripled hgate hP hS ha
    have hsix := smallMeshSixfold U S P a hP hS hlo har hex
    have hb := (Shared.profile_monotone hP.toIsProfile hq).trans
      (hsparse (1 / 30) le_rfl (by linarith))
    exact (smallMeshCell_profile_le hP ha hk hd₀ hd₁ hbud hprice hb htrip hsix).trans hscore

end Erdos361.Reciprocal
