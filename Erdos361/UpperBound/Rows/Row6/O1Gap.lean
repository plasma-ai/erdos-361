module

public import Erdos361.UpperBound.General.ForbiddenScales
public import Erdos361.Certificates.Row6Mid.Holes
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Forbidden profile intervals in O1

The forbidden intervals exclude all mass between their endpoints. For family 2, the donor gaps
use the minimum of the three upper bounds on the inner cutoff. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A forbidden open interval has zero profile mass, including at its endpoints. -/
theorem profile_le_of_forbidden (hP : IsProfile U S P) {u v : ℝ} (huv : u ≤ v)
    (hF : ForbiddenInterval U S u v) : P v ≤ P u := by
  classical
  by_contra! hgt
  have huv' : u < v := lt_of_le_of_ne huv (fun h => by rw [h] at hgt; exact lt_irrefl _ hgt)
  set ε := min ((v - u) / 3) ((P v - P u) / 3) with hε
  have hε₀ : 0 < ε := lt_min (by linarith) (by linarith)
  have hεu : ε ≤ (v - u) / 3 := min_le_left _ _
  have hεp : ε ≤ (P v - P u) / 3 := min_le_right _ _
  have huv' : u + ε ≤ v - ε := by linarith
  have hF' := hF (u + ε) (v - ε) (by linarith) (by linarith)
  have hEq : (fun n => prefixDensity (S n) n (v - ε)) =ᶠ[U]
      (fun n => prefixDensity (S n) n (u + ε)) := by
    filter_upwards [hF'] with n hn
    have hL : ⌊(u + ε) * n⌋₊ ≤ ⌊(v - ε) * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv' (Nat.cast_nonneg n))
    have hEmpty : ((Finset.Ioc ⌊(u + ε) * n⌋₊ ⌊(v - ε) * n⌋₊).filter (· ∈ S n)) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzL, hzR⟩ := Finset.mem_Ioc.mp hzI
      have hzL' : (⌊(u + ε) * n⌋₊ : ℝ) + 1 ≤ z := by exact_mod_cast hzL
      have hzR' : (z : ℝ) ≤ ⌊(v - ε) * n⌋₊ := by exact_mod_cast hzR
      have hpos := Nat.floor_pos.mp (show 0 < ⌊(v - ε) * n⌋₊ by omega)
      exact hn z hzS ⟨(Nat.lt_floor_add_one _).le.trans hzL',
        hzR'.trans (Nat.floor_le (by linarith))⟩
    rw [prefixDensity, prefixDensity, semigroupPrefixCard_eq_add (S n) hL, hEmpty,
      Finset.card_empty, Nat.add_zero]
  have heq := tendsto_nhds_unique (hP.tendsto (u + ε)) ((hP.tendsto (v - ε)).congr' hEq)
  have h₁ := profile_sub_le hP (show u ≤ u + ε by linarith)
  have h₂ := profile_sub_le hP (show v - ε ≤ v by linarith)
  linarith

/-- The O1 family 2 gap before the arithmetic pullback. -/
theorem o1_forbidden_family2 (hP : StandingProfile U S P a) (ha : 0 < a)
    (hcap : WindowPairCap P a) (hexcess : 3 / 28 < P (37 / 84)) {K : ℕ} (hK : 1 ≤ K) :
    let s : ℝ := 37 / 84
    let δ : ℝ := 3 / 28 - K * a / 4
    let T := min s (min ((1 + (2 * K - 1) * a) / 4) ((K + 1) * a))
    ForbiddenInterval U S (1 - 2 * T - 2 * δ) (1 - 2 * s + 2 * δ) := by
  dsimp only
  set T := min (37 / 84 : ℝ) (min ((1 + (2 * (K : ℝ) - 1) * a) / 4) ((K + 1) * a))
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hT₀ : 0 ≤ T := le_min (by norm_num) (le_min (by nlinarith) (by nlinarith))
  have hTs : T ≤ 37 / 84 := min_le_left _ _
  have hT₂ : T ≤ ((K : ℝ) + 1) * a := (min_le_right _ _).trans (min_le_right _ _)
  have hT₃ : T ≤ (1 + (2 * (K : ℝ) - 1) * a) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  exact forbidden_family2 hP ha hcap hexcess hT₀ hTs (by linarith) hT₂ (by linarith)

/-- The O1 family 3 gap at the row cutoff, with `K = 5`. -/
theorem o1_forbidden_family3s (hP : StandingProfile U S P a) (_ha : 0 < a)
    (hcaps : Certificates.Row6Mid.ShortCaps U S P) (hexcess : 3 / 28 < P (37 / 84)) :
    ForbiddenInterval U S (max a (max (16 / 189) ((37 / 84 - a) / 5))) (3 / 35) := by
  refine forbiddenInterval_of_limitFree hP.le_atTop fun ζ hL hR => ?_
  have hζ₁ := (le_max_left a _).trans hL.le
  have hζ₂ := ((le_max_left (16 / 189 : ℝ) _).trans (le_max_right a _)).trans hL.le
  have hζ₃ := ((le_max_right (16 / 189 : ℝ) _).trans (le_max_right a _)).trans hL.le
  apply Certificates.Row6Mid.limitFree_family3s_short hP hcaps hexcess (K := 5)
    (by norm_num) (by norm_num) (by linarith)
  all_goals norm_num
  all_goals linarith

/-- The O1 family 3 reflected gap, with `K = 4`. -/
theorem o1_forbidden_family3t (hP : StandingProfile U S P a) (ha : 0 < a)
    (hcaps : Certificates.Row6Mid.ShortCaps U S P) (hexcess : 3 / 28 < P (37 / 84)) (j p : ℕ) :
    ForbiddenInterval U S (max a (max ((1 - 4 * a) / 9) ((4 / 7 - 2 * p * a) / (3 + 2 * j))))
      (min (16 / 147) ((2 / 3 - 2 * p * a) / (4 + 2 * j))) := by
  refine forbiddenInterval_of_limitFree hP.le_atTop fun ζ hL hR => ?_
  have hζ₁ := (le_max_left a _).trans hL.le
  have hζ₂ := ((le_max_left ((1 - 4 * a) / 9) _).trans (le_max_right a _)).trans hL.le
  have hζ₃ := ((le_max_right ((1 - 4 * a) / 9) _).trans (le_max_right a _)).trans hL.le
  have hζ₄ := hR.le.trans (min_le_left _ _)
  have hζ₅ := hR.le.trans (min_le_right _ _)
  rw [div_le_iff₀ (by positivity : 0 < (3 : ℝ) + 2 * j)] at hζ₃
  rw [le_div_iff₀ (by positivity : 0 < (4 : ℝ) + 2 * j)] at hζ₅
  apply Certificates.Row6Mid.limitFree_family3t_short hP ha hcaps hexcess (K := 4) (j := j)
    (p := p) (by norm_num) (by linarith)
  all_goals norm_num
  all_goals nlinarith

end Erdos361.Row6
