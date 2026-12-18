module

public import Erdos361.UpperBound.Rows.T3.PrefixLev
public import Erdos361.UpperBound.Shared.Window
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lev intervals at the left endpoint of the two bands -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A span less than twice the mass forces step and parameter one.
Adding one known member of scale t cannot put the target strictly
inside the resulting interval. -/
theorem two_band_left_short {c t : ℝ} {y : ℕ → ℕ} {h : ℕ} (hP : StandingProfile U S P a)
    (hc : 0 ≤ c) (hp : 0 < P c) (hw : c - a < 2 * P c)
    (hy : ∀ᶠ n in U, y n ∈ S n) (ht : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 t))
    (ht₁ : t < 1) (hh : 2 ≤ h)
    (hlo : (h : ℝ) * a + 2 * (c - a) - 2 * P c + t < 1)
    (hhi : 1 < (h : ℝ) * a + h * P c + t) : False := by
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hbc, _, hpack, _, _, _, hfill⟩ :=
    T3.prefixLevBlock hP hc hp
  have hprod : d * j ≤ 1 := by
    by_contra! h
    have h₂ : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h₂ hp.le, hw, hpack, hbc]
  have hd' := (Nat.le_mul_of_pos_right d hj).trans hprod
  have hj' := (Nat.le_mul_of_pos_left j hd).trans hprod
  obtain rfl : d = 1 := by omega
  obtain rfl : j = 1 := by omega
  have hmiss := T3.word_le hP (hfill h (by omega))
    (hy.mono fun _ h => ⟨h, Subsingleton.elim _ _⟩) ht ht₁
  norm_num at hpack hmiss
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  rcases hmiss with hmiss | hmiss
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hpack (sub_nonneg.mpr hh')]

/-- Round an interior point to the required residue to get an
actual period at the chosen scale. -/
private theorem two_band_left_period_of_fill {L R t : ℝ} {d : ℕ} {r : ZMod d}
    (hP : StandingProfile U S P a) (hd : 1 ≤ d) (ht : 0 < t) (hl : L < t) (hu : t < R)
    (hfill : ∀ lo hi : ℝ, L < lo → hi < R → ∀ᶠ n : ℕ in U,
      ∀ z : ℕ, (z : ZMod d) = r → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n) :
    ∃ y, IsActualPeriod U S y t := by
  let _ : NeZero d := ⟨by omega⟩
  let x (n : ℕ) := ⌊t * n⌋₊
  let y (n : ℕ) := x n + (r - (x n : ZMod d)).val
  have hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 t) := by
    apply tendsto_div_of_abs_sub_le hP.le_atTop (K := (d : ℝ) + 2)
    refine Eventually.of_forall fun n => ?_
    have h₁ := abs_le.mp (abs_floor_sub_le ht.le n)
    have h₂ : ((r - (x n : ZMod d)).val : ℝ) < d := by exact_mod_cast ZMod.val_lt _
    have h₃ := Nat.cast_nonneg (α := ℝ) (r - (x n : ZMod d)).val
    unfold y
    rw [Nat.cast_add]
    apply abs_le.mpr
    change -(2 : ℝ) ≤ (x n : ℝ) - t * n ∧ (x n : ℝ) - t * n ≤ 2 at h₁
    constructor <;> linarith
  refine ⟨y, ?_, hy, ht⟩
  obtain ⟨lo, hlo, hlt⟩ := exists_between hl
  obtain ⟨hi, hgt, hhi⟩ := exists_between hu
  filter_upwards [hfill lo hi hlo hhi, hy.eventually (Ioo_mem_nhds hlt hgt),
    hP.le_atTop (eventually_gt_atTop 0)] with n hn h hpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  apply hn (y n) _ ((lt_div_iff₀ hn').mp h.1).le ((div_lt_iff₀ hn').mp h.2).le
  simp [y]

/-- A shorter prefix of span at most five times its guaranteed mass.
All compatible multiples of the step miss one. When the parameter
is one, each interior point of the doubled interval is a period. -/
theorem two_band_left_lev {c p : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a)
    (hc : 0 ≤ c) (hp : 0 < p) (hm : p ≤ P c) (hw : c - a ≤ 5 * p) :
    ∃ (d k : ℕ) (v : ℝ), 1 ≤ d ∧ 1 ≤ k ∧ d * k ≤ 5 ∧ (d : ℝ) * k * p ≤ v ∧
      v ≤ c - a ∧ P (a + v) = P c ∧ (∃ y, IsActualPeriod U S y (a + v)) ∧
      (∀ h : ℕ, 2 * k ≤ h → d ∣ h →
        1 ≤ (h : ℝ) * a + 2 * (k : ℝ) * v - (k : ℝ) * (k + 1) * d * p ∨
        (h : ℝ) * a + (h - 2 * (k : ℝ)) * v + (k : ℝ) * (k + 1) * d * p ≤ 1) ∧
      (k = 1 → ∀ t : ℝ, 0 < t → 2 * a + 2 * v - 2 * d * p < t → t < 2 * a + 2 * d * p →
        ∃ z, IsActualPeriod U S z t) := by
  obtain ⟨d, k, ρ, y, b, hd, hk, hab, hbc, hmass, hpack, _, hb, hy, hfill⟩ :=
    T3.prefixLevBlock hP hc (hp.trans_le hm)
  have hlo : (d : ℝ) * k * p ≤ b - a :=
    (mul_le_mul_of_nonneg_left hm (by positivity)).trans hpack
  have hdk : d * k ≤ 5 := by
    by_contra! h
    have h₆ : (6 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h₆ hp.le, hlo, hbc, hw, hp]
  have hd₅ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hdiv : d ∣ 420 := by interval_cases d <;> decide
  refine ⟨d, k, b - a, hd, hk, hdk, hlo, by linarith, ?_, ?_, ?_, ?_⟩
  · rwa [show a + (b - a) = b by ring]
  · rw [show a + (b - a) = b by ring]
    exact ⟨y, hy.mono fun _ h => h.1, hb, ha.trans_le hab⟩
  · intro h hh hdh
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ := by
      filter_upwards [hS] with n hn
      rw [(ZMod.natCast_eq_zero_iff h d).mpr hdh, zero_mul]
      exact (ZMod.natCast_eq_zero_iff n d).mpr (hdiv.trans hn.1)
    have he := mul_le_mul_of_nonneg_left hm
      (by positivity : (0 : ℝ) ≤ (k : ℝ) * (k + 1) * d)
    by_contra! hbad
    obtain ⟨n, hn, hr, ho⟩ := ((hfill h hh 1 1 (by linarith only [he, hbad.1])
      (by linarith only [he, hbad.2])).and (hres.and hP.omits)).exists
    exact ho (hn n hr (by simp) (by simp))
  · rintro rfl t ht h₁ h₂
    have he := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) d)
    apply two_band_left_period_of_fill hP hd ht _ _ (hfill 2 (by decide))
    all_goals norm_num; linarith

end Erdos361.Reciprocal
