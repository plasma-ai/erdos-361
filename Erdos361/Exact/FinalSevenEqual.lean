module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.W33
import Erdos361.UpperBound.Rows.Row6.W33Donor
import Erdos361.UpperBound.Rows.Row6.W33Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equality at three sevenths for intermediate minima

The shortest prefix fits the sixfold budget without trimming.
Only step one survives reflection of the resulting intervals.
Fivefold sums and the reflected twofold gap leave only the upper
part of the last window. Its double restricts the middle window
and forces the minimum to be one eighth.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The repeated triples bound the shortest prefix and the last window. -/
private theorem final_seven_windows (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 420 ∣ n) (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133)
    (hm : P (3 / 7) = 3 / 28) :
    1 / 7 - a ≤ P (3 / 7 - 2 * a) ∧
      2 * (P (3 / 7) - P (3 / 7 - a)) + P (3 / 7 - 2 * a) ≤ a ∧
      P (3 / 7) ≤ a / 2 + (P (3 / 7) - P (3 / 7 - a)) / 2 + P (3 / 7 - 2 * a) := by
  have hV := Row6.twoTop_le_of_gates hP hd (s := 3 / 7)
    (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
  have hU := Row6.topMid_le_of_gates hP hd (s := 3 / 7) (r := 3 / 28 - 1 / 20000)
    (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith) hV
    (by linarith) (by linarith) (by intro h; linarith)
  simp only [windowMass, show (3 / 7 : ℝ) - a - a = 3 / 7 - 2 * a by ring] at hV hU
  exact ⟨by linarith, hV, by linarith⟩

/-- A full prefix through one seventh forces the minimum to be one
eighth when the quarter bound is attained at three sevenths. -/
theorem final_seven_equal_of_prefix (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 420 ∣ n) (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133)
    (hm : P (3 / 7) = 3 / 28) (hp : P (1 / 7) = 1 / 7 - a) :
    a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56 := by
  have hx := leastPositive_actualPeriod hP (by linarith)
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ le_rfl
  have hmono := profile_monotone hP.toIsProfile
  have h₇ := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 7) 0
    (bot := a) (top := 1 / 7) (b := a) (t := 1 / 7)
    (by linarith) (by linarith) (by linarith) (by linarith)
  norm_num at h₇
  have ha₀ : 1 / 8 ≤ a := by
    simp only [max_def] at h₇
    split_ifs at h₇ <;> linarith
  have hgap (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 7) :
      P (1 - k * a) ≤ P (1 - k * (1 / 7)) := by
    have hle : (k : ℝ) ≤ 7 := by exact_mod_cast hk'
    have hr := reflectRow hP.toIsProfile hP.omits hx hk 0
      (bot := a) (top := 1 / 7) (b := 1 - k * (1 / 7)) (t := 1 - k * a)
      (by linarith) (by linarith) (by linarith) (by
        linarith only [mul_le_mul_of_nonneg_left (show a ≤ 1 / 7 by linarith)
          (Nat.cast_nonneg (α := ℝ) k)])
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_self, max_self] at hr
    rw [max_eq_left (by linarith)] at hr
    rw [hp, hz] at hr
    linarith only [hr]
  have h₂ := hgap 2 (by decide) (by decide)
  have h₅ := hgap 5 (by decide) (by decide)
  have h₆ := hgap 6 (by decide) (by decide)
  have hg := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 5 / 14) (top := 1 / 2 - a) (by norm_num) (by linarith)
  norm_num at h₂ h₅ h₆ hg
  rw [show 2 * (1 / 2 - a) = 1 - 2 * a by ring] at hg
  obtain ⟨hfloor, hV, htop⟩ := final_seven_windows hP hd ha ha' hm
  have hshort : P (3 / 7 - 2 * a) = 1 / 7 - a := by
    linarith [hmono (show 1 / 7 ≤ 3 / 7 - 2 * a by linarith),
      hmono (show 3 / 7 - 2 * a ≤ 1 - 6 * a by linarith)]
  have hlast : a - 1 / 14 ≤ P (3 / 7) - P (1 / 2 - a) := by
    linarith [hmono (show 5 / 14 ≤ 1 - 5 * a by linarith),
      hmono (show 2 / 7 ≤ 3 / 7 - a by linarith)]
  have hr := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 2) 0
    (bot := 1 / 2 - a) (top := 3 / 7) (b := 1 / 7) (t := 2 * a)
    (by linarith) (by linarith) (by norm_num) (by linarith)
  norm_num at hr
  rw [max_eq_left (by linarith)] at hr
  have he : a = 1 / 8 := by
    linarith [profile_sub_le hP.toIsProfile (show 2 * a ≤ 2 / 7 by linarith),
      hmono (show 3 / 7 - a ≤ 1 - 5 * a by linarith)]
  rw [he] at hp hz
  exact ⟨he, by linarith⟩

/-- Reflect a block in the target class by `z ↦ n - d z`. Trim
both ends before applying the avoided-class bound. -/
private theorem final_seven_gap (hP : StandingProfile U S P a)
    {d : ℕ} (hd : 0 < d) {c : ZMod d} (hc : ∀ᶠ n : ℕ in U, (n : ZMod d) = c)
    {A Z : ℕ → ℝ} {α ζ u v : ℝ}
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hf : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = c →
      A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    (ha : ∀ n, 0 ≤ A n) (hu : 0 ≤ u) (huv : u ≤ v)
    (hlo : 1 - ζ ≤ d * u) (hhi : d * v ≤ 1 - α) : P v ≤ P u := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hone := tendsto_natCast_div_self hP.le_atTop
  have hL : Tendsto (fun n : ℕ => (((n : ℝ) - Z n) / d) / n) U (𝓝 ((1 - ζ) / d)) :=
    ((hone.sub hZ).div_const _).congr fun n => by ring
  have hH : Tendsto (fun n : ℕ => (((n : ℝ) - A n) / d) / n) U (𝓝 ((1 - α) / d)) :=
    ((hone.sub hA).div_const _).congr fun n => by ring
  have hav : ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod 1) = 0 →
      ((n : ℝ) - Z n) / d ≤ z → (z : ℝ) ≤ ((n : ℝ) - A n) / d → False := by
    filter_upwards [hf, hc, hP.omits] with n hn hres hnot z hz _ h₁ h₂
    rw [div_le_iff₀ hd'] at h₁
    rw [le_div_iff₀ hd'] at h₂
    have hzn : d * z ≤ n := by
      have h : ((d * z : ℕ) : ℝ) ≤ n := by
        rw [Nat.cast_mul, mul_comm]
        linarith [ha n]
      exact_mod_cast h
    have hmem := hn (n - d * z) (by
        rw [Nat.cast_sub hzn, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right d z),
          sub_zero, hres])
      (by rw [Nat.cast_sub hzn, Nat.cast_mul, mul_comm]; linarith)
      (by rw [Nat.cast_sub hzn, Nat.cast_mul, mul_comm]; linarith)
    have hsum := (S n).add_mem hmem (by simpa only [smul_eq_mul] using (S n).nsmul_mem hz d)
    rw [Nat.sub_add_cancel hzn] at hsum
    exact hnot hsum
  by_contra! h
  let ε := (P v - P u) / 3
  have hε : 0 < ε := by unfold ε; linarith
  have hε' : u + ε ≤ v - ε := by unfold ε; linarith [profile_sub_le hP.toIsProfile huv]
  have hu' : (1 - ζ) / d ≤ u := (div_le_iff₀ hd').mpr (by rwa [mul_comm])
  have hv' : v ≤ (1 - α) / d := (le_div_iff₀ hd').mpr (by rwa [mul_comm])
  have hb := Row6.mul_sub_le_of_avoid hP.toIsProfile one_pos (c := 0)
    (by linarith) hε' hL hH (by linarith) (by linarith) hav
  norm_num at hb
  have h₁ := profile_sub_le hP.toIsProfile (show u ≤ u + ε by linarith)
  have h₂ := profile_sub_le hP.toIsProfile (show v - ε ≤ v by linarith)
  unfold ε at *
  linarith

/-- The doubled block leaves a gap centered at `(1 - a - b) / 2`.
Reflect the two pieces beside the gap about this center and the
rest of the window about `(1 - b) / 2`. -/
private theorem final_seven_even (hP : StandingProfile U S P a)
    (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133) {b p : ℝ} {y : ℕ → ℕ}
    (hy : IsActualPeriod U S y b) (hp : 1 / 7 - a ≤ p)
    (hspan : 2 * p ≤ b - a) (hwidth : b - a ≤ 4 * p)
    (h₆ : 6 * a + 4 * (b - a) + 4 * p ≤ 1)
    (hgap : P (1 / 2 - b + 2 * p) ≤ P (1 / 2 - a - 2 * p)) :
    2 * (P (3 / 7) - P (3 / 7 - a)) ≤ b - 4 * p := by
  have hx := leastPositive_actualPeriod hP (by linarith)
  have hxy : IsActualPeriod U S (fun n => leastPositive (S n) + y n) (a + b) := by
    refine ⟨?_, (hP.scale.add hy.tendsto).congr fun n => ?_, by linarith⟩
    · filter_upwards [hx.mem, hy.mem] with n hx' hy'
      exact (S n).add_mem hx' hy'
    · rw [Nat.cast_add, add_div]
  have h₁ := reflectRow hP.toIsProfile hP.omits hxy (by decide : 1 ≤ 1) 1
    (bot := 3 / 7 - a) (top := 1 / 2 - a - 2 * p)
    (b := 1 / 2 - b + 2 * p) (t := 1 - b - 3 / 7)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have h₂ := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 1) 1
    (bot := 1 - b - 3 / 7) (top := 3 / 7) (b := 1 - b - 3 / 7) (t := 3 / 7)
    (by linarith) (by linarith) (by linarith) (by linarith)
  norm_num at h₁ h₂
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h₁
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h₂
  linarith

set_option maxHeartbeats 900000 in
/-- On multiples of 420 the quarter bound at three sevenths forces
the full first band of order seven throughout the sixfold range. -/
theorem final_seven_equal (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 420 ∣ n) (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133)
    (hm : P (3 / 7) = 3 / 28) :
    a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56 := by
  obtain ⟨hp, -, htop⟩ := final_seven_windows hP hd ha ha' hm
  set q := 3 / 7 - 2 * a with hq
  let ε := max 0 (2 * q - 3 * a)
  have hε : a + 3 * ε < 9 * P q := by
    unfold ε
    rcases max_choice 0 (2 * q - 3 * a) with h | h <;> rw [h] <;> linarith
  obtain ⟨y, γ, b, d, ρ, hd₁, hd₄, hab, hbq, hspan, hwidth, hy, hγ, hmem, hfill⟩ :=
    Row6.sixfoldDonorWithLoss hP hd (by linarith) (q := q) (by linarith)
      (by linarith) (le_max_left _ _) (le_max_right _ _) (by linarith) hε (by linarith)
  have hblock (h : ℕ) (hh : 2 ≤ h) :
      Tendsto (fun n => ((h * leastPositive (S n) + d * γ n : ℕ) : ℝ) / n) U
        (𝓝 (h * a + (2 * (b - a) - 2 * d * P q))) ∧
      Tendsto (fun n => (((h * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ)) / n) U
        (𝓝 (h * b - (2 * (b - a) - 2 * d * P q))) ∧
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ →
        ((h * leastPositive (S n) + d * γ n : ℕ) : ℝ) ≤ z →
        (z : ℝ) ≤ ((h * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ) → z ∈ S n := by
    refine ⟨((hP.scale.const_mul (h : ℝ)).add hγ).congr fun n => ?_,
      ((hy.const_mul (h : ℝ)).sub hγ).congr fun n => ?_, ?_⟩
    · push_cast
      ring
    · push_cast
      ring
    · filter_upwards [hfill h hh] with n hn z hz hA hZ
      refine hn z hz (by exact_mod_cast hA) ?_
      have : ((z + d * γ n : ℕ) : ℝ) ≤ ((h * y n : ℕ) : ℝ) := by
        push_cast at hZ ⊢
        linarith
      exact_mod_cast this
  have hres (h : ℕ) (hh : d ∣ h) (he : d ∣ 420) :
      ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ := by
    filter_upwards [hd] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (he.trans hn),
      (ZMod.natCast_eq_zero_iff h d).mpr hh, zero_mul]
  have hcap (h : ℕ) (hh : 2 ≤ h) (hh' : d ∣ h) (he : d ∣ 420) :
      1 ≤ h * a + (2 * (b - a) - 2 * d * P q) ∨
        h * b - (2 * (b - a) - 2 * d * P q) ≤ 1 := by
    obtain ⟨hA, hZ, hf⟩ := hblock h hh
    exact one_le_or_le_one_of_block hP (hres h hh' he) hA hZ hf
  interval_cases d
  · -- The sevenfold block ends at the target. Six terms exclude the excess above one seventh.
    push_cast at hspan hwidth
    have h₇ := hcap 7 (by decide) (by decide) (by decide)
    push_cast at h₇
    have he : b = 1 / 7 := by rcases h₇ with h | h <;> linarith
    obtain ⟨hA, hZ, hf⟩ := hblock 6 (by decide)
    have hg := final_seven_gap hP one_pos (hres 6 (by decide) (by decide)) hA hZ hf
      (fun _ => Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 7)
      (show 1 / 7 ≤ q by linarith) (by push_cast; linarith) (by push_cast; linarith)
    apply final_seven_equal_of_prefix hP hd ha ha' hm
    linarith [profile_monotone hP.toIsProfile (show 1 / 7 ≤ q by linarith)]
  · -- At step two the symmetric gap contradicts the sixfold upper endpoint.
    push_cast at hspan hwidth
    have h₆ := hcap 6 (by decide) (by decide) (by decide)
    push_cast at h₆
    have he : 6 * a + 4 * (b - a) + 4 * P q ≤ 1 := by rcases h₆ with h | h <;> linarith
    obtain ⟨hA, hZ, hf⟩ := hblock 2 le_rfl
    have hg := final_seven_gap hP (by decide : 0 < 2) (hres 2 (by decide) (by decide)) hA hZ hf
      (fun _ => Nat.cast_nonneg _) (u := 1 / 2 - a - 2 * P q) (v := 1 / 2 - b + 2 * P q)
      (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    have hy' : IsActualPeriod U S y b := ⟨hmem.mono fun _ hn => hn.1, hy, by linarith⟩
    have hh := final_seven_even hP ha ha' hy' hp hspan (by linarith) he hg
    linarith
  · -- At step three the sixfold block contains the target.
    push_cast at hspan
    have h₆ := hcap 6 (by decide) (by decide) (by decide)
    rcases h₆ with h | h <;> push_cast at h <;> linarith
  · -- The shortest prefix cannot fit step four.
    push_cast at hspan
    linarith

end Erdos361.Reciprocal
