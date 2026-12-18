module

public import Erdos361.Exact.EighthRampWindowsRows
import Erdos361.Exact.EighthRampWindowsEarly
import Erdos361.Exact.EighthRampWindowsMiddle
import Erdos361.Exact.EighthRampWindowsLate
import Erdos361.Exact.EighthRampCeilingsPrime
import Erdos361.Exact.EighthRampPairSource
import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict window bounds above three eighths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row22 EighthRampWindows

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The excess over half in a pair of windows has order at least
eleven, or at least thirteen if the shorter slot supplies a tail. -/
private theorem eighth_ramp_half (D : EighthRampData U S P a s)
    {Y u v : ℝ} {y : ℕ → ℕ} {q : ℕ}
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + Y)
    (hq : q = 11 ∨ q = 13) (hshort : q = 13 → 2 * u - Y ≤ 1 - 2 * s) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 + Y / (2 * (q : ℝ)) := by
  have hP := D.hP
  have h420 := D.hD
  by_contra! hgt
  have hq₀ : (0 : ℝ) < q := by rcases hq with rfl | rfl <;> norm_num
  let δ := windowMass P Y u + windowMass P Y v - Y / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [div_pos hy.pos (by positivity : 0 < 2 * (q : ℝ))]
  have heven : ∀ᶠ n : ℕ in U, Even n :=
    h420.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  obtain ⟨e, b, A, B, T, V, θ, -, he, hodd, hquot, hb₀, hzero, -, -, -, -, hT, hV, -, hsat⟩ :=
    saturatedWindowPair_profile hP heven hy hu huv hbudget (δ := δ) (by dsimp only [δ]; ring) hδ
  have hmiss : ¬ e ∣ 420 := by
    intro hd
    obtain ⟨n, hn, hbn, -⟩ := (h420.and hsat).exists
    exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn)))
  have he₉ : e ≠ 9 := by
    intro h
    subst e
    exact eighth_ramp_nine_false D hy hu hbudget (by dsimp only [δ] at hδ; linarith) hT hV
      (hsat.mono fun _ hn => hn.2.1)
  have he₁₁ : q = 13 → e ≠ 11 := by
    intro hq' he'
    subst e
    have htail : LabelTail U S 11 0 (2 * u - Y) := by
      simpa only [add_zero] using labelTail_of_halfFullWindow (c := (0 : ZMod 11))
        hP.le_atTop (by decide) hy hT
          (hsat.mono fun _ hn => ⟨hn.2.1.orderDvd, hn.2.1.halfFull.1 0 hzero⟩)
    apply eighth_ramp_eleven D
    intro ε hε
    filter_upwards [htail ε hε] with n hn z hz hz'
    exact hn z hz ((mul_le_mul_of_nonneg_right (add_le_add (hshort hq') (le_refl ε))
      (Nat.cast_nonneg n)).trans hz')
  have hqe : q ≤ e := by
    by_contra! h
    rcases hq with rfl | rfl
    · interval_cases e <;> norm_num [Nat.odd_iff] at *
    · have h' := he₁₁ rfl
      interval_cases e <;> norm_num [Nat.odd_iff] at *
  have hmul := mul_le_mul_of_nonneg_right (show (q : ℝ) ≤ e by exact_mod_cast hqe)
    (show 0 ≤ 2 * δ by positivity)
  have hle := (le_div_iff₀ (show 0 < 2 * δ by positivity)).mp hquot
  have hδ' := (le_div_iff₀ (show 0 < 2 * (q : ℝ) by positivity)).mpr
    (show δ * (2 * (q : ℝ)) ≤ Y by nlinarith only [hmul.trans hle])
  exact hgt.not_ge (by dsimp only [δ] at hδ'; linarith)

/-- The closed small-scale range is covered by the 149 strict
moving-window comparisons. -/
theorem eighth_ramp_windows (D : EighthRampData U S P a s)
    (hp : ∀ {C lo : ℝ} {y : ℕ → ℕ} {Y : ℝ}, (C, lo) ∈ T7.rampCells ∨ (C = 5 / 12 ∧ lo = 0) →
      lo ≤ a → IsActualPeriod U S y Y → ∀ u v, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + Y →
      u + v - 3 * Y / 2 ≤ C → windowMass P Y u + windowMass P Y v ≤ Y / 2)
    (hlev : ∀ t, P t ≤ windowLev s t) (hl : 1 / 285 ≤ a) (hu : a ≤ 1 / 24) : False := by
  have cells := EighthRampWindows.join cells0 (EighthRampWindows.join cells8 cells18)
  refine cells U S P a s D.hP D.hS D.hl D.hu hl hu ⟨D.hm, hlev, hp, ?_⟩
  intro Y u v y q hy hu hv hbudget hq hgate
  rcases le_total u v with huv | hvu
  · exact eighth_ramp_half D hy hu huv hbudget hq
      (fun h => (hgate h).elim id fun hv' => by linarith)
  · rw [add_comm (windowMass P Y u)]
    exact eighth_ramp_half D hy hv hvu (by linarith) hq
      (fun h => (hgate h).elim (fun hu' => by linarith) id)

end Erdos361.Reciprocal
