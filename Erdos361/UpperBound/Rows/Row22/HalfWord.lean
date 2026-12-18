module

public import Erdos361.UpperBound.Rows.Row22.RampCap
import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Erdos361.UpperBound.Rows.Row22.Ceilings
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The full-budget half-word rows on the order-eleven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Row22

open Shared

private theorem halfWord_sorted {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s Y u v : ℝ} {y : ℕ → ℕ} {q : ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha : 0 ≤ a) (hex : (4 * s - 3 / 5) / 11 < P s)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + Y)
    (hq : q = 11 ∨ q = 13) (hshort : q = 13 → 2 * u - Y ≤ 1 - 2 * s) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 + Y / (2 * (q : ℝ)) := by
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
    exact orderNine_false hP h420 hs₁ hs₂ ha hex hy hu hbudget (by dsimp only [δ] at hδ; linarith) hT hV
      (hsat.mono fun _ hn => hn.2.1)
  have he₁₁ : q = 13 → e ≠ 11 := by
    intro hq' he'
    subst e
    have htail : LabelTail U S 11 0 (2 * u - Y) := by
      simpa only [add_zero] using labelTail_of_halfFullWindow (c := (0 : ZMod 11))
        hP.le_atTop (by decide) hy hT
          (hsat.mono fun _ hn => ⟨hn.2.1.orderDvd, hn.2.1.halfFull.1 0 hzero⟩)
    apply not_labelTail_eleven hP hs₁ hs₂ hex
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

/-- Every budgeted pair has the order-eleven cap. One qualifying slot gives the stronger
order-thirteen cap. -/
theorem halfWord_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s Y u v : ℝ} {y : ℕ → ℕ} {q : ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha : 0 ≤ a) (hex : (4 * s - 3 / 5) / 11 < P s)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hbudget : 2 * (u + v) ≤ 1 + Y)
    (hq : q = 11 ∨ q = 13) (hgate : q = 13 → 2 * u - Y ≤ 1 - 2 * s ∨ 2 * v - Y ≤ 1 - 2 * s) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 + Y / (2 * (q : ℝ)) := by
  rcases le_total u v with huv | hvu
  · exact halfWord_sorted hP h420 hs₁ hs₂ ha hex hy hu huv hbudget hq
      (fun h => (hgate h).elim id fun hv' => by linarith)
  · rw [add_comm (windowMass P Y u)]
    exact halfWord_sorted hP h420 hs₁ hs₂ ha hex hy hv hvu (by linarith) hq
      (fun h => (hgate h).elim (fun hu' => by linarith) id)

end Erdos361.Row22
