module

public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.OrderNineReceiver
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row23.Small
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public import Erdos361.Exact.FifthsBridgeSmall

/-! # Full-budget pairs on the first ramp at equality -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

/-- The order-nine receiver at `11/26` contradicts excess anywhere on the ramp. -/
theorem fifths_bridge_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s Y u v C : ℝ} {y T V : ℕ → ℕ} {b : ZMod 9} {A B : Finset (ZMod 9)}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : P s = (5 * s - 1) / 11)
    (hy : IsActualPeriod U S y Y)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 u))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 v))
    (hv : v < 1) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b) (hb₀ : b ≠ 0)
    (hzero : 0 ∈ A) (hAB : A ⊆ B) (hcard : 2 * (A + B).card + 1 = 9)
    (hmiss : b ∉ (A + B) + (A + B))
    (hsat : ∀ᶠ n in U, SaturatedWindowPair (S n) n (y n) (T n) (V n) 9 A B)
    (hbudget : 2 * (u + v) ≤ 1 + Y) (hC : C < 1 - 11 / 26)
    (htail : ∀ c ∈ A + B, LabelTail U S 9 c C) : False := by
  have h₃ := h420.mono fun _ hn => (by decide : 3 ∣ 420).trans hn
  have h := profile_le_of_orderNineSaturatedPair Shared.sumsetGrowth hP hy hT hV hv h₃ hb hb₀
    hzero hAB hcard hmiss hsat hbudget hC htail
  have hbnd : (5 * s - 1) / 11 - 1 / 100000 < P s := by linarith
  exact hbnd.not_ge ((profile_monotone hP.toIsProfile (by linarith only [hs₁] : s ≤ 11 / 26)).trans
    (h.trans (by linarith only [hs₀])))

private theorem fifths_bridge_sorted {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s u v : ℝ} {q : ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : P s = (5 * s - 1) / 11)
    (hNo : ¬ LabelTail U S 11 0 (1 - 2 * s))
    (ha : 0 < a) (ha₁ : a ≤ 3 / 70) (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + a)
    (hq : q = 11 ∨ q = 13) (hshort : q = 13 → 2 * u - a ≤ 1 - 2 * s) :
    windowMass P a u + windowMass P a v ≤ a / 2 + a / (2 * (q : ℝ)) := by
  by_contra! hgt
  have hq₀ : (0 : ℝ) < q := by rcases hq with rfl | rfl <;> norm_num
  let δ := windowMass P a u + windowMass P a v - a / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [div_pos ha (by positivity : 0 < 2 * (q : ℝ))]
  have hy := leastPositive_actualPeriod hP ha
  have heven : ∀ᶠ n : ℕ in U, Even n :=
    h420.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  obtain ⟨e, b, A, B, T, V, θ, -, he, ho, horder, hb₀, hzero, hAB, hmiss, _, hcard, hT, hV, hθ, hsat⟩ :=
    saturatedWindowPair_profile hP heven hy hu huv hbudget (δ := δ) (by dsimp only [δ]; ring) hδ
  have hb := hsat.mono fun _ hn => hn.1
  have hdiv := not_dvd_of_label hb₀ hb h420
  have he₉ : e ≠ 9 := by
    intro h
    subst e
    have htail (c : ZMod 9) (hc : c ∈ A + B) : LabelTail U S 9 c (1 / 2 - a) := by
      apply labelTail_of_error hP.le_atTop hθ
      filter_upwards [hsat] with n hn z hz hcut
      have ht := mul_le_mul_of_nonneg_right (show u + v - 3 * a / 2 ≤ 1 / 2 - a by
        linarith only [hbudget]) (Nat.cast_nonneg n)
      exact hn.2.2 z (by rwa [hz]) (by linarith only [ht, hcut])
    exact fifths_bridge_nine hP h420 hs₀ hs₁ hex hy hT hV (by linarith only [hu, hbudget, ha₁])
      hb hb₀ hzero hAB hcard hmiss (hsat.mono fun _ hn => hn.2.1) hbudget
      (by linarith only [ha]) htail
  have he₁₁ : q = 13 → e ≠ 11 := by
    intro hq' he'
    subst e
    have htail : LabelTail U S 11 0 (2 * u - a) := by
      simpa only [add_zero] using labelTail_of_halfFullWindow (c := (0 : ZMod 11))
        hP.le_atTop (by decide) hy hT
          (hsat.mono fun _ hn => ⟨hn.2.1.orderDvd, hn.2.1.halfFull.1 0 hzero⟩)
    apply hNo
    intro ε hε
    filter_upwards [htail ε hε] with n hn z hz hcut
    exact hn z hz ((mul_le_mul_of_nonneg_right (add_le_add (hshort hq') (le_refl ε))
      (Nat.cast_nonneg n)).trans hcut)
  have hqe : q ≤ e := by
    have hodd := Nat.odd_iff.mp ho
    have he₁ : e ≠ 1 := by rintro rfl; exact hdiv (by decide)
    have he₃ : e ≠ 3 := by rintro rfl; exact hdiv (by decide)
    have he₅ : e ≠ 5 := by rintro rfl; exact hdiv (by decide)
    have he₇ : e ≠ 7 := by rintro rfl; exact hdiv (by decide)
    rcases hq with rfl | rfl
    · omega
    · have h' := he₁₁ rfl
      omega
  have hmul := mul_le_mul_of_nonneg_right (show (q : ℝ) ≤ e by exact_mod_cast hqe)
    (show 0 ≤ 2 * δ by positivity)
  have hle := (le_div_iff₀ (show 0 < 2 * δ by positivity)).mp horder
  have hδ' := (le_div_iff₀ (show 0 < 2 * (q : ℝ) by positivity)).mpr
    (show δ * (2 * (q : ℝ)) ≤ a by nlinarith only [hmul.trans hle])
  exact hgt.not_ge (by dsimp only [δ] at hδ'; linarith)

/-- **Full-budget pairs.** The full-budget pair costs at most `6a/11`. If one cutoff
also fits the short order-eleven ceiling, the bound improves to `7a/13`. -/
theorem fifths_bridge_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s u v : ℝ} {q : ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : P s = (5 * s - 1) / 11)
    (hNo : ¬ LabelTail U S 11 0 (1 - 2 * s))
    (ha : 0 < a) (ha₁ : a ≤ 3 / 70) (hu : 0 ≤ u) (hv : 0 ≤ v) (hbudget : 2 * (u + v) ≤ 1 + a)
    (hq : q = 11 ∨ q = 13) (hgate : q = 13 → 2 * u - a ≤ 1 - 2 * s ∨ 2 * v - a ≤ 1 - 2 * s) :
    windowMass P a u + windowMass P a v ≤ a / 2 + a / (2 * (q : ℝ)) := by
  rcases le_total u v with huv | hvu
  · exact fifths_bridge_sorted hP h420 hs₀ hs₁ hex hNo ha ha₁ hu huv hbudget hq
      (fun h => (hgate h).elim id fun hv' => by linarith)
  · rw [add_comm (windowMass P a u)]
    exact fifths_bridge_sorted hP h420 hs₀ hs₁ hex hNo ha ha₁ hv hvu (by linarith) hq
      (fun h => (hgate h).elim (fun hu' => by linarith) id)

end Erdos361.Reciprocal
