module

public import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Erdos361.UpperBound.Rows.Row4.LevPrefix
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The half-word cap on multiples of 4620

A violating pair at order nine gives a zero-label tail from at most `1/3`, contrary to the
order-nine ceiling. Every other possible odd order is at least thirteen, giving the `7/13`
full-budget cap of the small window cells. The same argument works at any actual period of
scale below one. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row4

/-- At order nine the short slot of a saturated pair forces a zero-label tail from `7/20`. -/
theorem not_nineSaturatedPair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y u v : ℝ} {y L R : ℕ → ℕ} {A B : Finset (ZMod 9)} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hH : 1 / 12 < P (23 / 60)) (hy : IsActualPeriod U S y Y)
    (hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 u))
    (hR : Tendsto (fun n => (R n : ℝ) / n) U (𝓝 v)) (hv : v < 1)
    (hbud : 2 * (u + v) ≤ 1 + Y)
    (hsat : ∀ᶠ n in U, SaturatedWindowPair (S n) n (y n) (L n) (R n) 9 A B) : False := by
  have hRn : ∀ᶠ n in U, R n ≤ n := by
    filter_upwards [hR.eventually (gt_mem_nhds hv), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hn₀
    have h := (div_lt_one (Nat.cast_pos.mpr hn₀)).mp hn
    exact_mod_cast h.le
  obtain ⟨-, -, hlo, htail⟩ := orderNine_saturatedPair_bounds hP hy hL hR
    (h420.mono fun _ hn => (by norm_num : 3 ∣ 420).trans hn) hRn hsat hbud
  apply not_zeroTail hP h420 hH (Or.inr (Or.inl ⟨rfl, rfl⟩))
  intro ε hε
  filter_upwards [htail ε hε] with n hn z hz hcut
  exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith [hy.pos]) (Nat.cast_nonneg n)).trans hcut)

/-- **The full-budget half-word cap.** Under excess at `23/60` on multiples of `4620`,
two windows whose doubled word is within budget have mass at most `7Y/13`. -/
theorem halfWord_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y u v : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) (hH : 1 / 12 < P (23 / 60)) (hy : IsActualPeriod U S y Y)
    (hY : Y < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) :
    windowMass P Y u + windowMass P Y v ≤ 7 * Y / 13 := by
  have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hEven : ∀ᶠ n : ℕ in (U : Filter ℕ), Even n := h4620.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4620).trans hn)
  have hpair {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) :
      windowMass P Y u + windowMass P Y v ≤ 7 * Y / 13 := by
    by_contra! hgt
    let δ := windowMass P Y u + windowMass P Y v - Y / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith [hy.pos]
    have hmass : windowMass P Y u + windowMass P Y v = Y / 2 + δ := by dsimp [δ]; ring
    obtain ⟨e, b, A, B, L, R, θ, -, he, heOdd, heb, hb₀, -, -, -, -, -, hL, hR, -, hsat⟩ :=
      saturatedWindowPair_profile hP hEven hy hu huv hbud hmass hδ
    have hmiss : ¬ e ∣ 4620 := by
      intro hd
      obtain ⟨n, hn, hbn, -⟩ := (h4620.and hsat).exists
      exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn)))
    have he₁₃ : 13 ≤ e := by
      by_contra! hlt
      have hsmall : ∀ j : Fin 13, j.val % 2 = 1 → ¬j.val ∣ 4620 → j.val = 9 := by
        decide +kernel
      have he₉ : e = 9 := hsmall ⟨e, hlt⟩ (Nat.odd_iff.mp heOdd) hmiss
      subst e
      exact not_nineSaturatedPair hP h420 hH hy hL hR (by linarith) hbud
        (hsat.mono fun _ hn => hn.2.1)
    have he' : (13 : ℝ) ≤ e := by exact_mod_cast he₁₃
    have hδ' := (le_div_iff₀ (by positivity : 0 < 2 * δ)).mp heb
    have hmul := mul_le_mul_of_nonneg_right he' (show 0 ≤ 2 * δ by positivity)
    dsimp [δ] at hmul
    linarith only [hmul.trans hδ', hgt]
  rcases le_total u v with huv | hvu
  · exact hpair hu huv hbud
  · rw [add_comm]
    exact hpair hv hvu (by linarith)

end Erdos361.Row4
