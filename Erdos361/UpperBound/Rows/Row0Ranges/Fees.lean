module

public import Erdos361.Certificates.SmallScale.Rows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.Rows.Row0Ranges.Conductors
import Erdos361.UpperBound.Rows.Row0Ranges.WordRanks
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Hole fees of the zero fiber at the conductor orders

Take the zero fibers of two last windows of period `Y`, with
`e ∣ Y` an order of the conductor table, and let `ζ₁`, `ζ₂` be the normalized limits of their
holes. If the fibers together miss less than one period, cyclic pairing fills a zero tail from
`t₁ + t₂ - y`; if they miss less than half a period, the surviving run of sums fills a zero tail
from `t₁ + t₂ - 2y + e (ζ₁ + ζ₂)`. Either tail at most the ceiling `C_e` contradicts the strict
excess (`conductor_le`). Bounding the heights above by `u, v` and the period below by `l` gives
the joint fee `gainPair u v l C_e` (`gainPair_le_holes`); one window counted twice gives the
single fee `gainOne` (`gainOne_eq_half`). -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0Ranges

open Certificates.SmallScale

/-- The single fee is half the joint fee of a window paired with itself. -/
theorem gainOne_eq_half (w y c : ℚ) : gainOne w y c = gainPair w w y c / 2 := by
  unfold gainOne gainPair
  rw [show w + w - y = 2 * w - y by ring, show w + w - c = 2 * w - c by ring]
  split_ifs
  · norm_num
  · rw [← max_div_div_right (by norm_num : (0 : ℚ) ≤ 2), ← min_div_div_right (by norm_num)]
    congr 2
    · norm_num
    · norm_num
    · rcases eq_or_ne y 0 with rfl | hy
      · simp
      · field_simp

/-- A sequence with normalized limit `δ` is `δ n` up to a sublinear error. -/
private theorem tendsto_sub_mul_div {l : Filter ℕ} (hl : l ≤ atTop) {f : ℕ → ℝ} {δ : ℝ}
    (hf : Tendsto (fun n => f n / n) l (𝓝 δ)) :
    Tendsto (fun n => (f n - δ * n) / n) l (𝓝 0) := by
  have h := hf.sub (tendsto_const_nhds (x := δ))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [hl (eventually_gt_atTop 0)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- **The joint hole fee**. Under strict excess, the holes of the zero fibers of
two last windows through heights `t₁ ≤ u` and `t₂ ≤ v`, at an order `e ∣ Y` of the conductor
table and period `y ≥ l`, are at least `gainPair u v l C_e` periods of `e`. -/
theorem gainPair_le_holes {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {e : ℕ} (he : 0 < e) (hey : ∀ᶠ n in U, e ∣ Y n) {c : ℚ} (hc : conductor e = some c)
    {T₁ T₂ : ℕ → ℕ} {t₁ t₂ ζ₁ ζ₂ : ℝ}
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t₁))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 t₂))
    (hζ₁ : Tendsto (fun n => (windowHoles (S n) (Y n) e (T₁ n) 0 : ℝ) / n) U (𝓝 ζ₁))
    (hζ₂ : Tendsto (fun n => (windowHoles (S n) (Y n) e (T₂ n) 0 : ℝ) / n) U (𝓝 ζ₂))
    {u v l : ℚ} (hu : t₁ ≤ u) (hv : t₂ ≤ v) (hl : 0 < l) (hly : l ≤ y) :
    (gainPair u v l c : ℝ) * (y / e) ≤ ζ₁ + ζ₂ := by
  have hU := hP.le_atTop
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hy : 0 < y := hY.pos
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hζ₁0 : 0 ≤ ζ₁ := ge_of_tendsto hζ₁ (Eventually.of_forall fun n => by positivity)
  have hζ₂0 : 0 ≤ ζ₂ := ge_of_tendsto hζ₂ (Eventually.of_forall fun n => by positivity)
  -- The period of `e`, normalized.
  have hφ : Tendsto (fun n => ((Y n / e : ℕ) : ℝ) / n) U (𝓝 (y / e)) := by
    refine (hY.tendsto.div_const (e : ℝ)).congr' ?_
    filter_upwards [hey] with n hn
    rw [Nat.cast_div hn he'.ne', div_div, div_div, mul_comm]
  have hholes := hζ₁.add hζ₂
  have hn0 : ∀ᶠ n : ℕ in U, 0 < n := hU (eventually_gt_atTop 0)
  have hYpos : ∀ᶠ n in U, 0 < Y n := by
    filter_upwards [hY.tendsto.eventually (lt_mem_nhds hy)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  -- A zero tail from at most the ceiling contradicts the excess.
  have hcontra (δ : ℝ) (hδ : δ ≤ c) (θ : ℕ → ℝ) (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
      (htail : ∀ᶠ n in U, ∀ z : ℕ, e ∣ z → δ * n + θ n ≤ z → z ∈ S n) : False := by
    have := conductor_le hP hdiv hc hδ hθ htail
    linarith
  -- Each fiber holds at most one period.
  have hfib (n : ℕ) (T : ℕ) (hYn : 0 < Y n) (hen : e ∣ Y n) :
      (windowFiber (S n) (Y n) e T 0).card + windowHoles (S n) (Y n) e T 0 = Y n / e := by
    have := card_windowFiber_le_period (S := S n) (T := T) hYn he hen 0
    unfold windowHoles
    omega
  refine le_of_not_gt fun hlt => ?_
  unfold gainPair at hlt
  split_ifs at hlt with hcase
  · -- Cyclic pairing: the two fibers hold more than one period.
    have hcase' : (u : ℝ) + v - l ≤ c := by exact_mod_cast hcase
    push_cast at hlt
    have hev : ∀ᶠ n in U, windowHoles (S n) (Y n) e (T₁ n) 0 +
        windowHoles (S n) (Y n) e (T₂ n) 0 < Y n / e := by
      have hgap := (hφ.sub hholes).eventually
        (lt_mem_nhds (by linarith : (0 : ℝ) < y / e - (ζ₁ + ζ₂)))
      filter_upwards [hgap, hn0] with n hn hpos
      have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
      rw [← add_div, ← sub_div, lt_div_iff₀ hn', zero_mul, sub_pos] at hn
      exact_mod_cast hn
    have hlim : Tendsto (fun n => ((T₁ n : ℝ) + T₂ n + 1 - Y n) / n) U (𝓝 (t₁ + t₂ - y)) := by
      have h := ((hT₁.add hT₂).add ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left
        hU)).sub hY.tendsto
      rw [add_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      ring
    refine hcontra (t₁ + t₂ - y) (by linarith) _ (tendsto_sub_mul_div hU hlim) ?_
    filter_upwards [hY.mem, hey, hev, hYpos] with n hYn hen hevn hYn0
    intro z hz hzcut
    have hcard : Y n / e < (windowFiber (S n) (Y n) e (T₁ n) 0).card +
        (windowFiber (S n) (Y n) e (T₂ n) 0).card := by
      have := hfib n (T₁ n) hYn0 hen
      have := hfib n (T₂ n) hYn0 hen
      omega
    have hbudget : T₁ n + T₂ n < z + Y n := by
      have : (T₁ n : ℝ) + T₂ n + 1 ≤ z + Y n := by linarith
      exact_mod_cast this
    exact mem_of_halfFull_windowFibers hYn hYn0 he hen hcard
      (by rw [add_zero]; exact (ZMod.natCast_eq_zero_iff z e).mpr hz) hbudget
  · -- The surviving run: the two fibers miss less than half a period.
    have hcase' : ¬ ((u : ℝ) + v - l ≤ c) := by exact_mod_cast hcase
    push_cast at hlt
    rcases le_total (min (1 / 2 : ℝ) (2 - (u + v - c) / l)) 0 with hm | hm
    · rw [max_eq_left hm] at hlt
      linarith
    rw [max_eq_right hm] at hlt
    have hhalf : ζ₁ + ζ₂ < 1 / 2 * (y / e) :=
      hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hrun : ζ₁ + ζ₂ < (2 - (u + v - c) / l) * (y / e) :=
      hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    -- The tail begins strictly below the ceiling.
    have hδ : t₁ + t₂ - 2 * y + e * (ζ₁ + ζ₂) < c := by
      have h₁ : e * (ζ₁ + ζ₂) < (2 - (u + v - c) / l) * y := by
        have := mul_lt_mul_of_pos_left hrun he'
        rwa [show (e : ℝ) * ((2 - (u + v - c) / l) * (y / e)) = (2 - (u + v - c) / l) * y by
          field_simp] at this
      have h₂ : ((u : ℝ) + v - c) / l * y ≥ (u : ℝ) + v - c := by
        rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hl']
        exact mul_le_mul_of_nonneg_left hly (by linarith)
      nlinarith
    have hev : ∀ᶠ n in U, 2 * (windowHoles (S n) (Y n) e (T₁ n) 0 +
        windowHoles (S n) (Y n) e (T₂ n) 0) + 1 ≤ Y n / e := by
      have hgap := (hφ.sub (hholes.const_mul 2)).eventually
        (lt_mem_nhds (by linarith : (0 : ℝ) < y / e - 2 * (ζ₁ + ζ₂)))
      filter_upwards [hgap, hn0] with n hn hpos
      have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
      rw [← add_div, mul_div_assoc', ← sub_div, lt_div_iff₀ hn', zero_mul, sub_pos] at hn
      have : 2 * (windowHoles (S n) (Y n) e (T₁ n) 0 + windowHoles (S n) (Y n) e (T₂ n) 0) <
          Y n / e := by exact_mod_cast hn
      omega
    have hlim : Tendsto (fun n => ((T₁ n : ℝ) + T₂ n - 2 * Y n + 2 * e +
        e * ((windowHoles (S n) (Y n) e (T₁ n) 0 : ℝ) +
          windowHoles (S n) (Y n) e (T₂ n) 0)) / n) U
        (𝓝 (t₁ + t₂ - 2 * y + e * (ζ₁ + ζ₂))) := by
      have h := (((hT₁.add hT₂).sub (hY.tendsto.const_mul 2)).add
        ((tendsto_const_div_atTop_nhds_zero_nat (2 * e : ℝ)).mono_left hU)).add
        (hholes.const_mul (e : ℝ))
      rw [add_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      ring
    have hbelow := hlim.eventually (gt_mem_nhds hδ)
    refine hcontra c le_rfl (fun _ => 0) (by simp) ?_
    filter_upwards [hY.mem, hey, hev, hYpos, hbelow, hn0] with n hYn hen hevn hYn0 hbn hpos
    intro z hz hzcut
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_lt_iff₀ hn'] at hbn
    -- The least integers of the zero label in the two windows.
    let w (T : ℕ) : ℤ := (e : ℤ) * (((T : ℤ) - Y n) / e + 1)
    have hw (T : ℕ) : ((w T : ℤ) : ZMod e) = 0 ∧ (T : ℤ) - Y n < w T ∧
        w T ≤ (T : ℤ) - Y n + e := by
      have he'' : (0 : ℤ) < e := by exact_mod_cast he
      have hdiv := Int.mul_ediv_add_emod ((T : ℤ) - Y n) e
      have hlo := Int.emod_nonneg ((T : ℤ) - Y n) he''.ne'
      have hhi := Int.emod_lt_of_pos ((T : ℤ) - Y n) he''
      refine ⟨?_, ?_, ?_⟩
      · simp only [w, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      · simp only [w]
        linarith
      · simp only [w]
        linarith
    refine Shared.filledTails (S n) (Y n) e 2 ![T₁ n, T₂ n] ![0, 0] ![w (T₁ n), w (T₂ n)] hYn he
      hen (Or.inl rfl) (fun i => by fin_cases i <;> simpa using hw _) ?_ z ?_ ?_
    · simp only [↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · simpa [Fin.sum_univ_two] using (ZMod.natCast_eq_zero_iff z e).mpr hz
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h₁ := (hw (T₁ n)).2.2
      have h₂ := (hw (T₂ n)).2.2
      have hreal : ((w (T₁ n) + w (T₂ n) +
          e * ((windowHoles (S n) (Y n) e (T₁ n) 0 : ℤ) + windowHoles (S n) (Y n) e (T₂ n) 0) :
            ℤ) : ℝ) ≤ z := by
        have h₁' : ((w (T₁ n) : ℤ) : ℝ) ≤ (T₁ n : ℝ) - Y n + e := by exact_mod_cast h₁
        have h₂' : ((w (T₂ n) : ℤ) : ℝ) ≤ (T₂ n : ℝ) - Y n + e := by exact_mod_cast h₂
        have hz' : (c : ℝ) * n ≤ z := by simpa using hzcut
        push_cast
        linarith
      exact_mod_cast hreal

end Erdos361.Row0Ranges
