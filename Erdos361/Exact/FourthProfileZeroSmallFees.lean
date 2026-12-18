module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Rows.Row0Ranges.SmallRows
import all Erdos361.UpperBound.Rows.Row0Ranges.Fees
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.Rows.Row0Ranges.WordRanks
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The zero-fiber fee at equality

If the zero fibers leave too few holes, cyclic pairing or a surviving
run of sums produces a tail by the conductor threshold. Excluding
these tails suffices even for a profile with mass exactly one thirtieth.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0Ranges

open Certificates.SmallScale Shared

theorem fourth_gain_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hno : ∀ {e : ℕ} {c : ℚ}, conductor e = some c → ¬ LabelTail U S e 0 (c : ℝ))
    {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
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
  -- The sublinear error is absorbed by any positive relaxation of the ceiling.
  have hcontra (δ : ℝ) (hδ : δ ≤ c) (θ : ℕ → ℝ) (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
      (htail : ∀ᶠ n in U, ∀ z : ℕ, e ∣ z → δ * n + θ n ≤ z → z ∈ S n) : False := by
    apply hno hc
    intro ε hε
    filter_upwards [htail, hθ.eventually (gt_mem_nhds hε), hn0] with n hn h hn' z hz hz'
    have hp : (0 : ℝ) < n := by exact_mod_cast hn'
    exact hn z ((ZMod.natCast_eq_zero_iff z e).mp hz) (by
      linarith only [hz', (div_lt_iff₀ hp).mp h, mul_le_mul_of_nonneg_right hδ hp.le])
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

/-- **A word row at a fixed order**. Under the conductor exclusions, a word with
the `WordFacts` at a fixed order `e₀` and weighted rank eventually at most `R` has window
masses at most `y (R - fee)/e₀`: each window counts its labels in periods of `e₀`, less the
holes of its zero fiber, and the holes pay the fee `orderFee` (`fourth_gain_pair`), for
heights `t₁ ≤ u`, `t₂ ≤ v` and a period `y ≥ l`. -/
theorem fourth_fixed_order {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hno : ∀ {e : ℕ} {c : ℚ}, conductor e = some c → ¬ LabelTail U S e 0 (c : ℝ))
    {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {h k I : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {u v l : ℚ} (hu : t₁ ≤ u)
    (hv : t₂ ≤ v) (hl : 0 < l) (hly : l ≤ y) {e₀ : ℕ}
    (hfacts : ∀ᶠ n : ℕ in U, WordFacts (S n) n (Y n) e₀ h k I ⌊t₁ * n⌋₊ ⌊t₂ * n⌋₊) {R : ℕ}
    (hR : ∀ᶠ n : ℕ in U, h * (rowResidues (S n) e₀ ⌊t₁ * n⌋₊).card +
      k * (rowResidues (S n) e₀ ⌊t₂ * n⌋₊).card ≤ R) :
    h * windowMass P y t₁ + k * windowMass P y t₂ ≤
      y * (((R : ℝ) - orderFee u v l h k e₀) / e₀) := by
  classical
  have hU := hP.le_atTop
  have hy : 0 < y := hY.pos
  set T₁ : ℕ → ℕ := fun n => ⌊t₁ * n⌋₊ with hT₁def
  set T₂ : ℕ → ℕ := fun n => ⌊t₂ * n⌋₊ with hT₂def
  have hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t₁) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le ht₁))
  have hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 t₂) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le ht₂))
  have hm₁ := projectedPrefixLimit U S P Y y hP.toIsProfile hY T₁ t₁ hT₁
  have hm₂ := projectedPrefixLimit U S P Y y hP.toIsProfile hY T₂ t₂ hT₂
  obtain ⟨n₀, he0, -⟩ := hfacts.exists
  have he₀ : (0 : ℝ) < e₀ := by exact_mod_cast he0
  have hey₀ : ∀ᶠ n in U, e₀ ∣ Y n := hfacts.mono fun n hn => hn.2.1
  -- The normalized holes of the two zero fibers.
  have hYle : ∀ᶠ n in U, (Y n : ℝ) / n ≤ y + 1 :=
    (hY.tendsto.eventually (gt_mem_nhds (by linarith : y < y + 1))).mono fun _ h => h.le
  have hholes (T : ℕ → ℕ) : ∃ ζ : ℝ, 0 ≤ ζ ∧
      Tendsto (fun n => (windowHoles (S n) (Y n) e₀ (T n) 0 : ℝ) / n) U (𝓝 ζ) := by
    obtain ⟨ζ, hζ0, -, hζ⟩ := boundedTendsto U
        (fun n => (windowHoles (S n) (Y n) e₀ (T n) 0 : ℝ) / n) 0 (y + 1) (by
      filter_upwards [hYle, hU (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      refine ⟨by positivity, le_trans (div_le_div_of_nonneg_right ?_ hn'.le) hn⟩
      have : windowHoles (S n) (Y n) e₀ (T n) 0 ≤ Y n :=
        (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
      exact_mod_cast this)
    exact ⟨ζ, hζ0, hζ⟩
  obtain ⟨ζ₁, hζ₁0, hζ₁⟩ := hholes T₁
  obtain ⟨ζ₂, hζ₂0, hζ₂⟩ := hholes T₂
  -- The counts of the word at the rank bound `R`.
  have hlim : h * windowMass P y t₁ + k * windowMass P y t₂ + (h * ζ₁ + k * ζ₂) ≤
      y * (R / e₀) := by
    refine le_of_tendsto_of_tendsto (((hm₁.const_mul _).add (hm₂.const_mul _)).add
      ((hζ₁.const_mul _).add (hζ₂.const_mul _))) (hY.tendsto.mul_const _) ?_
    filter_upwards [hfacts, hR, hU (eventually_gt_atTop 0)] with n
      ⟨_, hey, _, _, _, _, _, _, hcnt⟩ hRn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hreal : ((h * (rowResidues (S n) (Y n) (T₁ n)).card +
        k * (rowResidues (S n) (Y n) (T₂ n)).card +
        (h * windowHoles (S n) (Y n) e₀ (T₁ n) 0 + k * windowHoles (S n) (Y n) e₀ (T₂ n) 0) :
          ℕ) : ℝ) ≤ ((R * (Y n / e₀) : ℕ) : ℝ) := by
      exact_mod_cast hcnt.trans (Nat.mul_le_mul_right _ hRn)
    push_cast at hreal
    rw [Nat.cast_div hey he₀.ne'] at hreal
    have := div_le_div_of_nonneg_right hreal hn'.le
    convert this using 1 <;> ring
  -- The holes pay the fee of the order.
  have hfee : (orderFee u v l h k e₀ : ℝ) * (y / e₀) ≤ h * ζ₁ + k * ζ₂ := by
    unfold orderFee
    rcases hc : conductor e₀ with _ | c
    · dsimp only
      rw [Rat.cast_zero, zero_mul]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) h) hζ₁0
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hζ₂0
      linarith
    have hp := fourth_gain_pair hP hno hY he0 hey₀ hc hT₁ hT₂ hζ₁ hζ₂ hu hv hl hly
    have hp₁ := fourth_gain_pair hP hno hY he0 hey₀ hc hT₁ hT₁ hζ₁ hζ₁ hu hu hl hly
    have hp₂ := fourth_gain_pair hP hno hY he0 hey₀ hc hT₂ hT₂ hζ₂ hζ₂ hv hv hl hly
    have hg₁ : (gainOne u l c : ℝ) * (y / e₀) ≤ ζ₁ := by
      rw [gainOne_eq_half]
      push_cast
      linarith
    have hg₂ : (gainOne v l c : ℝ) * (y / e₀) ≤ ζ₂ := by
      rw [gainOne_eq_half]
      push_cast
      linarith
    have hφ : 0 ≤ y / e₀ := div_nonneg hy.le he₀.le
    have hh₁ := mul_le_mul_of_nonneg_left hg₁ (Nat.cast_nonneg (α := ℝ) h)
    have hk₂ := mul_le_mul_of_nonneg_left hg₂ (Nat.cast_nonneg (α := ℝ) k)
    dsimp only
    unfold gain
    split_ifs with hk0
    · subst hk0
      push_cast
      linarith
    · push_cast
      rw [max_mul_of_nonneg _ _ hφ]
      refine max_le (by linarith) ?_
      have := mul_le_mul_of_nonneg_left hp
        (le_min (Nat.cast_nonneg h) (Nat.cast_nonneg k) : (0 : ℝ) ≤ min (h : ℝ) k)
      have := mul_le_mul_of_nonneg_right (min_le_left (h : ℝ) k) hζ₁0
      have := mul_le_mul_of_nonneg_right (min_le_right (h : ℝ) k) hζ₂0
      linarith
  calc (h : ℝ) * windowMass P y t₁ + k * windowMass P y t₂
      ≤ y * (R / e₀) - (orderFee u v l h k e₀ : ℝ) * (y / e₀) := by linarith
    _ = y * (((R : ℝ) - orderFee u v l h k e₀) / e₀) := by ring

end Erdos361.Row0Ranges
