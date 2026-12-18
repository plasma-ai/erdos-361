module

public import Erdos361.Exact.FourthProfileZeroData
import Erdos361.UpperBound.General.Windows
import all Erdos361.UpperBound.Rows.Row0.MixedWindow
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Packing four full slots and repeated short slots at equality -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Trim only the short slots, keeping the full prefix available for the order floor. -/
theorem fourth_zero_mixed (D : FourthZeroData U S P a) {t : ℝ} {h : ℕ}
    (ha₀ : 1 / 250 ≤ a) (ht : 0 ≤ t) (hh : 1 ≤ h)
    (hbudget : 4 * (7 / 30) + h * t ≤ 1 + a) :
    4 * windowMass P a (7 / 30) + h * windowMass P a t ≤ (1 + ((h : ℝ) + 2) / 64) * a := by
  classical
  have hP := D.hP
  have ha : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha
  let x := fun n => leastPositive (S n)
  let E₀ := fun n : ℕ => ⌊(7 / 30 : ℝ) * n⌋₊
  have hE₀le (n : ℕ) : 4 * E₀ n ≤ n := by
    have hfl := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 30) (Nat.cast_nonneg n))
    have hcast : ((4 * E₀ n : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast hcast
  have hE₀lim : Tendsto (fun n => (E₀ n : ℝ) / n) U (𝓝 (7 / 30)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall fun n => Shared.abs_floor_sub_le (by norm_num) n)
  let τ : ℕ → ℕ := fun n => n - 4 * E₀ n
  have hτ : Tendsto (fun n => (τ n : ℝ) / n) U (𝓝 (1 - 4 * (7 / 30))) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 8) hP.le_atTop
    refine Eventually.of_forall fun n => ?_
    have hfl := Shared.abs_floor_sub_le (α := 7 / 30) (by norm_num) n
    simp only [τ, Nat.cast_sub (hE₀le n)]
    push_cast
    rw [abs_le] at hfl ⊢
    constructor <;> linarith [hfl.1, hfl.2]
  let slots : Fin h → ℝ := fun _ => t
  obtain ⟨T, -, -, hTsum, hTmono, hTmass⟩ := Shared.inwardTrim U S P x a τ
    (1 - 4 * (7 / 30)) h slots hP.toIsProfile hy hτ (by linarith) (fun _ => ht)
    (by simp only [slots, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith)
  let i₀ : Fin h := ⟨0, hh⟩
  let Eⱼ := T i₀
  have hTeq (i : Fin h) (n : ℕ) : T i n = Eⱼ n :=
    le_antisymm (hTmono i i₀ le_rfl n) (hTmono i₀ i le_rfl n)
  have hmass₀ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hy E₀ _ hE₀lim
  have hmassⱼ : Tendsto (fun n => ((rowResidues (S n) (x n) (Eⱼ n)).card : ℝ) / n) U
      (𝓝 (windowMass P a t)) := hTmass i₀
  let Good := fun (e n : ℕ) => 0 < e ∧ e ∣ x n ∧
    Aperiodic ((4 : ℕ) • rowResidues (S n) e (E₀ n) + h • rowResidues (S n) e (Eⱼ n)) ∧
    (n : ZMod e) ∉ (4 : ℕ) • rowResidues (S n) e (E₀ n) + h • rowResidues (S n) e (Eⱼ n) ∧
    4 * (rowResidues (S n) e (E₀ n)).card + h * (rowResidues (S n) e (Eⱼ n)).card ≤ e + h + 2 ∧
    (rowResidues (S n) (x n) (E₀ n)).card * e ≤ (rowResidues (S n) e (E₀ n)).card * x n ∧
    (rowResidues (S n) (x n) (Eⱼ n)).card * e ≤ (rowResidues (S n) e (Eⱼ n)).card * x n
  have hgood : ∀ᶠ n in U, ∃ e, Good e n := by
    filter_upwards [hP.omits, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos), hTsum]
      with n hno hxn hxpos hsum
    change 0 < (x n : ℝ) / n at hxpos
    have hx0 : 0 < x n := by
      by_contra h'
      rw [Nat.eq_zero_of_not_pos h', Nat.cast_zero, zero_div] at hxpos
      exact lt_irrefl _ hxpos
    have hsum' : ∑ i, T i n = h * Eⱼ n := by
      simp only [hTeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum'] at hsum
    have := hE₀le n
    exact Row0.mixedWord_quotient hxn hx0 hno hh (by simp only [τ] at hsum; omega)
  let d (n : ℕ) := if hn : ∃ e, Good e n then hn.choose else 0
  have hd : ∀ᶠ n in U, Good (d n) n := by
    filter_upwards [hgood] with n hn
    rw [show d n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hfloor := D.hfloorEv (e := d) ha₀ hy (by linarith) (by
    filter_upwards [hd] with n hn
    obtain ⟨he, hdvd, haper, hmiss, -⟩ := hn
    let A := rowResidues (S n) (d n) (E₀ n)
    have hfour : (4 : ℕ) • A = (A + A) + (A + A) := by
      change (2 + 2 : ℕ) • A = _
      rw [add_nsmul, two_nsmul]
    have hmiss₄ : (n : ZMod (d n)) ∉ (A + A) + (A + A) := by
      rw [← hfour]
      have hz := zero_mem_rowResidues (S n) (d n) (Eⱼ n)
      exact fun hmem => hmiss (Finset.mem_add.mpr
        ⟨_, hmem, 0, Row0.zero_mem_nsmul hz h, add_zero _⟩)
    have haper₄ : Aperiodic ((A + A) + (A + A)) := by
      rw [← hfour]
      exact Shared.Aperiodic.of_add haper
    exact ⟨he, hdvd, hmiss₄, haper₄⟩)
  have hlarge : ∀ᶠ n in U, ∃ e, 64 ≤ e ∧ Good e n :=
    (hfloor.and hd).mono fun n hn => ⟨d n, hn⟩
  have hle : ∀ᶠ n in U, 4 * (((rowResidues (S n) (x n) (E₀ n)).card : ℝ) / n) +
      h * (((rowResidues (S n) (x n) (Eⱼ n)).card : ℝ) / n) ≤
        (1 + ((h : ℝ) + 2) / 64) * ((x n : ℝ) / n) := by
    filter_upwards [hlarge, hP.le_atTop (eventually_gt_atTop 0)] with n ⟨e, he, _, _, _, _,
      hrank, hc₀, hcⱼ⟩ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set c₀ := (rowResidues (S n) (x n) (E₀ n)).card
    set cⱼ := (rowResidues (S n) (x n) (Eⱼ n)).card
    have hmul : ((4 * c₀ + h * cⱼ : ℕ) : ℝ) * e ≤ ((e + h + 2 : ℕ) : ℝ) * x n := by
      have hnat : (4 * c₀ + h * cⱼ) * e ≤ (e + h + 2) * x n := by
        calc
          _ = 4 * (c₀ * e) + h * (cⱼ * e) := by ring
          _ ≤ 4 * ((rowResidues (S n) e (E₀ n)).card * x n) +
              h * ((rowResidues (S n) e (Eⱼ n)).card * x n) :=
            Nat.add_le_add (Nat.mul_le_mul_left 4 hc₀) (Nat.mul_le_mul_left h hcⱼ)
          _ = (4 * (rowResidues (S n) e (E₀ n)).card +
              h * (rowResidues (S n) e (Eⱼ n)).card) * x n := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hrank
      exact_mod_cast hnat
    push_cast at hmul
    have he' : (64 : ℝ) ≤ e := by exact_mod_cast he
    have hh' : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hx' : (0 : ℝ) ≤ x n := Nat.cast_nonneg _
    have hc : 4 * (c₀ : ℝ) + h * cⱼ ≤ (1 + ((h : ℝ) + 2) / 64) * x n := by
      rcases le_or_gt (4 * (c₀ : ℝ) + h * cⱼ) (x n) with hle | hgt
      · nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr he')]
    calc
      _ = (4 * (c₀ : ℝ) + h * cⱼ) / n := by ring
      _ ≤ (1 + ((h : ℝ) + 2) / 64) * x n / n := div_le_div_of_nonneg_right hc hn'.le
      _ = _ := by ring
  have hlim := le_of_tendsto_of_tendsto ((hmass₀.const_mul 4).add (hmassⱼ.const_mul (h : ℝ)))
    (hy.tendsto.const_mul _) hle
  exact hlim

/-- The one-short-slot bound for the exterior comparisons. -/
theorem fourth_zero_strict_mixed (D : FourthZeroData U S P a) {t : ℝ}
    (ha₀ : 1 / 250 ≤ a) (ht₀ : 0 ≤ t) (_ht₁ : t ≤ 7 / 30)
    (hbudget : 4 * (7 / 30) + t < 1 + a) :
    4 * windowMass P a (7 / 30) + windowMass P a t ≤ 67 * a / 64 := by
  have h := fourth_zero_mixed (h := 1) D ha₀ ht₀ le_rfl (by simpa using hbudget.le)
  push_cast at h
  linarith

/-- The repeated-short-slot bound for the central comparisons. -/
theorem fourth_zero_ordinary_mixed {j h : ℕ} (D : FourthZeroData U S P a)
    (ha : 11 / 1000 ≤ a) (_hu : a ≤ 2 / 45) (hh : 1 ≤ h) (hslot : (j : ℝ) * a ≤ 7 / 30)
    (hbudget : 4 * (7 / 30) + h * (7 / 30 - j * a) ≤ 1 + a) :
    4 * windowMass P a (7 / 30) + h * windowMass P a (7 / 30 - j * a) ≤
      (1 + ((h : ℝ) + 2) / 64) * a :=
  fourth_zero_mixed D (by linarith) (sub_nonneg.mpr hslot) hh hbudget

end Erdos361.Reciprocal
