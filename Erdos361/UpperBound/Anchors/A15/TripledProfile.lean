module

public import Erdos361.UpperBound.Anchors.A15.TripledQuotient
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.PrimePowerTriples
import Erdos361.UpperBound.Rows.T6.TripleFibers
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Extracting a saturated actual quotient from a tripled-window excess -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A15

open Shared

/-- Outside order eight, a violating actual quotient saturates both rounded
rank bounds. The sets in the rank conditions are the images of the actual inputs. -/
def SaturatedTripledRanks (S : AddSubmonoid ℕ) (x e T V : ℕ) : Prop :=
  let X := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
  let Y := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
  e = 8 ∨ e ∈ deepTripledOrders ∧ e ≠ 9 ∧ e ≠ 27 ∧ e ≠ 39 ∧
    (X + Y).card = (e + 1) / 3 ∧ X.card + Y.card = (X + Y).card + 1

private theorem finite_violation_has_quotient {S : AddSubmonoid ℕ} {n x T V : ℕ}
    (hn : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hclass : 4620 ∣ n)
    (hbudget : 3 * (T + V) + 1 ≤ n + x)
    (hviol : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    ∃ e, e ≤ 54 ∧ ¬ e ∣ 4620 ∧ ActualTripledQuotient S n x e T V ∧ SaturatedTripledRanks S x e T V := by
  classical
  obtain ⟨e, hquot⟩ := exists_actualTripledQuotient hn hx hx₀ hbudget
  have hrecord := hquot
  obtain ⟨he₀, he, hmiss, haper, -⟩ := hrecord
  have : NeZero x := ⟨hx₀.ne'⟩
  have : NeZero e := ⟨he₀.ne'⟩
  let π := (ZMod.castHom he (ZMod e)).toAddMonoidHom
  let X := (rowResidues S x T).image π
  let Y := (rowResidues S x V).image π
  have hX : (0 : ZMod e) ∈ X := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x T, map_zero _⟩
  have hY : (0 : ZMod e) ∈ Y := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x V, map_zero _⟩
  change (n : ZMod e) ∉ tripled X Y at hmiss
  change Aperiodic (tripled X Y) at haper
  have heD : ¬ e ∣ 4620 := by
    intro hd
    have hb := (ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)
    rw [hb] at hmiss
    have hz : (0 : ZMod e) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX, 0, hY, by simp⟩
    have hz' : (0 : ZMod e) ∈ X + Y + (X + Y) := Finset.mem_add.mpr ⟨0, hz, 0, hz, by simp⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, hz', 0, hz, by simp⟩)
  have hXc := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective he) (rowResidues S x T)
  have hYc := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective he) (rowResidues S x V)
  simp only [ZMod.card] at hXc hYc
  have hcx : (e : ℝ) * (rowResidues S x T).card ≤ (X.card : ℝ) * x := by
    rw [mul_comm (e : ℝ)]
    exact_mod_cast hXc
  have hcy : (e : ℝ) * (rowResidues S x V).card ≤ (Y.card : ℝ) * x := by
    rw [mul_comm (e : ℝ)]
    exact_mod_cast hYc
  have hviol' : 179 * e < 500 * (X.card + Y.card) := by
    have h := mul_lt_mul_of_pos_left hviol (show (0 : ℝ) < e by exact_mod_cast he₀)
    have h' : (179 * (e : ℝ)) * x < (500 * ((X.card : ℝ) + Y.card)) * x := by
      linarith only [h, hcx, hcy]
    exact_mod_cast (lt_of_mul_lt_mul_right h' (Nat.cast_nonneg x))
  have hrank := tripled_rank_bounds ⟨0, hX⟩ ⟨0, hY⟩ haper hmiss
  have hstop : e ≤ 54 := by omega
  refine ⟨e, hstop, heD, hquot, ?_⟩
  rcases deepTripled_rank_saturated he₀ heD hrank.1 hrank.2 hviol' with he₈ | ⟨hord, hcore, hr⟩
  · exact Or.inl he₈
  · have hn₃ := (by decide : 3 ∣ 4620).trans hclass
    have h₉ : e ≠ 9 := by
      intro he
      subst e
      exact hmiss (no_order9_core (X + Y) hn₃ (by omega))
    have h₂₇ : e ≠ 27 := by
      intro he
      subst e
      exact hmiss (no_order27_core (X + Y) hn₃ (by omega))
    have h₃₉ : e ≠ 39 := by
      intro he
      subst e
      exact hmiss (no_order39_core (X + Y) hn₃ (by omega))
    exact Or.inr ⟨hord, h₉, h₂₇, h₃₉, hcore, hr⟩

/-- A strict excess at a budgeted pair on multiples of `4620` realizes the
trimmed finite samples and an eventually fixed actual quotient of order at
most 54. The conclusion records the exact ranks needed by the width checks. -/
theorem exists_actualTripled_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ht : 0 ≤ t) (htu : t ≤ u) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hviol : (179 / 500 : ℝ) * a < windowMass P a t + windowMass P a u) :
    ∃ (e : ℕ) (T V : ℕ → ℕ), e ≤ 54 ∧ ¬ e ∣ 4620 ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧ Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u) ∧
      Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
        U (𝓝 (windowMass P a t)) ∧
      Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
        U (𝓝 (windowMass P a u)) ∧
      ∀ᶠ n in U, T n ≤ V n ∧ 3 * (T n + V n) + 1 ≤ n + leastPositive (S n) ∧
        ActualTripledQuotient (S n) n (leastPositive (S n)) e (T n) (V n) ∧
        SaturatedTripledRanks (S n) (leastPositive (S n)) e (T n) (V n) ∧
        (179 / 500 : ℝ) * leastPositive (S n) <
          ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) +
            (rowResidues (S n) (leastPositive (S n)) (V n)).card := by
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ h => h.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let samples : Fin 6 → ℝ := ![t, u, t, u, t, u]
  have hnonneg (i : Fin 6) : 0 ≤ samples i := by
    fin_cases i <;> first | exact ht | exact ht.trans htu
  have hsum : (∑ i, samples i) ≤ 1 + a := by simp [samples, Fin.sum_univ_six]; linarith
  obtain ⟨W, -, hlim, hb, horder, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 6 samples
    hP.toIsProfile hx hone (by linarith) hnonneg hsum
  have hW (n : ℕ) (i j : Fin 6) (hij : samples i = samples j) : W i n = W j n :=
    le_antisymm (horder i j hij.le n) (horder j i hij.ge n)
  have hbud : ∀ᶠ n in U, 3 * (W 0 n + W 1 n) + 1 ≤ n + x n := by
    filter_upwards [hb] with n hn
    rw [Fin.sum_univ_six, hW n 2 0 rfl, hW n 3 1 rfl, hW n 4 0 rfl, hW n 5 1 rfl] at hn
    omega
  have hmass' := ((hmass 0).add (hmass 1)).sub (hx.tendsto.const_mul (179 / 500 : ℝ))
  have hbig := hmass'.eventually (lt_mem_nhds (sub_pos.mpr hviol))
  let good (n e : ℕ) := e ≤ 54 ∧ ¬ e ∣ 4620 ∧ ActualTripledQuotient (S n) n (x n) e (W 0 n) (W 1 n) ∧
    SaturatedTripledRanks (S n) (x n) e (W 0 n) (W 1 n)
  have hmassPos : ∀ᶠ n in U, (179 / 500 : ℝ) * (x n : ℝ) <
      ((rowResidues (S n) (x n) (W 0 n)).card : ℝ) + (rowResidues (S n) (x n) (W 1 n)).card := by
    filter_upwards [hbig, hP.le_atTop (eventually_gt_atTop 0)] with n hgt hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hgt' := sub_pos.mp hgt
    rwa [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hn'] at hgt'
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hx.mem, hbud, hmassPos] with n hn hno hmem hbu hv
    exact finite_violation_has_quotient hno hmem hn.2 hn.1 hbu hv
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hstop : ∀ᶠ n in U, eₙ n ≤ 54 := hgood.mono fun _ h => h.1
  obtain ⟨e, hel, hconst⟩ := boundedEventuallyConst U eₙ 54 hstop
  have hgood' : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, hgood] with n hc hg
    simpa only [hc] using hg
  refine ⟨e, W 0, W 1, hel, hgood'.exists.choose_spec.2.1, hlim 0, hlim 1, hmass 0, hmass 1, ?_⟩
  filter_upwards [hgood', hbud, hmassPos] with n hn hbu hm
  exact ⟨horder 0 1 htu n, hbu, hn.2.2.1, hn.2.2.2, hm⟩

end Erdos361.A15
