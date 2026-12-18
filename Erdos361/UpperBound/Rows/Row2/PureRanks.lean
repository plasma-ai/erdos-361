module

public import Erdos361.UpperBound.Rows.Row2.Basic

import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Even-power ranks at the fixed cutoff -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row2

open Shared

private theorem repeated_sum {e : ℕ} (Q : Finset (ZMod e)) (k : ℕ) :
    sumFinset (fun _ : Fin k => Q) = k • Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sumFinset (fun _ : Fin k => Q) + Q = (k + 1) • Q
    rw [ih, add_nsmul, one_nsmul]

/-- A budgeted even power has a pullback quotient with the rounded half-word ranks. -/
theorem exists_even_power_quotient {F : AddSubmonoid ℕ} {n x T d h : ℕ} (hh : 1 ≤ h)
    (hn : n ∉ F) (hclass : d ∣ n) (heven : Even n) (hx : x ∈ F) (hx₀ : 0 < x)
    (hbudget : 2 * h * T + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧ ¬ e ∣ d ∧
      let R := rowResidues F x T
      let Q := R.image (ZMod.cast : ZMod x → ZMod e)
      (n : ZMod e) ∉ sumFinset (fun _ : Fin (2 * h) => Q) ∧
      Aperiodic (sumFinset (fun _ : Fin (2 * h) => Q)) ∧
      (∀ r : ZMod x, r ∈ sumFinset (fun _ : Fin (2 * h) => R) ↔
        (r.cast : ZMod e) ∈ sumFinset (fun _ : Fin (2 * h) => Q)) ∧
      R.card * e ≤ Q.card * x ∧
      2 * (h * Q.card) + 3 ≤ e + 2 * h ∧ (Even e → 2 * (h * Q.card) + 4 ≤ e + 2 * h) := by
  have : NeZero x := ⟨hx₀.ne'⟩
  let R := rowResidues F x T
  have hR : (0 : ZMod x) ∈ R := zero_mem_rowResidues F x T
  have hmiss : (n : ZMod x) ∉ sumFinset (fun _ : Fin (2 * h) => R) := by
    apply wordOmission F n x (2 * h) (fun _ => T) hn hx hx₀
    simpa [Finset.sum_const, nsmul_eq_mul] using hbudget
  obtain ⟨e, hex, he, hpull, haper, hpartial, -, hcap⟩ :=
    kneserZModQuotient x (2 * h) (fun _ => R) (by omega) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he.ne'⟩
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  have hzero : (0 : ZMod e) ∈ Q := Finset.mem_image.mpr ⟨0, hR, ZMod.cast_zero⟩
  have hmiss' := mt (hpull (n : ZMod x)).mpr hmiss
  rw [ZMod.cast_natCast hex] at hmiss'
  have heD : ¬ e ∣ d := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)] at hmiss'
    exact hmiss' ((OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hzero, by simp⟩)
  let H := sumFinset (fun _ : Fin h => Q)
  have hsum : sumFinset (fun _ : Fin (2 * h) => Q) = H + H := by
    dsimp [H]
    rw [repeated_sum, repeated_sum, show 2 * h = h + h by omega, add_nsmul]
  have hmissH : (n : ZMod e) ∉ H + H := hsum ▸ hmiss'
  have hhalf := halfWordZMod e n H hmissH
  have hsmall : h * Q.card ≤ H.card + (h - 1) := by
    have h₀ := (hpartial h (by omega) (by omega)).2
    change (∑ _ : Fin h, Q.card) ≤ H.card + (h - 1) at h₀
    simpa [Finset.sum_const, nsmul_eq_mul] using h₀
  have hrank (ho : Odd e) : 2 * (h * Q.card) + 3 ≤ e + 2 * h := by have := hhalf.1 ho; omega
  have hrankE (ho : Even e) : 2 * (h * Q.card) + 4 ≤ e + 2 * h := by have := hhalf.2 ho heven; omega
  have hrank' : 2 * (h * Q.card) + 3 ≤ e + 2 * h :=
    (Nat.even_or_odd e).elim (fun hh => (by omega : 2 * (h * Q.card) + 3 ≤ 2 * (h * Q.card) + 4).trans
      (hrankE hh)) hrank
  exact ⟨e, he, hex, heD, hmiss', haper, hpull, hcap ⟨0, by omega⟩, hrank', hrankE⟩

private theorem twelveRanks : ∀ (e : Fin 19) (r : Fin 5), ¬ e.val ∣ 4620 →
    12 * r.val + 3 ≤ e.val + 12 → (e.val % 2 = 0 → 12 * r.val + 4 ≤ e.val + 12) →
    8 * r.val ≤ e.val := by decide +kernel

/-- The finite twelfth word on multiples of `4620` has occupancy at most an eighth
of the period. -/
theorem twelfth_window_card {F : AddSubmonoid ℕ} {n x T : ℕ} (hn : n ∉ F) (hclass : 4620 ∣ n)
    (hx : x ∈ F) (hx₀ : 0 < x) (hbudget : 12 * T + 1 ≤ n + x) :
    8 * (rowResidues F x T).card ≤ x := by
  obtain ⟨e, he, -, heD, -, -, -, hcap, ho, hep⟩ := exists_even_power_quotient (h := 6) (by decide)
    hn hclass (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hclass)) hx hx₀ hbudget
  let r := ((rowResidues F x T).image (ZMod.cast : ZMod x → ZMod e)).card
  have ho' : 12 * r + 3 ≤ e + 12 := by dsimp [r]; omega
  have hep' (h : Even e) : 12 * r + 4 ≤ e + 12 := by have := hep h; dsimp [r]; omega
  have h₈ : 8 * r ≤ e := by
    by_contra! hh
    have hel : e < 19 := by omega
    have hr : r < 5 := by omega
    have hE (h : e % 2 = 0) : 12 * r + 4 ≤ e + 12 :=
      hep' (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
    exact hh.not_ge (twelveRanks ⟨e, hel⟩ ⟨r, hr⟩ heD ho' hE)
  have hmul : (8 * (rowResidues F x T).card) * e ≤ x * e := calc
    _ = 8 * ((rowResidues F x T).card * e) := by ring
    _ ≤ 8 * (r * x) := Nat.mul_le_mul_left 8 hcap
    _ = (8 * r) * x := by ring
    _ ≤ e * x := Nat.mul_le_mul_right x h₈
    _ = _ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul he

/-- The twelfth-word bound for a physical sample. -/
theorem twelfth_window {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U F P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (F n))
    (ha : 0 < a) (ht : 0 ≤ t) (hbudget : 12 * t ≤ 1 + a) : windowMass P a t ≤ a / 8 := by
  let x := fun n => leastPositive (F n)
  have hx := minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, -, hb, hord, hmass⟩ := inwardTrim U F P x a (fun n => n) 1 12
    (fun _ => t) hP.toIsProfile hx hone (by linarith only [ha]) (fun _ => ht)
    (by simpa [Finset.sum_const, nsmul_eq_mul] using hbudget)
  suffices h : 8 * windowMass P a t ≤ a by linarith only [h]
  apply le_of_tendsto_of_tendsto ((hmass 0).const_mul 8) hx.tendsto
  filter_upwards [hP.omits, hx.mem, hclass, hb] with n hn hxmem hclassₙ hbud
  have hs (i : Fin 12) : T i n = T 0 n := le_antisymm (hord i 0 le_rfl n) (hord 0 i le_rfl n)
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbud
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast twelfth_window_card hn hclassₙ.1 hxmem hclassₙ.2 hbud) (Nat.cast_nonneg n)

end Erdos361.Row2
