module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.RepeatedSlots
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The saturated top triple and unit donors

Two steps shared by the large-minimum anchors of rows 4 and 22.

On multiples of 420, three copies of a cutoff `t` within the budget `3 t ≤ 1 + a` whose top
window carries more than `a/3` saturate the triple. Every member through `t n` then has a label
in the common support `A` of an order `e ≥ 8`, with `3 |A| = e + 1`, and each label is charged
its width `t - a` once per step `e`. So `8 P(t) ≤ 3 (t - a)`.

A short donor whose span is less than twice its mass has difference step and Lev parameter one,
so each of its blocks of arity `h ≥ 2` is an interval of consecutive members. -/

@[expose] public section

open Filter Topology

namespace Erdos361.T7

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The saturated top triple.** On multiples of 420, a cutoff `t ≤ 1` with `3 t ≤ 1 + a`
whose top window has mass above `a/3` has `8 P(t) ≤ 3 (t - a)`. -/
theorem prefix_le_of_saturated (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) {t : ℝ} (ht1 : t ≤ 1) (hbudget : 3 * t ≤ 1 + a)
    (hsat : a < 3 * windowMass P a t) : 8 * P t ≤ 3 * (t - a) := by
  classical
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  -- The cutoff lies above the scale, since the profile vanishes up to it.
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  have hat : a < t := by
    by_contra! h
    rw [windowMass, hzero t h, hzero (t - a) (by linarith)] at hsat
    linarith
  set tt : Fin 3 → ℝ := fun _ => t with httdef
  have htsum : ∑ i, tt i = 3 * t := by
    simp only [tt, Fin.sum_const, nsmul_eq_mul]
    norm_num
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P (fun n => leastPositive (S n)) a
    (fun n => n) 1 3 tt hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun _ => by simp only [tt]; linarith) (by rw [htsum]; exact hbudget)
  set δ := 3 * windowMass P a t - a with hδdef
  have hδ : 0 < δ := by linarith
  have hsum : ∑ i, windowMass P a (tt i) = a + δ := by
    simp only [tt, Fin.sum_const, nsmul_eq_mul, δ]
    push_cast
    ring
  obtain ⟨e, b, A, θ, he, -, hθ, hev, ⟨-, he8⟩, ⟨h0, hcardA, -, hnest⟩, -, -, hpure⟩ :=
    saturatedTriple U S P a (fun n => leastPositive (S n)) a δ tt T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  rw [htsum] at hpure
  -- The three supports coincide, so the common support has `3 |A| = e + 1`.
  have hA (i : Fin 3) : A i = A 0 :=
    Finset.Subset.antisymm (hnest i 0 le_rfl) (hnest 0 i le_rfl)
  rw [Fin.sum_univ_three, hA 1, hA 2] at hcardA
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have he8' : (8 : ℝ) ≤ e := by exact_mod_cast he8
  have hcard' : 3 * ((A 0).card : ℝ) = e + 1 := by
    exact_mod_cast (by omega : 3 * (A 0).card = e + 1)
  have hcard1 : (1 : ℝ) ≤ (A 0).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0 0⟩
  -- Below the cutoff, each label of the support is charged its width once per step `e`.
  have hbelow (t' : ℝ) (hat' : a ≤ t') (ht' : t' < t) : e * P t' ≤ (A 0).card * (t' - a) := by
    have hpack := mul_profile_le_of_support hP he (h0 0) (T := T 0) (τ := t) (t := t')
      (hTlim 0) (by linarith) ht' (by linarith) hθ (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 0⟩)
      hpure
    have hη : max 0 (t' - (1 - 3 * t + 2 * a + e * δ)) ≤ t' - a := by
      have : 0 ≤ e * δ := by positivity
      exact max_le (by linarith) (by linarith)
    rw [max_eq_right (by linarith : 0 ≤ t' - a)] at hpack
    nlinarith [mul_le_mul_of_nonneg_left hη (by linarith : (0 : ℝ) ≤ (A 0).card - 1)]
  -- Letting `t'` increase to `t` charges the whole prefix.
  have hmain : e * P t ≤ (A 0).card * (t - a) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set t' := max a (t - ε / e)
    have hat' : a ≤ t' := le_max_left _ _
    have ht' : t' < t := max_lt hat (by have := div_pos hε he'; linarith)
    have htt' : t - t' ≤ ε / e := by have := le_max_right a (t - ε / e); linarith
    have hsite := profile_sub_le hP.toIsProfile ht'.le
    have h := hbelow t' hat' ht'
    have hε' : e * (t - t') ≤ ε := by
      rw [le_div_iff₀ he'] at htt'
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hsite he'.le,
      mul_le_mul_of_nonneg_left (by linarith : t' - a ≤ t - a) (by linarith : (0 : ℝ) ≤ (A 0).card)]
  have h24 : e * (8 * P t) ≤ e * (3 * (t - a)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he8') (sub_nonneg.mpr hat.le)]
  exact le_of_mul_le_mul_left h24 he'

/-- **Unit donors.** If the short donor below a cutoff `c ≥ 0` has mass `p = P(c) > 0` and the
span bound `c - a < 2 p`, then its span limit `w` satisfies `p ≤ w ≤ c - a`, and for every arity
`h ≥ 2` the members eventually fill every integer between two endpoints whose scales are
`h a + 2 w - 2 p` and `h a + (h - 2) w + 2 p`. -/
theorem unitDonor_block (hP : StandingProfile U S P a) {c : ℝ} (hc : 0 ≤ c) (hp : 0 < P c)
    (hspan : c - a < 2 * P c) :
    ∃ w : ℝ, P c ≤ w ∧ w ≤ c - a ∧ ∀ h : ℕ, 2 ≤ h → ∃ A Z : ℕ → ℝ,
      Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * w - 2 * P c)) ∧
      Tendsto (fun n => Z n / n) U (𝓝 (h * a + (h - 2) * w + 2 * P c)) ∧
      ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n := by
  obtain ⟨w, d, j, ρ, -, hwt, hd, hj, hlow, -, -, hblock⟩ := shortDonor_levBlock hP hc hp
  have hdj : d * j < 2 := by
    have : ((d * j : ℕ) : ℝ) < 2 := by
      push_cast
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_right h hp.le]
    exact_mod_cast this
  have hd1 : d = 1 := by
    have := Nat.le_mul_of_pos_right d hj
    omega
  have hj1 : j = 1 := by
    have := Nat.le_mul_of_pos_left j hd
    omega
  subst hd1 hj1
  refine ⟨w, by simpa using hlow, hwt, fun h hh => ?_⟩
  obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h (by omega)
  refine ⟨A, Z, by convert hA using 2; push_cast; ring, by convert hZ using 2; push_cast; ring, ?_⟩
  filter_upwards [hfill] with n hn z hAz hzZ
  exact hn z (Subsingleton.elim _ _) hAz hzZ

/-- A unit block whose endpoint scales straddle `1` would put the target in its submonoid. -/
theorem one_le_or_le_one_of_unitBlock (hP : StandingProfile U S P a) {A Z : ℕ → ℝ} {α ζ : ℝ}
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) : 1 ≤ α ∨ ζ ≤ 1 :=
  one_le_or_le_one_of_block hP (d := 1) (c := 0) (Eventually.of_forall fun _ =>
    Subsingleton.elim _ _) hA hZ (hfill.mono fun _ hn z _ => hn z)

/-- **Inclusion and the site bound around one cutoff.** If `P(z₀) ≤ B`, then
`P(z) ≤ max B (B + z - z₀)` at every cutoff. -/
theorem profile_le_of_le {l : Filter ℕ} [l.NeBot] (hP : IsProfile l S P) {z₀ B : ℝ}
    (h₀ : P z₀ ≤ B) (z : ℝ) : P z ≤ max B (B + (z - z₀)) := by
  rcases le_total z z₀ with h | h
  · exact (profile_monotone hP h).trans (h₀.trans (le_max_left _ _))
  · have := profile_sub_le hP h
    exact le_max_of_le_right (by linarith)

end Erdos361.T7
