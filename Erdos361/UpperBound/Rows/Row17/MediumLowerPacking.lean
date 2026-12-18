module

public import Erdos361.UpperBound.Rows.Row17.MediumLowerCutoffs
public import Erdos361.UpperBound.Rows.Row17.MediumLowerFinite
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Limits of finite progression counts and triple charges -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row17

open A10 (mixedLabels)

/-- Projected phase counts are bounded by the quotient support fraction of one period. -/
theorem phase_le_of_card {e n x k d : ℕ} (he : 0 < e) (h : d * e ≤ k * x) :
    (d : ℝ) / n ≤ (k : ℝ) / e * ((x : ℝ) / n) := by
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [le_div_iff₀ heR]
  exact_mod_cast h

/-- A projection to a fixed finite modulus has eventually constant support rank. -/
theorem forall_card_const {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    (x T : ℕ → ℕ) (e : ℕ) [NeZero e] :
    ∃ k, ∀ᶠ n in U, (mixedLabels (S n) (x n) (T n) e).card = k := by
  obtain ⟨k, _, hk⟩ := Shared.boundedEventuallyConst U
    (fun n => (mixedLabels (S n) (x n) (T n) e).card) e
    (Eventually.of_forall fun n => (Finset.card_le_univ _).trans_eq (ZMod.card e))
  exact ⟨k, hk⟩

/-- The basic two-top, one-middle bound converges as the mixed index grows. -/
theorem lowerMixed_large_phase {S : AddSubmonoid ℕ} {n x T₀ T₁ e : ℕ}
    (hr : LowerMixedRanks S n x T₀ T₁ e) :
    2 * (((rowResidues S x T₀).card : ℝ) / n) + ((rowResidues S x T₁).card : ℝ) / n ≤
      (1 + 1 / (e : ℝ)) * ((x : ℝ) / n) := by
  obtain ⟨_, he, _, _, hK, h₀, h₁⟩ := hr
  let k := (mixedLabels S x T₀ e).card
  let j := (mixedLabels S x T₁ e).card
  have hR : 2 * (k : ℝ) + j ≤ (e : ℝ) + 1 := by exact_mod_cast hK
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hrate : 2 * ((k : ℝ) / e) + (j : ℝ) / e ≤ 1 + 1 / (e : ℝ) := by
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ heR, add_mul, one_mul, div_mul_cancel₀ _ heR.ne']
    exact hR
  have hc₀ := phase_le_of_card (n := n) he h₀
  have hc₁ := phase_le_of_card (n := n) he h₁
  change _ ≤ (k : ℝ) / e * ((x : ℝ) / n) at hc₀
  change _ ≤ (j : ℝ) / e * ((x : ℝ) / n) at hc₁
  have hm := mul_le_mul_of_nonneg_right hrate (show (0 : ℝ) ≤ (x : ℝ) / n by positivity)
  linarith only [hc₀, hc₁, hm]

/-- A fixed quotient gives an upper bound on the bottom window from its clipped
physical width and the number of occupied residue classes. -/
theorem LowerCutoffs.bottom_le_of_card {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ : ℝ} (hP : StandingProfile U S P a) (D : LowerCutoffs U S P a τ)
    {e k : ℕ} (he : 0 < e) (hex : ∀ᶠ n in U, e ∣ D.x n)
    (hk : ∀ᶠ n in U, (mixedLabels (S n) (D.x n) (D.T₂ n) e).card ≤ k) :
    windowMass P a (τ - 2 * a) ≤ (k : ℝ) / e * max 0 (τ - 3 * a) := by
  have hR := D.bottomWidth.const_mul ((k : ℝ) / e)
  have hE := (tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) + 1)).mono_left hP.le_atTop
  have hlim := hR.add hE
  simp only [add_zero] at hlim
  apply le_of_tendsto_of_tendsto D.mass₂ hlim
  have hx := D.period.tendsto.eventually (lt_mem_nhds D.period.pos)
  filter_upwards [hex, hk, D.period.mem, hx] with n hxn hkn hS hx'
  have hpos : 0 < D.x n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hx'
    exact (lt_irrefl 0) hx'
  let C := mixedLabels (S n) (D.x n) (D.T₂ n) e
  have hp := windowLabels_progressions hpos (D.least n) hS he hxn (T := D.T₂ n)
  have hC : (C.card : ℝ) ≤ k := Nat.cast_le.mpr hkn
  have hCe := div_le_div_of_nonneg_right hC (Nat.cast_nonneg e)
  have hmul : (C.card : ℝ) / e * (min (D.x n) (D.T₂ n - D.x n) : ℕ) ≤
      (k : ℝ) / e * ((D.T₂ n - D.x n : ℕ) : ℝ) :=
    mul_le_mul hCe (Nat.cast_le.mpr (min_le_right _ _)) (Nat.cast_nonneg _) (by positivity)
  have hcap : ((rowResidues (S n) (D.x n) (D.T₂ n)).card : ℝ) ≤
      (k : ℝ) / e * ((D.T₂ n - D.x n : ℕ) : ℝ) + (k + 1 : ℝ) := by
    change _ ≤ (C.card : ℝ) / e * (min _ _ : ℕ) + C.card + 1 at hp
    linarith only [hp, hmul, hC]
  change _ ≤ (k : ℝ) / e * (((D.T₂ n - D.x n : ℕ) : ℝ) / n) + (k + 1 : ℝ) / n
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hcap (Nat.cast_nonneg n)

/-- A hitting triple removes half of one fiber before the top cutoff is restored. -/
theorem LowerCutoffs.top_charge_of_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ q : ℝ} (hP : StandingProfile U S P a) (D : LowerCutoffs U S P a τ)
    (hw : max 0 (τ - (1 + a) / 3) ≤ q * a) {e k : ℕ} (he : 0 < e)
    (hex : ∀ᶠ n in U, e ∣ D.x n) (hk : ∀ᶠ n in U, (mixedLabels (S n) (D.x n) (D.T₀ n) e).card = k)
    (hhit : ∀ᶠ n : ℕ in U, (n : ZMod e) ∈
      mixedLabels (S n) (D.x n) (D.T₀ n) e + mixedLabels (S n) (D.x n) (D.T₀ n) e +
        mixedLabels (S n) (D.x n) (D.T₀ n) e) :
    windowMass P a τ ≤ ((k : ℝ) - 1 / 2 + q) / e * a := by
  have hR := D.period.tendsto.const_mul (((k : ℝ) - 1 / 2) / e)
  have hW := D.shortWidth.div_const (e : ℝ)
  have hE := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hP.le_atTop
  have hlim := (hR.add hW).add hE
  simp only [add_zero] at hlim
  have htop : windowMass P a τ ≤ ((k : ℝ) - 1 / 2) / e * a + max 0 (τ - (1 + a) / 3) / e := by
    apply le_of_tendsto_of_tendsto D.mass₀ hlim
    have hx := D.period.tendsto.eventually (lt_mem_nhds D.period.pos)
    filter_upwards [hex, hk, hhit, D.budgets, hP.omits, hx, D.period.mem] with n hxn hkn hhn hb hnot hx' hS
    have hpos : 0 < D.x n := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hx'
      exact (lt_irrefl 0) hx'
    have hp := shortTriple_charge hnot hpos hS he hxn (D.nested n).1 hb.1 hb.2.1 hhn
    rw [hkn] at hp
    have hdiv := div_le_div_of_nonneg_right hp (Nat.cast_nonneg n)
    convert hdiv using 1
    rw [add_div, add_div]
    ring
  calc windowMass P a τ ≤ ((k : ℝ) - 1 / 2) / e * a + max 0 (τ - (1 + a) / 3) / e := htop
    _ ≤ ((k : ℝ) - 1 / 2) / e * a + (q * a) / e :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hw (Nat.cast_nonneg e))
    _ = ((k : ℝ) - 1 / 2 + q) / e * a := by ring

/-- A hitting triple removes five twelfths of one quotient fiber from the top lower window. -/
theorem LowerCutoffs.top_charge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ : ℝ} (hP : StandingProfile U S P a) (D : LowerCutoffs U S P a τ)
    (ha : 1 / 10 ≤ a) (hτ : τ ≤ 3 / 8) {e k : ℕ} (he : 0 < e)
    (hex : ∀ᶠ n in U, e ∣ D.x n) (hk : ∀ᶠ n in U, (mixedLabels (S n) (D.x n) (D.T₀ n) e).card = k)
    (hhit : ∀ᶠ n : ℕ in U, (n : ZMod e) ∈
      mixedLabels (S n) (D.x n) (D.T₀ n) e + mixedLabels (S n) (D.x n) (D.T₀ n) e +
        mixedLabels (S n) (D.x n) (D.T₀ n) e) :
    windowMass P a τ ≤ ((k : ℝ) - 5 / 12) / e * a := by
  have hw : max 0 (τ - (1 + a) / 3) ≤ (1 / 12) * a := by
    apply max_le <;> linarith only [ha, hτ]
  have ht := D.top_charge_of_trim hP hw he hex hk hhit
  convert ht using 1
  ring

/-- A top half-support in an odd order hits every target class compatible with
multiples of sixty in three slots. -/
theorem triple_hits_of_half_support {n e : ℕ} (he : 0 < e) (ho : Odd e) (h60 : 60 ∣ n)
    (C : Finset (ZMod e)) (hz : 0 ∈ C) (hC : 2 * C.card + 1 = e) :
    (n : ZMod e) ∈ C + C + C := by
  apply kneser_triple_hit he C hz
  intro d hde hd
  have hd₀ := Nat.pos_of_dvd_of_pos hde he
  have hd₇ := A10.seven_le_of_not_dvd_sixty hd₀ fun h => hd (h.trans h60)
  have hD := Nat.le_of_dvd he hde
  obtain ⟨i, hi⟩ := Odd.of_dvd_nat ho hde
  have hcd : 2 * (C.card * d) + d = e * d := by
    calc 2 * (C.card * d) + d = (2 * C.card + 1) * d := by
           rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      _ = e * d := by rw [hC]
  have hie : 2 * (i * e) + e = d * e := by
    calc 2 * (i * e) + e = (2 * i + 1) * e := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      _ = d * e := by rw [hi]
  have hcross : i * e ≤ C.card * d := by
    rw [Nat.mul_comm d e] at hie
    omega
  have hceil : i ≤ (C.card * d + e - 1) / e := (Nat.le_div_iff_mul_le he).mpr (by omega)
  omega

end Erdos361.Row17
