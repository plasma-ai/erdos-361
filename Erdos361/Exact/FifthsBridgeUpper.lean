module

public import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The three-window comparisons in A4, piece U

Use the limiting top of the prefix. The pair cap closes low tops. Above that threshold
the mixed triple has mass at most the least scale. If the other triple saturates,
packed purity leaves only order eight with its zero-charge arm. The unsaturated case
has a surplus projected word after trimming its top slot when required. -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

/-- The packed-purity comparison above the top threshold. Under equality and saturation, only
order eight with a high least scale and a nonpositive purity charge survives. -/
theorem fifths_bridge_packedComparison {a b z₀ z₁ z₂ : ℝ} {e k : ℕ}
    (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 7 / 60) (hb : b ≤ 59 / 140)
    (he : 8 ≤ e) (hk₁ : 1 ≤ k) (hk : 3 * k ≤ e + 1)
    (hm : 1 / 10 ≤ z₀ + z₁ + z₂) (hL : 2 * z₀ + z₂ ≤ a) (hR : a < z₀ + 2 * z₁)
    (hδ : e * (z₀ + 2 * z₁ - a) ≤ a)
    (hpack : e * z₂ ≤ b - 3 * a + ((k : ℝ) - 1) *
      max 0 (4 * b - 1 - 6 * a - e * (z₀ + 2 * z₁ - a))) :
    e = 8 ∧ 271 / 2380 ≤ a ∧ e * z₂ ≤ b - 3 * a := by
  set δ := z₀ + 2 * z₁ - a
  have he' : (8 : ℝ) ≤ e := by exact_mod_cast he
  have hk' : 3 * ((k : ℝ) - 1) ≤ e - 2 := by
    have : ((3 * k : ℕ) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this
    linarith
  have heδ : 0 ≤ (e : ℝ) * δ := mul_nonneg (by linarith) (by linarith)
  have hmass : 0 ≤ (e : ℝ) * (3 * a - 4 / 10) + 2 * e * δ + 3 * e * z₂ := by
    have h := mul_le_mul_of_nonneg_left
      (show 0 ≤ 3 * a - 4 / 10 + 2 * δ + 3 * z₂ by linarith) (by linarith : 0 ≤ (e : ℝ))
    linarith
  have hzero (h : (e : ℝ) * z₂ ≤ b - 3 * a) :
      e = 8 ∧ 271 / 2380 ≤ a ∧ e * z₂ ≤ b - 3 * a := by
    have hcoef : 3 * a - 4 / 10 ≤ 0 := by linarith
    have h8 := mul_le_mul_of_nonpos_right he' hcoef
    refine ⟨?_, by linarith, h⟩
    by_contra! hne
    have h9 : (9 : ℝ) ≤ e := by exact_mod_cast (show 9 ≤ e by omega)
    have := mul_le_mul_of_nonpos_right h9 hcoef
    linarith
  rcases le_or_gt (4 * b - 1 - 6 * a - e * δ) 0 with hχ | hχ
  · rw [max_eq_left hχ, mul_zero, add_zero] at hpack
    exact hzero hpack
  · rw [max_eq_right hχ.le] at hpack
    rcases eq_or_lt_of_le hk₁ with h | h
    · rw [← h, Nat.cast_one, sub_self, zero_mul, add_zero] at hpack
      exact hzero hpack
    have hk₂ : 1 ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast h
      linarith
    have hcharge := mul_le_mul_of_nonneg_right hk' (show 0 ≤ 4 * b - 1 - 6 * a by linarith)
    have hdiscount := mul_le_mul_of_nonneg_right hk₂ heδ
    have hcoef : 3 * a - 4 / 10 + (4 * b - 1 - 6 * a) ≤ 0 := by linarith
    have h8 := mul_le_mul_of_nonpos_right he' hcoef
    exfalso
    linarith

/-- A saturated triple in the upper three-window range contradicts equality. At order eight,
a rank at most two bounds the middle window directly. At rank three both long windows have
rank three, so their combined mass plus the zero-label short window stays below the target. -/
theorem fifths_bridge_not_saturated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 7 / 60) (hb : b ≤ 59 / 140)
    (hblo : (1 + 5 * a) / 4 < b) (hm : 1 / 10 ≤ P b)
    (hsum : P b = leastWindow P b a 0 + leastWindow P b a 1 + leastWindow P b a 2)
    (hL : 2 * leastWindow P b a 0 + leastWindow P b a 2 ≤ a)
    (hR : a < leastWindow P b a 0 + 2 * leastWindow P b a 1) : False := by
  have ha : 0 < a := by linarith
  obtain ⟨e, -, Γ₀, Γ₁, he, -, -, -, h0, hsub, -, hrank, hz₀, hz₁, hδ, hpack⟩ :=
    threeWindows_saturated hP h420 h420 ha (s := b) (by linarith) (by linarith)
      (by linarith) hR
  have hk : 3 * Γ₁.card ≤ e + 1 := by
    have := Finset.card_le_card hsub
    omega
  obtain ⟨rfl, -, hpure⟩ := fifths_bridge_packedComparison ha₁ ha₂ hb he (Finset.card_pos.mpr ⟨0, h0⟩)
    hk (hm.trans_eq hsum) hL hR hδ hpack
  norm_num at hpure hz₀ hz₁
  rcases le_or_gt Γ₁.card 2 with h | h
  · have hk₂ : (Γ₁.card : ℝ) ≤ 2 := by exact_mod_cast h
    have hz₁' := mul_le_mul_of_nonneg_right hk₂ ha.le
    linarith
  · have h₁ : Γ₁.card = 3 := by omega
    have h₀ : Γ₀.card = 3 := by omega
    rw [h₀] at hz₀
    rw [h₁] at hz₁
    push_cast at hz₀ hz₁
    linarith

/-- In the unsaturated case either the five-slot word has surplus, or the trimmed four-slot
word does. The respective cutoff sums meet the projected-word budget. -/
theorem fifths_bridge_unsaturatedWords {a b z₀ z₁ z₂ : ℝ}
    (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 7 / 60) (hb : b ≤ 59 / 140)
    (hm : 1 / 10 ≤ z₀ + z₁ + z₂) (hL : 2 * z₀ + z₂ ≤ a) (hR : z₀ + 2 * z₁ ≤ a) :
    (4 * b - 1 - 6 * a > 0 ∧ a ≤ 17 / 150 ∧ a < z₁ + 4 * z₂ ∧ 5 * b - 9 * a ≤ 1 + a) ∨
      (a < z₀ + z₁ + 2 * z₂ - max 0 (4 * b - 1 - 6 * a) ∧
        4 * b - 5 * a - max 0 (4 * b - 1 - 6 * a) ≤ 1 + a ∧
        (4 * b - 1 - 6 * a ≤ 0 ∨ 17 / 150 ≤ a)) := by
  rcases le_or_gt (4 * b - 1 - 6 * a) 0 with hχ | hχ
  · right
    rw [max_eq_left hχ]
    exact ⟨by linarith, by linarith, Or.inl hχ⟩
  rcases lt_or_ge a (17 / 150) with ha | ha
  · left
    refine ⟨hχ, ha.le, by linarith, by linarith⟩
  · right
    rw [max_eq_right hχ.le]
    exact ⟨by linarith, by linarith, Or.inr ha⟩

/-- The remaining projected-word exclusions after the pair-cap and saturated cases. -/
structure FifthsBridgeWordBounds : Prop where
  five : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) →
    1 / 9 ≤ a → a ≤ 17 / 150 → (1 + 5 * a) / 4 < b → b ≤ 59 / 140 →
    4 * b - 1 - 6 * a > 0 → 5 * b - 9 * a ≤ 1 + a → 1 / 10 ≤ P b →
    2 * leastWindow P b a 0 + leastWindow P b a 2 ≤ a →
    leastWindow P b a 0 + 2 * leastWindow P b a 1 ≤ a →
    a < leastWindow P b a 1 + 4 * leastWindow P b a 2 → False
  four : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) →
    1 / 9 ≤ a → a < 7 / 60 → (1 + 5 * a) / 4 < b → b ≤ 59 / 140 →
    4 * b - 5 * a - max 0 (4 * b - 1 - 6 * a) ≤ 1 + a →
    (4 * b - 1 - 6 * a ≤ 0 ∨ 17 / 150 ≤ a) → 1 / 10 ≤ P b →
    2 * leastWindow P b a 0 + leastWindow P b a 2 ≤ a →
    leastWindow P b a 0 + 2 * leastWindow P b a 1 ≤ a →
    a < windowMass P a (b - max 0 (4 * b - 1 - 6 * a)) +
      leastWindow P b a 1 + 2 * leastWindow P b a 2 → False

/-- Piece U follows from the two remaining projected-word exclusions. -/
theorem fifths_bridge_of_words (hwords : FifthsBridgeWordBounds)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (hcap : WindowPairCap P a)
    (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 7 / 60) : P (59 / 140) < 1 / 10 := by
  by_contra! hmass₀
  obtain ⟨-, b, -, hb, hPb, -, -, -⟩ := exists_prefixTop hP (by norm_num)
    (show 0 < P (59 / 140) by linarith)
  have hm : 1 / 10 ≤ P b := by rwa [hPb]
  have ha : 0 < a := by linarith
  rcases le_or_gt b ((1 + 5 * a) / 4) with hb₀ | hb₀
  · have hwin := windowBound hP ha.le hcap b 3 (by linarith) (by push_cast; linarith)
      (by push_cast; linarith)
    push_cast at hwin
    linarith
  obtain ⟨hsum, -, -, hL⟩ := threeWindows hP h420 hcap ha (s := b)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hL' : threeWindowCap b a = a := by
    rw [threeWindowCap, max_eq_left (by linarith), zero_div, add_zero]
  rw [hL'] at hL
  rcases lt_or_ge a (leastWindow P b a 0 + 2 * leastWindow P b a 1) with hR | hR
  · exact fifths_bridge_not_saturated hP h420 ha₁ ha₂ hb hb₀ hm hsum hL hR
  rcases fifths_bridge_unsaturatedWords ha₁ ha₂ hb (hm.trans_eq hsum) hL hR with
    ⟨hχ, hAprime, hmass, hbudget⟩ | ⟨hmass, hbudget, hsplit⟩
  · exact hwords.five hP h420 ha₁ hAprime hb₀ hb hχ hbudget hm hL hR hmass
  · set g := max 0 (4 * b - 1 - 6 * a)
    have hg : 0 ≤ g := le_max_left _ _
    have hsite := profile_sub_le hP.toIsProfile (show b - g ≤ b by linarith)
    have hmono := profile_monotone hP.toIsProfile (show b - g - a ≤ b - a by linarith)
    have htrim : leastWindow P b a 0 - g ≤ windowMass P a (b - g) := by
      simp only [leastWindow, leastWindowTop, Nat.cast_zero, zero_mul, sub_zero, windowMass]
      linarith
    exact hwords.four hP h420 ha₁ ha₂ hb₀ hb hbudget hsplit hm hL hR (by linarith)

end Erdos361.Reciprocal
