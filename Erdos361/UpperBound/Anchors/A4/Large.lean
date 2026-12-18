module

public import Erdos361.UpperBound.General.ThreeWindows
public import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith

/-! # Anchor A4 at large scales: piece L

At `u = 59/140`, `B = 1/10` on multiples of 420 with `59/560 ≤ a ≤ 1/9`, the cutoff lies in the
three-window range `3 a ≤ u ≤ 4 a`. `threeWindows` gives `P(u) = z₀ + z₁ + z₂`, `z₁ + z₂ ≤ a/2`
by the pair cap and `2 z₀ + z₂ ≤ L̄`. The inequality `5 B - 2 L̄ - 5 a/2 ≥ 0` makes excess
saturate the triple: `U₁ = z₀ + 2 z₁ = a + δ` with `δ > 0`. `threeWindows_saturated` then gives
an order `e ≥ 8`, a support `Γ₁` with `3 |Γ₁| ≤ e + 1` and the packed purity bound on `z₂`, and
`P(u) ≤ a/2 + L̄/4 + δ/2 + 3 z₂/4` is at most `B` at every order `e ≥ 8`. At order eight the
bound is `447/4480` at `a = 59/560`. -/

@[expose] public section

namespace Erdos361.A4

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Piece L.** At `u = 59/140` on eventual multiples of 420 with `59/560 ≤ a ≤ 1/9` and the
pair cap at the least scale, `P(59/140) ≤ 1/10`. -/
theorem profile_le_pieceL (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (ha₁ : 59 / 560 ≤ a) (ha₂ : a ≤ 1 / 9) :
    P (59 / 140) ≤ 1 / 10 := by
  by_contra! hm
  have ha : 0 < a := by linarith
  obtain ⟨hsum, -, hQ, hU₂⟩ := threeWindows hP h420 hcap ha (s := 59 / 140) (by linarith)
    (by linarith) (by linarith) (by linarith)
  set z₀ := leastWindow P (59 / 140) a 0
  set z₁ := leastWindow P (59 / 140) a 1
  set z₂ := leastWindow P (59 / 140) a 2
  set L := threeWindowCap (59 / 140) a with hLdef
  -- The saturation inequality and the order-eight bounds for both purity cases.
  have hgates : 2 * L ≤ 5 / 10 - 5 * a / 2 ∧ 2 * a + L + (24 / 35 - 6 * a) - 4 / 10 ≤ 0 ∧
      8 * (2 * a + L + (24 / 35 - 6 * a) - 4 / 10) + 3 * (59 / 140 - 3 * a) -
        2 * (24 / 35 - 6 * a) ≤ 0 ∧
      8 * (2 * a + L - 4 / 10) + 2 * a + 3 * (59 / 140 - 3 * a) ≤ 0 := by
    rw [hLdef, threeWindowCap]
    rcases le_total (5 * (59 / 140) - 1 - 10 * a) 0 with hx | hx
    · rw [max_eq_left hx]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [max_eq_right hx]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hG3, hneg, hgate₁, hgate₂⟩ := hgates
  -- Excess saturates the triple.
  have hsat : a < z₀ + 2 * z₁ := by linarith
  obtain ⟨e, -, Γ₀, Γ₁, he8, -, -, -, h0, hsub, -, hrank, -, -, hδe, hz₂e⟩ :=
    threeWindows_saturated hP h420 h420 ha (s := 59 / 140) (by linarith) (by linarith)
      (by linarith) hsat
  have hk : 3 * Γ₁.card ≤ e + 1 := by
    have := Finset.card_le_card hsub
    omega
  have hk1 : 1 ≤ Γ₁.card := Finset.card_pos.mpr ⟨0, h0⟩
  have he' : (8 : ℝ) ≤ e := by exact_mod_cast he8
  have hk' : 3 * ((Γ₁.card : ℝ) - 1) ≤ e - 2 := by
    have : ((3 * Γ₁.card : ℕ) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this
    linarith
  set δ := z₀ + 2 * z₁ - a
  -- `4 e P(u) ≤ 2 e a + e L̄ + 2 e δ + 3 e z₂`, against `4 e P(u) > 4 e B`.
  have h₁ : (e : ℝ) * (4 * P (59 / 140)) ≤ e * (2 * a + L + 2 * δ + 3 * z₂) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h₂ : (e : ℝ) * (4 * (1 / 10)) < e * (4 * P (59 / 140)) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hδ : 0 < δ := by linarith
  have heδ : 0 ≤ (e : ℝ) * δ := by positivity
  rcases le_or_gt (24 / 35 - 6 * a - e * δ) 0 with hχ | hχ
  · -- No purity charge: `e z₂ ≤ w`.
    rw [max_eq_left (by linarith), mul_zero, add_zero] at hz₂e
    have h₃ := mul_le_mul_of_nonpos_right he' (show 2 * a + L - 4 / 10 ≤ 0 by linarith)
    linarith
  · -- The purity charge `(|Γ₁| - 1)(χ - e δ)` with `3 (|Γ₁| - 1) ≤ e - 2`.
    rw [max_eq_right (by linarith)] at hz₂e
    have hK : 0 ≤ (Γ₁.card : ℝ) - 1 := by
      have : (1 : ℝ) ≤ Γ₁.card := by exact_mod_cast hk1
      linarith
    have h₃ := mul_le_mul_of_nonpos_right he' hneg
    have h₄ := mul_le_mul_of_nonneg_right hk' (show 0 ≤ 24 / 35 - 6 * a by linarith)
    rcases eq_or_lt_of_le hk1 with hk1 | hk1
    · rw [← hk1, Nat.cast_one, sub_self, zero_mul, add_zero] at hz₂e
      have h₅ := mul_le_mul_of_nonpos_right he' (show 2 * a + L - 4 / 10 ≤ 0 by linarith)
      linarith
    · have hK1 : 1 ≤ (Γ₁.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Γ₁.card := by exact_mod_cast hk1
        linarith
      have h₅ := mul_le_mul_of_nonneg_right hK1 heδ
      linarith

end Erdos361.A4
