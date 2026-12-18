module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2K3Words
import Erdos361.UpperBound.Rows.Row6.O2K4Rank
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Erdos361.UpperBound.Rows.Row6.PairCap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Middle parameter-four words containing three donor powers

The label ranks force the full density allowed by the upper span. The
KR5 heavy-donor bound then contradicts excess at the cutoff.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The words with copy counts `(1,3,3)` and `(2,2,3)` have no surplus on the
middle band of the parameter-four donor. -/
theorem o2_k4_word_three (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 4) (hexcess : 3 / 28 < P (37 / 84))
    (r : Fin 3 → ℕ) (hr : r = ![1, 3, 3] ∨ r = ![2, 2, 3])
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (hReach : ∀ i, r i * D.b < t i) (hB : ∑ i, t i ≤ 1 + a) :
    ∑ i, windowMass P a (t i) ≤ a := by
  by_contra! h
  have ha : 0 < a := by linarith only [ha₁]
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ (by linarith only [ha₂])
  have hp : 0 < P (37 / 84 - 3 * a) := by linarith only [hfloor hexcess, hexcess, ha₂]
  obtain ⟨e, n, he, C, -, hn, hn₀, h0, hgen, hden, hrank, hmiss⟩ :=
    o2_word_donor_labels hP hclass ha D hd (by norm_num : 2 ≤ 3) r t ht hReach hB h
  let _ : NeZero e := he
  have hspanHi := D.span_hi
  norm_num [hd, hk] at hspanHi
  have hc : e ≤ 5 * C.card := by
    have h' : (e : ℝ) ≤ 5 * C.card := by
      apply le_of_mul_le_mul_right ?_ hp
      have hspan := mul_le_mul_of_nonneg_left hspanHi (Nat.cast_nonneg (α := ℝ) C.card)
      linarith only [hden, hspan]
    exact_mod_cast h'
  have hmiss₇ : (n : ZMod e) ∉ (7 : ℕ) • C := by
    rcases hr with hr' | hr' <;> simpa [hr', Fin.sum_univ_three] using hmiss
  have hrank₇ : C.card + 2 * ((3 : ℕ) • C).card ≤ e + 1 ∨
      2 * ((2 : ℕ) • C).card + ((3 : ℕ) • C).card ≤ e + 1 := by
    rcases hr with hr' | hr'
    · left
      norm_num [hr', Fin.sum_univ_three] at hrank
      omega
    · right
      norm_num [hr', Fin.sum_univ_three] at hrank
      omega
  have hrank_eq := k4_three_slot_rank C h0 hgen hn hn₀ hc hmiss₇ hrank₇
  have heC : (e : ℝ) = 5 * C.card := by exact_mod_cast hrank_eq
  have hc₀ : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have hrigid : 5 * P D.b ≤ D.b - a := by
    rw [← D.mass_eq]
    apply le_of_mul_le_mul_left ?_ hc₀
    rw [heC] at hden
    linarith only [hden]
  have hb : a < D.b := by linarith only [hrigid, D.mass_eq, hp]
  exact hexcess.not_ge (profile_le_o2_of_heavy_small_step hP hclass ha₁ (by linarith only [ha₂])
    hfloor hb D.b_le (D.actualPeriod ha) D.mass_eq.symm (D.smallStep hP (by rw [hd]; norm_num))
    (leastWindowPairCap hP hclass hexcess (by linarith only [ha₁])) (Or.inr ⟨ha₂, hrigid⟩))

end Erdos361.Row6
