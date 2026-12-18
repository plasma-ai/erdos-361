module

public import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reverse windows in the second scale range of middle row 2

The tripled-pair gate is an explicit input. For this range the reverse-window
comparison itself uses only prefix mass, the site bound, and the least-element scale.
-/

@[expose] public section

open Filter

namespace Erdos361.Row2

open Shared

/-- Tripled-pair window estimate on the specified range, under excess at the row cutoff. -/
def TripledWindowGate (lo hi rate : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    0 < a → lo ≤ a → a ≤ hi → bound < P cutoff →
    ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t ≤ cutoff → u ≤ cutoff → 3 * (t + u) ≤ 1 + a →
      windowMass P a t + windowMass P a u ≤ rate * a

/-- The projected masses of consecutive windows telescope to a prefix difference. -/
theorem sum_windowMass (P : ℝ → ℝ) (a u : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, windowMass P a (u - (i : ℝ) * a)) = P u - P (u - (k : ℝ) * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, windowMass, Nat.cast_succ,
      show u - (k : ℝ) * a - a = u - ((k : ℝ) + 1) * a by ring]
    ring

/-- Reversing the order of the windows gives pairs with a common cutoff sum. -/
theorem reverse_windowMass {P : ℝ → ℝ} {a u rate : ℝ} {k : ℕ} (hk : 0 < k)
    (ha : 0 ≤ a) (hu : u ≤ cutoff) (hlow : 0 ≤ u - ((k : ℝ) - 1) * a)
    (hbud : 3 * (2 * u - ((k : ℝ) - 1) * a) ≤ 1 + a)
    (hgate : ∀ t v : ℝ, 0 ≤ t → 0 ≤ v → t ≤ cutoff → v ≤ cutoff → 3 * (t + v) ≤ 1 + a →
      windowMass P a t + windowMass P a v ≤ rate * a) :
    P u - P (u - (k : ℝ) * a) ≤ (k : ℝ) * (rate / 2) * a := by
  let f (i : ℕ) := windowMass P a (u - (i : ℝ) * a)
  have hpair (i : ℕ) (hi : i ∈ Finset.range k) : f i + f (k - 1 - i) ≤ rate * a := by
    have hi' := Finset.mem_range.mp hi
    have hkn : 1 ≤ k := hk
    have hc : ((k - 1 - i : ℕ) : ℝ) = (k : ℝ) - 1 - i := by
      rw [Nat.cast_sub (show i ≤ k - 1 by omega), Nat.cast_sub hkn, Nat.cast_one]
    have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hri0 : 0 ≤ ((k - 1 - i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hi1 : (i : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hri1 : ((k - 1 - i : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hs : (u - (i : ℝ) * a) + (u - ((k - 1 - i : ℕ) : ℝ) * a) =
        2 * u - ((k : ℝ) - 1) * a := by rw [hc]; ring
    exact hgate _ _
      (by linarith [mul_le_mul_of_nonneg_right hi1 ha])
      (by linarith [mul_le_mul_of_nonneg_right hri1 ha])
      (by linarith [mul_nonneg hi0 ha])
      (by linarith [mul_nonneg hri0 ha])
      (by rwa [hs])
  have hs := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hs
  have hmass : (∑ i ∈ Finset.range k, f i) = P u - P (u - (k : ℝ) * a) :=
    sum_windowMass P a u k
  rw [hmass] at hs
  linarith

/-- The short-scale  reverse-window comparison, conditional on its tripled-pair gate. -/
theorem reverseRange (hgate : TripledWindowGate shortEnd (cutoff / 11) (179 / 500)) :
    ScaledPrefixBound 4620 cutoff bound shortEnd (cutoff / 11) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hlo hhi hexcess
  have ha : 0 < a := lt_of_lt_of_le (by norm_num [shortEnd]) hlo
  have hcut : 0 < cutoff := by norm_num [cutoff]
  have hfloor : (11 : ℝ) ≤ cutoff / a := (le_div_iff₀ ha).mpr (by linarith)
  let K := ⌊cutoff / a⌋₊
  let k : ℝ := K
  have hK : 11 ≤ K := Nat.le_floor hfloor
  have hk : 11 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hka : k * a ≤ cutoff := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hska : cutoff < (k + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hgate' := hgate U S P a hP hS ha hlo hhi hexcess
  have huntrim := reverse_windowMass (k := K + 1) (u := cutoff) (by omega) ha.le le_rfl
    (by push_cast; linarith)
    (by push_cast; norm_num [cutoff] at hhi ⊢; unfold cutoff at hka hska; nlinarith)
    hgate'
  have hbot : cutoff - ((K + 1 : ℕ) : ℝ) * a ≤ a := by push_cast; nlinarith
  rw [hzero _ hbot, sub_zero] at huntrim
  push_cast at huntrim
  change P cutoff ≤ (k + 1) * (179 / 500 / 2) * a at huntrim
  let D := cutoff - 1 / 6 - (3 * k - 2) * a / 6
  let d := max 0 D
  have hd : 0 ≤ d := le_max_left _ _
  have hD : D ≤ d := le_max_right _ _
  have htrimBudget : 3 * (2 * (cutoff - d) - (k - 1) * a) ≤ 1 + a := by
    dsimp [D] at hD
    linarith
  have htrimLow : 0 ≤ cutoff - d - (k - 1) * a := by
    dsimp [d]
    rcases le_total D 0 with ht | ht
    · rw [max_eq_left ht]
      nlinarith
    · rw [max_eq_right ht]
      dsimp [D]
      norm_num [cutoff] at hka ⊢
      nlinarith
  have htrim := reverse_windowMass (k := K) (u := cutoff - d) (by omega) ha.le
    (sub_le_self _ hd) htrimLow htrimBudget hgate'
  have htrimBot : cutoff - d - k * a ≤ a := by nlinarith
  rw [hzero _ htrimBot, sub_zero] at htrim
  have htrimmed : P cutoff ≤ k * (179 / 500 / 2) * a + d := by
    linarith [profile_sub_le hP.toIsProfile (sub_le_self cutoff hd)]
  rcases le_total D 0 with ht | ht
  · dsimp [d] at htrimmed
    rw [max_eq_left ht] at htrimmed
    norm_num [bound] at hexcess
    norm_num [cutoff] at hka
    nlinarith
  · dsimp [d] at htrimmed
    rw [max_eq_right ht] at htrimmed
    dsimp [D] at htrimmed
    let u : ℝ := (1 / 2 - 179 / 1000) * k - 1 / 3
    let v : ℝ := (k + 1) * (179 / 1000)
    have hu : 0 < u := by dsimp [u]; linarith
    have hv : 0 < v := by dsimp [v]; linarith
    have hU : u * a < cutoff - 1 / 6 - bound := by dsimp [u]; nlinarith
    have hV : bound < v * a := by dsimp [v]; nlinarith
    have hUV : (cutoff - 1 / 6 - bound) * v ≤ bound * u := by
      dsimp [u, v]
      norm_num [cutoff, bound]
      linarith
    have hcontra : bound * u < (cutoff - 1 / 6 - bound) * v := calc
      bound * u < (v * a) * u := mul_lt_mul_of_pos_right hV hu
      _ = (u * a) * v := by ring
      _ < (cutoff - 1 / 6 - bound) * v := mul_lt_mul_of_pos_right hU hv
    exact (not_lt_of_ge hUV) hcontra

end Erdos361.Row2
