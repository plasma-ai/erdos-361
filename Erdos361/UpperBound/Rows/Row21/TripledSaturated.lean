module

public import Erdos361.UpperBound.Rows.Row21.Basic
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
public import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile

import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Anchors.A16.Main
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Linarith

/-!
# The saturated closure of row 21

If the labels of a set `D` modulo `e` have full tails from the height `H`, with `H + s < 1`,
then no element of the prefix through `s` completes the target with a label of `D`. When at most
`4e/11` labels are left, the A16 clip `P(3/10) ≤ 3/55` and a layer count over `(3/10, s]` give
`P(s) ≤ 3/55 + 4(s - 3/10)/11 = R(s)` (`profile_le_of_tails`).

At a saturated order `e ≡ 2 (mod 3)`, `e ≥ 11`, of an actual tripled pair the core `C = X + Y`
has `j = (e + 1)/3` labels and its inputs fill `j + 1` slots, so the tails of `2C` start at
`2(t + u)`. Kneser's theorem for the aperiodic `2C` gives `|2C| ≥ 2j - 1`, which leaves at most
`j ≤ 4e/11` labels (`saturated_profile_le`).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row21

open Shared A15

/-- **The saturated closure.** On multiples of 420 at a scale `0 ≤ a ≤ 3/10` and a cutoff
`3/10 ≤ s ≤ 1`, if every label of `D` modulo `e` has a full tail from `H` with `H + s < 1` in the
class of the target, and at most `4e/11` labels lie outside the completions of `D`, then
`P(s) ≤ R(s)`. -/
theorem profile_le_of_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s H : ℝ} {e : ℕ} [NeZero e] {b : ZMod e} {D : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 0 ≤ a) (ha : a ≤ 3 / 10) (hs : 3 / 10 ≤ s) (hs₁ : s ≤ 1) (hHs : H + s < 1)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (htail : ∀ r ∈ D, ProfileTail U S (1 : ZMod e) r H)
    (hcard : 11 * (e - D.card) ≤ 4 * e) : P s ≤ bound s := by
  have hε : 0 < (1 - H - s) / 2 := by linarith
  have hall := D.eventually_all.mpr fun r hr => htail r hr _ hε
  have htail' : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ D →
      (1 - (s + (1 - H - s) / 2)) * n ≤ z → z ∈ S n := by
    filter_upwards [hall] with n hn z hz hzn
    refine hn _ hz z (one_mul _) (le_of_eq_of_le ?_ hzn)
    ring
  have hlayer := A1.layer_le_card hP hb htail' (by norm_num) hs hs₁ (by linarith)
  rw [A1.card_filter_sub_notMem] at hlayer
  have hclip := A16.scaledPrefixBound.profile_le hP hclass ha₀ ha
  have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_neZero e
  have hcard' : 11 * ((e - D.card : ℕ) : ℝ) ≤ 4 * e := by exact_mod_cast hcard
  have hrest : ((e - D.card : ℕ) : ℝ) * (s - 3 / 10) ≤ 4 * e / 11 * (s - 3 / 10) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h : (P s - bound s) * e ≤ 0 := by
    unfold bound
    nlinarith [mul_le_mul_of_nonneg_right hclip he.le]
  by_contra hlt
  exact (mul_pos (sub_pos.mpr (not_le.mp hlt)) he).not_ge h

/-- **Saturated orders.** An actual tripled pair at an order `e ≡ 2 (mod 3)`, `e ≥ 11`, with
`2(t + u) + s < 1` bounds the profile by `R(s)`. -/
theorem saturated_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t u : ℝ} {e : ℕ} (Q : Row20.ActualShortTripledPair U S P a t u e)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 0 < a) (ha : a ≤ 3 / 10) (hs : 3 / 10 ≤ s) (hs₁ : s ≤ 1) (he : 11 ≤ e)
    (he₃ : e % 3 = 2) (hcut : 2 * (t + u) + s < 1) : P s ≤ bound s := by
  have : NeZero e := ⟨by omega⟩
  obtain ⟨hC, hslots⟩ : (Q.leftLabels + Q.rightLabels).card = (e + 1) / 3 ∧
      Q.leftLabels.card + Q.rightLabels.card = (Q.leftLabels + Q.rightLabels).card + 1 := by
    rcases Q.ranks with h8 | ⟨rfl, hcore, hk⟩ | ⟨-, hcore, hk⟩
    · exact absurd h8 (by omega)
    · exact ⟨hcore, by omega⟩
    · exact ⟨hcore, hk⟩
  set C := Q.leftLabels + Q.rightLabels
  have hx := Row2.minimumPeriod hP (hclass.mono fun _ h => h.2) ha₀
  have hQ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Q.leftLabels ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Q.rightLabels := by
    filter_upwards [hclass, Q.labels] with n hn hlabel
    exact ⟨hn.2, hlabel.1, hlabel.2.2⟩
  have h3 : (3 : ℝ) * C.card = e + 1 := by exact_mod_cast (show 3 * C.card = e + 1 by omega)
  have hslots' : (Q.leftLabels.card : ℝ) + Q.rightLabels.card = C.card + 1 := by
    exact_mod_cast hslots
  have he' : (11 : ℝ) ≤ e := by exact_mod_cast he
  have hrank : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ 4 / 11 * (e : ℝ) := by
    linarith
  have hTwo : sumFinset (fun _ : Fin 2 => C) = C + C := by
    change (0 : Finset (ZMod e)) + C + C = C + C
    simp
  have h0 : (0 : ZMod e) ∈ C := Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  have hap : Aperiodic (sumFinset (fun _ : Fin 2 => C)) := by
    rw [hTwo]
    exact Aperiodic.of_add Q.aperiodic
  have hkneser := sum_card_le_of_aperiodic (k := 2) (by norm_num) (fun _ => C)
    (fun _ => ⟨0, h0⟩) hap
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hTwo] at hkneser
  refine profile_le_of_tails (D := C + C) (H := 2 * (t + u)) hP hclass ha₀.le ha hs hs₁
    (by linarith) (Q.labels.mono fun _ h => h.2.1) (fun r hr => ?_) (by omega)
  have hr : r ∈ sumFinset (fun _ : Fin 2 => Q.leftLabels + Q.rightLabels) := by
    rw [hTwo]
    exact hr
  have h := (repeated_core_profile_tails Q.order_pos hx hP.le_atTop Q.smaller_limit
    Q.larger_limit Q.left_mass Q.right_mass hQ hrank Q.excess (k := 2) (by norm_num) hr).1
  simpa using h

end Erdos361.Row21
