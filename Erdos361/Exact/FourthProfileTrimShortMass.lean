module

public import Erdos361.Exact.FourthProfileTrimShortDefs
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Z2
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row4.LargeTripleClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the gaps between reflected intervals

The class profile is monotone, so a backwards step costs nothing.
A forward step costs at most its length divided by the step of the
shorter prefix. Compatible reflected intervals cost nothing as well.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P Q : ℝ → ℝ}
  {a p v : ℝ} {d c : ℕ}

/-- A parameter-one prefix whose least element has residue one. -/
def FourthShortFill (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (a p v : ℝ) (d : ℕ) : Prop :=
  ∀ h : ℕ, 2 ≤ h → ∀ L R : ℝ,
    h * a + 2 * v - 2 * (d : ℝ) * p < L → R < h * a + (h - 2 : ℝ) * v + 2 * (d : ℝ) * p →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = (h : ZMod d) * 1 →
        L * n ≤ z → (z : ℝ) ≤ R * n → z ∈ S n

/-- The count along a list of compatible arities. Both the gap lengths
and the class masses in this bound use units of one thirtieth. -/
theorem fourth_short_mass (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hd : 0 < d) (hv : d * p ≤ v) (hn : ∀ᶠ n : ℕ in U, (n : ZMod d) = 0)
    (hfill : FourthShortFill U S a p v d)
    (hQ : ∀ t : ℝ, Tendsto (fun n => ((labelMembers (S n) ⌊t * n⌋₊ d c).card : ℝ) / n) U
      (𝓝 (Q t))) (xs : List (ℕ × ℕ))
    (hx : ∀ x ∈ xs, 2 ≤ x.1 ∧ 0 < x.2 ∧ d ∣ x.2 * c + x.1) :
    30 * (d : ℝ) * (Q (7 / 30) - Q (7 / 30 - a)) ≤
      fourthShortGap (30 * a) (30 * p) (30 * v) d (7 - 30 * a) xs := by
  have hlen (l u : ℝ) :
      30 * (d : ℝ) * (Q (u / 30) - Q (l / 30)) ≤ max 0 (u - l) := by
    rcases le_total l u with h | h
    · refine le_trans ?_ (le_max_right _ _)
      have := A2.classMass_len hd hQ hP.le_atTop (l / 30) (u / 30) (by linarith)
      linarith only [this]
    · refine le_trans ?_ (le_max_left _ _)
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      apply sub_nonpos.mpr
      refine le_of_tendsto_of_tendsto (hQ _) (hQ _) (Eventually.of_forall fun n => ?_)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hz₁, hz₂, hzS, hzq⟩ := Erdos361.mem_labelMembers.mp hz
      exact Erdos361.mem_labelMembers.mpr ⟨hz₁, hz₂.trans (Nat.floor_le_floor
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))), hzS, hzq⟩
  have hlist (t : ℝ) : 30 * (d : ℝ) * (Q (7 / 30) - Q (t / 30)) ≤
      fourthShortGap (30 * a) (30 * p) (30 * v) d t xs := by
    induction xs generalizing t with
    | nil => exact hlen t 7
    | cons x xs ih =>
      obtain ⟨h, j⟩ := x
      obtain ⟨hh, hj, hmod⟩ := hx (h, j) List.mem_cons_self
      change d ∣ j * c + h at hmod
      have hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = (j : ZMod d) * c + (h : ZMod d) * 1 := by
        have he := (ZMod.natCast_eq_zero_iff _ _).mpr hmod
        rw [Nat.cast_add, Nat.cast_mul] at he
        exact hn.mono fun n hn => by rw [hn, mul_one, he]
      let l := (30 - h * (30 * a + 30 * v) + 2 * (30 * v - d * (30 * p))) / j
      let u := (30 - h * (30 * a) - 2 * (30 * v - d * (30 * p))) / j
      have hj' : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
      have hl : j * l = 30 - h * (30 * a + 30 * v) + 2 * (30 * v - d * (30 * p)) :=
        mul_div_cancel₀ _ hj'
      have hu : j * u = 30 - h * (30 * a) - 2 * (30 * v - d * (30 * p)) :=
        mul_div_cancel₀ _ hj'
      have hgap : Q (u / 30) ≤ Q (l / 30) :=
        Row4.classMass_le_of_block hP hd hQ (hfill h hh) hres hj (by linarith only [hl])
          (by linarith only [hu]) (by linarith only [hu, hv, mul_nonneg (Nat.cast_nonneg h) ha])
      have hnext := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) u
      rw [fourthShortGap]
      linarith only [hnext, hlen t l, mul_le_mul_of_nonneg_left hgap
        (show 0 ≤ 30 * (d : ℝ) by positivity)]
  simpa only [show (7 - 30 * a) / 30 = 7 / 30 - a by ring] using hlist (7 - 30 * a)

end Erdos361.Reciprocal
