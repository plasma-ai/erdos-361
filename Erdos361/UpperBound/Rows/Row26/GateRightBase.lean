module

public import Erdos361.UpperBound.Rows.Row26.GateRanks
import Erdos361.UpperBound.Anchors.A1.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Extending a contracted doubled comparison from the left endpoint -/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared A15

/-- The additional layer through the right cutoff uses at most `d - L.card` residue classes. -/
theorem rightLayer_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d : ℕ} (hP : StandingProfile U S P a) (hd : 0 < d)
    (ha : 133 / 5720 ≤ a) (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    {L : Finset (ZMod d)} {b : ZMod d} (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (1 / 2 - a)) :
    P s - P (7 / 23) ≤ ((d - L.card : ℕ) : ℝ) / d * (s - 7 / 23) := by
  have _ : NeZero d := ⟨hd.ne'⟩
  have hfill : ∀ᶠ n : ℕ in U, ∀ z : ℕ,
      (z : ZMod d) ∈ L → (1 - (2 / 5 : ℝ)) * n ≤ z → z ∈ S n := by
    filter_upwards [(Filter.eventually_all_finset L).mpr
      (fun r hr => htail r hr (1 / 10) (by norm_num))] with n hn
    intro z hz hheight
    exact hn (z : ZMod d) hz z (by simp) ((mul_le_mul_of_nonneg_right
      (by linarith only [ha] : 1 / 2 - a + 1 / 10 ≤ 1 - 2 / 5)
      (Nat.cast_nonneg n)).trans hheight)
  have h := A1.layer_le_card hP hb hfill (by norm_num : (0 : ℝ) ≤ 7 / 23) hs₀
    (by linarith) (by linarith)
  rw [A1.card_filter_sub_notMem] at h
  calc
    P s - P (7 / 23) ≤ ((d - L.card : ℕ) : ℝ) * (s - 7 / 23) / d :=
      (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr h
    _ = _ := by ring

/-- A left endpoint comparison and the available residue-class slope give the right bound. -/
theorem rightTailCap_of_left {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s v : ℝ} {d : ℕ} (hP : StandingProfile U S P a) (hd : 0 < d)
    (ha : 133 / 5720 ≤ a) (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    {L : Finset (ZMod d)} {b : ZMod d} (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (1 / 2 - a))
    (hleft : P (7 / 23) ≤ v)
    (hcost : v + ((d - L.card : ℕ) : ℝ) / d * (s - 7 / 23) ≤ bound s) : P s ≤ bound s := by
  linarith only [rightLayer_le hP hd ha hs₀ hs₁ hb htail, hleft, hcost]

end Erdos361.Row26
