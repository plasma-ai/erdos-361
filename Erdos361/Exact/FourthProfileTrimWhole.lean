module

public import Erdos361.Exact.FourthProfileDefs
public import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The full prefix above minimum two fifteenths

The last-window argument handles every smaller minimum. Above
two fifteenths the product of the difference step and the Lev
parameter is at most two. Only the fifth and sixth sums are needed.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- At parameter two the disjoint projections of the double
and the reflected triple require too much span. -/
private theorem fourth_trim_projection {y : ℕ → ℕ} {b : ℝ}
    (hP : StandingProfile U S P a) (ha : 2 / 15 < a) (hm : P (7 / 30) = 1 / 30)
    (hb : b ≤ 7 / 30) (hlo : 2 * (1 / 30) ≤ b - a) (hhi : b - a ≤ 3 * (1 / 30))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hw : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hX : ∀ᶠ n : ℕ in U, let X := prefixMembers (S n) ⌊(7 / 30 : ℝ) * n⌋₊
      leastPositive (S n) ∈ X ∧ y n ∈ X ∧ X ⊆ Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep X (leastPositive (S n)) = 1) : False := by
  let X (n : ℕ) := prefixMembers (S n) ⌊(7 / 30 : ℝ) * n⌋₊
  have hlim : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (1 / 30)) := by
    rw [← hm]
    exact hP.tendsto (7 / 30)
  have hcard : ∀ᶠ n in U, 3 ≤ (X n).card := by
    have hgrow : Tendsto (fun n => ((X n).card : ℝ) / n * n) U atTop :=
      Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 30) hlim
        (tendsto_natCast_atTop_atTop.mono_left hP.le_atTop)
    filter_upwards [hgrow.eventually_ge_atTop 3, hP.le_atTop (eventually_gt_atTop 0)] with n hn h
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h.ne')] at hn
    exact_mod_cast hn
  have htop : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 (a + (b - a))) := by
    simpa using hy
  have h := Anchors.trim_projection (S := S) (lo := fun n => leastPositive (S n))
    (hi := y) hP.le_atTop (by
      filter_upwards [hP.omits, hX, hcard, hy.eventually (gt_mem_nhds (show b < 1 / 4 by linarith)),
        hP.le_atTop (eventually_gt_atTop 0)] with n ho hx hc h hn
      refine ⟨ho, fun _ hz => (mem_prefixMembers.mp hz).2, hx.1, hx.2.1, hx.2.2.1,
        hx.2.2.2, hc, ?_⟩
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)] at h
      exact_mod_cast (show 4 * (y n : ℝ) < n by linarith)) hlim hw htop hlo hhi
  rw [max_eq_left (by linarith : b - a - a ≤ 0)] at h
  rcases le_max_iff.mp (show 6 * (1 / 30) - a ≤ max 0 (2 * (b - a) - a) by linarith)
    with h' | h' <;> linarith

set_option maxHeartbeats 600000 in
/-- At step one a full interval remains. At step two all members
of the positive prefix are odd, and the limiting minimum is one sixth. -/
theorem fourth_trim_whole (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 2 / 15 < a) (hm : P (7 / 30) = 1 / 30) :
    P (1 / 5) - P (1 / 6) = 1 / 30 ∨ P (7 / 30) - P (1 / 5) = 1 / 30 ∨
      a = 1 / 6 ∧ ∀ᶠ n in U, ∀ z ∈ prefixMembers (S n) ⌊(7 / 30 : ℝ) * n⌋₊,
        (z : ZMod 2) = 1 := by
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hb, hpb, hlo, hhi, hy, hw, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by norm_num : (0 : ℝ) ≤ 7 / 30) (by linarith)
  rw [hm] at hpb hlo hhi hfill
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith
  have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hmiss (k : ℕ) (hk : 2 * j ≤ k) (hr : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ) :=
    T3.word_le (m := fun _ => 0) (M := 0) hP (hfill k hk)
      (hr.mono fun n hn => ⟨(S n).zero_mem, by simpa using hn⟩)
      (by simp) (by norm_num)
  interval_cases d <;> interval_cases j
  · have hres (k : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    have h₅ := hmiss 5 (by decide) (hres 5)
    have h₆ := hmiss 6 (by decide) (hres 6)
    norm_num at hlo h₅ h₆
    rcases h₅ with h | h
    · have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _
        (show 1 / 5 ≤ a by linarith)
      exact Or.inr (Or.inl (by linarith))
    · rcases h₆ with h' | h'
      · have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _
          (show 1 / 6 ≤ a by linarith)
        rw [show b = 1 / 5 by linarith] at hpb
        exact Or.inl (by linarith)
      · linarith
  · norm_num at hlo hhi
    exact (fourth_trim_projection hP ha hm hb (by linarith) (by linarith) hy hw
      (hblock.mono fun _ h => ⟨h.2.2.2.1, h.1, h.2.2.2.2, h.2.2.1⟩)).elim
  · have heven : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0 :=
      hS.mono fun n hn => (ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 420).trans hn.1)
    have h₆ := hmiss 6 (by decide) (heven.mono fun _ h => by
      rw [(ZMod.natCast_eq_zero_iff 6 2).mpr (by decide), zero_mul, h])
    norm_num at hlo h₆
    have he : a = 1 / 6 ∧ b = 7 / 30 := by
      rcases h₆ with h | h <;> constructor <;> linarith
    have hr : ρ = 1 := by
      by_contra h
      have hzero : ρ = 0 := (show ∀ r : ZMod 2, r ≠ 1 → r = 0 by decide +kernel) ρ h
      have h₅ := hmiss 5 (by decide) (heven.mono fun _ h => by rw [hzero, mul_zero, h])
      norm_num at h₅
      rcases h₅ with h | h <;> linarith [he.1, he.2]
    refine Or.inr (Or.inr ⟨he.1, ?_⟩)
    filter_upwards [hblock] with n hn z hz
    have hdvd : 2 ∣ z - leastPositive (S n) := by
      rw [← hn.2.2.1]
      exact Finset.gcd_dvd (f := (· - leastPositive (S n))) hz
    have hmod := (Nat.modEq_iff_dvd' (leastPositive_le_of_mem_prefixMembers hz)).mpr hdvd
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod).symm.trans (hn.2.1.trans hr)
  · omega

end Erdos361.Reciprocal
