module

public import Erdos361.Exact.HalfMiddlePair
import Erdos361.UpperBound.Rows.T3.MixedTriple
import Erdos361.UpperBound.Rows.T3.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intermediate scales on the way to one half

A mixed triple bounds the mass through the shorter of 3a and
(1 + 2a) / 3. In the first case the shell above that point
is paired about (1 - a) / 2. In the second its length suffices.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The last two windows cover the prefix, since t ≤ 3a.
Use two copies of the top window and one copy of the lower
window, then apply the half-pair bound to the lower window. -/
private theorem half_middle_triple {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a)
    (h30 : ∀ᶠ n in U, 30 ∣ n) (ha : 0 < a) (hp : WindowPairCap P a)
    (hl : 2 * a < t) (hu : t ≤ 3 * a) (hb : 3 * t ≤ 1 + 2 * a) :
    P t ≤ 5 * a / 8 + max 0 (5 * t - 1 - 7 * a) / 28 := by
  have hmix := T3.mixedTriple_le_of_index (d := 30) (m := 7) (by norm_num) (by norm_num)
    (fun e he hed he4 => T3.seven_le_of_not_dvd_30 he hed he4) hP h30 ha (t := t) (k := 1)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hmix
  rw [one_mul, show 5 * t - 1 - 3 * a - 4 * a = 5 * t - 1 - 7 * a by linarith] at hmix
  have hpair := hp (t - a) (t - a) (by linarith) (by linarith) (by linarith)
  have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale (t - a - a)
    (by linarith)
  unfold windowMass at hmix hpair
  linarith

theorem half_middle_intermediate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (h30 : ∀ᶠ n in U, 30 ∣ n) (hc : 11 / 24 < c) (hch : c ≤ 1 / 2)
    (hl : 1 / 8 < a) (hu : a ≤ 1 / 6) (hp : WindowPairCap P a) :
    P c < c - 1 / 3 := by
  have ha : 0 < a := by linarith
  rcases lt_or_ge a (2 / 15) with h | h
  · have hlo : min c ((1 + (2 * ((3 : ℕ) : ℝ) - 1) * a) / 4) ≤
        (((3 : ℕ) : ℝ) + 1) * a := (min_le_left _ _).trans (by push_cast; linarith)
    obtain ⟨hw, _, hr⟩ := overlappingWindows hP ha hp c 3 (by decide) (by linarith) hch hlo
    specialize hr 1
    dsimp only at hr
    push_cast at hw hr
    rcases min_choice c ((1 + (2 * 3 - 1) * a) / 4) with he | he
    · rw [he] at hw
      linarith
    · rw [he] at hr
      rcases max_choice ((1 - 1 * a) / 2 - (1 + (2 * 3 - 1) * a) / 4)
        (c - (1 - 1 * a) / 2) with hh | hh <;> rw [hh] at hr <;> linarith
  rcases le_or_gt a (1 / 7) with h7 | h7
  · have hm := half_middle_triple (t := 3 * a) hP h30 ha hp
      (by linarith) le_rfl (by linarith)
    rw [max_eq_right (by linarith : 0 ≤ 5 * (3 * a) - 1 - 7 * a)] at hm
    have hr := reflectedShell_minimum hP ha 1 (s := c) (t := 3 * a)
      (by linarith) (by linarith)
    push_cast at hr
    rcases max_choice ((1 - 1 * a) / 2 - 3 * a) (c - (1 - 1 * a) / 2) with hh | hh <;>
      rw [hh] at hr <;> linarith
  · have hm := half_middle_triple (t := (1 + 2 * a) / 3) hP h30 ha hp
      (by linarith) (by linarith) (by linarith)
    rw [max_eq_right (by linarith : 0 ≤ 5 * ((1 + 2 * a) / 3) - 1 - 7 * a)] at hm
    linarith [Shared.profile_sub_le hP.toIsProfile (show (1 + 2 * a) / 3 ≤ c by linarith)]

end Erdos361.Reciprocal
