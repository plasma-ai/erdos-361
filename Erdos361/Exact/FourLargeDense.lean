module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality in the two reflections above two fifths

If the double has mass at least three quarters of the cutoff,
reflection forces a dense interval around one sixth or a full
interval above one third. Both alternatives are impossible.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- In a dense interval straddling one sixth, two members sum to
one third of the target. -/
private theorem four_sixth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b : ℝ} (hP : StandingProfile U S P a) (h3 : ∀ᶠ n in U, 3 ∣ n)
    (ha : a < 1 / 6) (hb : 1 / 6 < b) (hm : b - a ≤ P b) : False := by
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have ht : Tendsto (fun n : ℕ => (⌊b * n⌋₊ : ℝ) / n) U (𝓝 b) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith : 0 ≤ b)))
  have hthird : Tendsto (fun n : ℕ => (⌊(1 / 3 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (1 / 3)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 3)))
  have hh := (Shared.shellGap U S P a _ _ a b hP hP.scale ht (by linarith)).1 _ _ hthird
    (by linarith) (by linarith)
  obtain ⟨n, hn, hmem, hmiss⟩ := (h3.and (hh.and hP.omits)).exists
  have he : ⌊(1 / 3 : ℝ) * n⌋₊ = n / 3 := by
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 3
  rw [he] at hmem
  apply hmiss
  simpa only [smul_eq_mul, Nat.mul_div_cancel' hn] using (S n).nsmul_mem hmem 3

/-- The full interval above one third leaves a gap below it that
costs too much of the required mass. -/
private theorem four_third {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (hs0 : 2 / 5 < s)
    (hs1 : s < 5 / 12) (ha : a = 1 / 6) (hm : s / 4 ≤ P s)
    (hfull : s - 1 / 3 ≤ P s - P (1 / 3)) : False := by
  have hlim (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le ht))
  have hgap := (Shared.shellGap U S P a _ _ (1 / 3) s hP (hlim _ (by norm_num))
    (hlim _ (by linarith)) (by linarith)).2
  have heq := (Shared.exclusion U S P (1 - 2 * s) (1 / 3) hP.toIsProfile hP.omits (by
    intro z ζ hlo hhi hz hζ
    exact (hgap z ζ hz hζ ⟨by linarith, by linarith⟩).elim)).2
  let δ := (5 * s - 2) / 40
  have hg := heq (1 - 2 * s + δ) (1 / 3 - δ) (by unfold δ; linarith)
    (by unfold δ; linarith) (by unfold δ; linarith) (by unfold δ; linarith)
  have hlo := Shared.profile_sub_le hP.toIsProfile
    (show a ≤ 1 - 2 * s + δ by unfold δ; linarith)
  have hhi := Shared.profile_sub_le hP.toIsProfile (show 1 / 3 - δ ≤ s by unfold δ; linarith)
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  unfold δ at *
  linarith

/-- The double lies between twice the minimum and twice the cutoff.
The profile on that interval cannot have mass three quarters of s. -/
theorem four_large_dense {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h3 : ∀ᶠ n in U, 3 ∣ n)
    (hs0 : 2 / 5 < s) (hs1 : s < 5 / 12) (ha : 3 * s / 8 ≤ a) (ha' : 2 * a ≤ s)
    (hm : s / 4 ≤ P s) (hd : 3 * s / 4 ≤ P (2 * s) - P (2 * a)) : False := by
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hwidth := Shared.profile_sub_le hP.toIsProfile ha'
  have hu := reflectedShell_minimum hP (by linarith) 0 (show 0 ≤ a by linarith)
    (show a ≤ 2 * s by linarith)
  have ho := reflectedShell_minimum hP (by linarith) 2 (show 0 ≤ 2 * a by linarith) ha'
  simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat] at hu ho
  have hupper : P (2 * s) ≤ 1 / 2 - a := (le_max_iff.mp hu).elim
    (fun h => by linarith) (fun h => by linarith)
  have hboth : P (2 * s) = 1 / 2 - a ∧ P s - P (2 * a) = s - 1 / 2 + a := by
    rcases le_max_iff.mp ho with h | h
    · exfalso; linarith
    · constructor <;> linarith
  obtain ⟨hleft, hright⟩ := hboth
  rcases lt_or_eq_of_le (show a ≤ 1 / 6 by linarith) with h | h
  · have hp := Shared.pairCountLimit U S P hP.toIsProfile hP.omits (1 - 2 * s) (2 * s)
      (by linarith) (by linarith) (by linarith)
    rw [show 1 - (1 - 2 * s) = 2 * s by ring] at hp
    exact four_sixth hP h3 h (show 1 / 6 < 1 - 2 * s by linarith) (by linarith)
  · apply four_third hP hs0 hs1 h hm
    rw [show 1 / 3 = 2 * a by linarith]
    linarith

end Erdos361.Reciprocal
