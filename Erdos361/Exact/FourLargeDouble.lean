module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The double of a prefix of difference step one

Freiman's bound gives three times the original mass once the span
is at least twice the mass. Every sum lies between twice the minimum
and twice the cutoff, so this mass is visible in the profile.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

private theorem four_double_card {S : AddSubmonoid ℕ} {E : ℕ} (hle : leastPositive S ≤ E) :
    let X := prefixMembers S E
    (X + X).card + semigroupPrefixCard S (2 * leastPositive S) ≤
      semigroupPrefixCard S (2 * E) + 1 := by
  classical
  let x := leastPositive S
  let X := prefixMembers S E
  let Y := (Finset.Ioc (2 * x) (2 * E)).filter (· ∈ S)
  have hsub : X + X ⊆ insert (2 * x) Y := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    have hu₀ : x ≤ u := leastPositive_le_of_mem_prefixMembers hu
    have hv₀ : x ≤ v := leastPositive_le_of_mem_prefixMembers hv
    obtain ⟨⟨-, huE⟩, huS⟩ := mem_prefixMembers.mp hu
    obtain ⟨⟨-, hvE⟩, hvS⟩ := mem_prefixMembers.mp hv
    rcases eq_or_lt_of_le (show 2 * x ≤ u + v by omega) with h | h
    · exact Finset.mem_insert.mpr (.inl h.symm)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨h, by omega⟩, S.add_mem huS hvS⟩))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have he : semigroupPrefixCard S (2 * E) = semigroupPrefixCard S (2 * x) + Y.card :=
    Shared.semigroupPrefixCard_eq_add S (Nat.mul_le_mul_left 2 hle)
  change (X + X).card + semigroupPrefixCard S (2 * x) ≤ semigroupPrefixCard S (2 * E) + 1
  omega

theorem four_large_double {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hs : 0 < s) (hm : 0 < P s) (hspan : 2 * P s ≤ s - a)
    (hw : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (s - a)))
    (hblock : ∀ᶠ n in U, let X := prefixMembers (S n) ⌊s * n⌋₊
      leastPositive (S n) ∈ X ∧ y n ∈ X ∧ X ⊆ Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep X (leastPositive (S n)) = 1) :
    3 * P s ≤ P (2 * s) - P (2 * a) := by
  let E (n : ℕ) := ⌊s * n⌋₊
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let x (n : ℕ) := leastPositive (S n)
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hs.le))
  have hN : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have h2E : Tendsto (fun n => ((2 * E n : ℕ) : ℝ) / n) U (𝓝 (2 * s)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hE.const_mul 2
  have h2x : Tendsto (fun n => ((2 * x n : ℕ) : ℝ) / n) U (𝓝 (2 * a)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hP.scale.const_mul 2
  have hlo := Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ h2x
  have hhi := Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ h2E
  have h1 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hP.le_atTop
  have hbound : ∀ᶠ n in U, ((X n + X n).card : ℝ) / n +
      (semigroupPrefixCard (S n) (2 * x n) : ℝ) / n ≤
      (semigroupPrefixCard (S n) (2 * E n) : ℝ) / n + 1 / n := by
    filter_upwards [hblock] with n hn
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact_mod_cast four_double_card (mem_prefixMembers.mp hn.1).1.2
  obtain ⟨c, -, -, hc⟩ := Shared.boundedTendsto U (fun n => ((X n + X n).card : ℝ) / n) 0
    (P (2 * s) + 1) (by
      filter_upwards [hbound, (hhi.add h1).eventually
        (gt_mem_nhds (show P (2 * s) + 0 < P (2 * s) + 1 by linarith))] with n hn htop
      have hpos : 0 ≤ (semigroupPrefixCard (S n) (2 * x n) : ℝ) / n := by positivity
      exact ⟨by positivity, (le_add_of_nonneg_right hpos).trans (hn.trans htop.le)⟩)
  have hfr := Shared.limitingFreiman U X 1 (P s) (s - a) c x y hblock le_rfl
    hP.le_atTop hN hm hw hc
  have hmass := le_of_tendsto_of_tendsto (hc.add hlo) (hhi.add h1) hbound
  simp only [Nat.cast_one, div_one] at hfr
  rcases min_le_iff.mp hfr with h | h <;> linarith

end Erdos361.Reciprocal
