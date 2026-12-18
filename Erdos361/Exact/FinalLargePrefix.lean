module

public import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Windows
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The short prefix and the double of the entire prefix

At equality the fifth Lev interval of the shorter prefix bounds its
maximum from below. For the entire prefix we retain the actual limiting
maximum in the doubling estimate.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- At the switch mass the shorter prefix supplies a member for the second
reflection, including the boundary case of parameter two. -/
theorem final_large_donor (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha₁ : 17 / 100 ≤ a) (ha₂ : a ≤ 19 / 105)
    (hm : 3 / 28 ≤ P (37 / 84)) :
    11 / 63 ≤ a ∧ ∃ (y : ℕ → ℕ) (b : ℝ), b ≤ 37 / 84 - a ∧
      4 / 7 - 7 * a / 4 ≤ b ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧ ∀ᶠ n in U, y n ∈ S n := by
  have hwin := (A5.twoWindows hP h420 (by linarith) (σ := 37 / 84) (by linarith)
    (by linarith) (by linarith) (by linarith)).2
  set p := P (37 / 84 - a) with hp
  set z := max 0 (5 * (37 / 84 : ℝ) - 1 - 7 * a) with hz
  have hcases : z = 0 ∨ z = 5 * (37 / 84) - 1 - 7 * a := max_choice _ _
  have hp₀ : 0 < p := by rcases hcases with h | h <;> linarith
  obtain ⟨y, b, d, j, ρ, _, hb, _, hd, hj, hlo, _, hy, hyS, _, _, hblock⟩ :=
    A5.prefixLevBlock hP (t := 37 / 84 - a) (by linarith) hp₀
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' hp₀.le
    rcases hcases with h | h <;> linarith
  have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hres (c : ZMod 1) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = c :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  interval_cases d <;> interval_cases j
  · obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 5 (by decide)
    norm_num at hlo
    rcases one_le_or_le_one_of_block hP (hres _) hA hZ hfill with h | h <;>
      norm_num at h <;> rcases hcases with h' | h' <;> linarith
  · obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 5 (by decide)
    norm_num at hlo
    have hleft : 1 ≤ 5 * a + 4 * (b - a) - 6 * p := by
      rcases one_le_or_le_one_of_block hP (hres _) hA hZ hfill with h | h <;> norm_num at h
      · linarith
      · rcases hcases with h' | h' <;> linarith
    have ha : 11 / 63 ≤ a := by rcases hcases with h | h <;> linarith
    have hz₀ : z = 0 := by rw [hz, max_eq_left (by linarith)]
    exact ⟨ha, y, b, hb, by linarith, hy, hyS⟩
  · obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 2 (by decide)
    push_cast at hlo hA hZ
    have hplus := A5.profile_add_le_of_fill hP.toIsProfile (by decide) (s := 37 / 84)
      (t := (1 + 2 * a) / 3) (by norm_num) (by linarith) hA hZ
      (by rcases hcases with h | h <;> linarith) (by rcases hcases with h | h <;> linarith)
      hfill
    have hup := (A5.twoWindows hP h420 (by linarith) (σ := (1 + 2 * a) / 3) (by linarith)
      (by linarith) (by linarith) (by linarith)).1
    rw [max_eq_right (by linarith)] at hup
    push_cast at hplus
    linarith
  · omega

private theorem double_card {S : AddSubmonoid ℕ} {X : Finset ℕ} {x y : ℕ}
    (hxy : x ≤ y) (hX : X ⊆ Finset.Icc x y) (hS : ∀ u ∈ X, u ∈ S) :
    (X + X).card + semigroupPrefixCard S (2 * x) ≤ semigroupPrefixCard S (2 * y) + 1 := by
  classical
  let F := (Finset.Ioc (2 * x) (2 * y)).filter (· ∈ S)
  have hsub : X + X ⊆ insert (2 * x) F := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_Icc.mp (hX hu)
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_Icc.mp (hX hv)
    by_cases h : u + v = 2 * x
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, S.add_mem (hS u hu) (hS v hv)⟩))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have he : semigroupPrefixCard S (2 * y) = semigroupPrefixCard S (2 * x) + F.card :=
    semigroupPrefixCard_eq_add S (Nat.mul_le_mul_left 2 hxy)
  omega

/-- Freiman's doubling bound for a prefix of step one, with actual top
scale b possibly smaller than the cutoff. -/
theorem final_large_double {b s : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hm : 0 < P s) (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hw : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hblock : ∀ᶠ n in U, let X := prefixMembers (S n) ⌊s * n⌋₊
      leastPositive (S n) ∈ X ∧ y n ∈ X ∧ X ⊆ Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep X (leastPositive (S n)) = 1) :
    P s + min (b - a) (2 * P s) ≤ P (2 * b) - P (2 * a) := by
  let X (n : ℕ) := prefixMembers (S n) ⌊s * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hN : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have h2y : Tendsto (fun n => ((2 * y n : ℕ) : ℝ) / n) U (𝓝 (2 * b)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hy.const_mul 2
  have h2x : Tendsto (fun n => ((2 * x n : ℕ) : ℝ) / n) U (𝓝 (2 * a)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hP.scale.const_mul 2
  have hlo := profileAlongCutoffs U S P hP.toIsProfile _ _ h2x
  have hhi := profileAlongCutoffs U S P hP.toIsProfile _ _ h2y
  have h1 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hP.le_atTop
  have hbound : ∀ᶠ n in U, ((X n + X n).card : ℝ) / n +
      (semigroupPrefixCard (S n) (2 * x n) : ℝ) / n ≤
      (semigroupPrefixCard (S n) (2 * y n) : ℝ) / n + 1 / n := by
    filter_upwards [hblock] with n hn
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hxy := (Finset.mem_Icc.mp (hn.2.2.1 hn.2.1)).1
    exact_mod_cast double_card hxy hn.2.2.1 (fun _ hu => (mem_prefixMembers.mp hu).2)
  obtain ⟨c, _, _, hc⟩ := boundedTendsto U (fun n => ((X n + X n).card : ℝ) / n) 0
    (P (2 * b) + 1) (by
      filter_upwards [hbound, (hhi.add h1).eventually
        (gt_mem_nhds (show P (2 * b) + 0 < P (2 * b) + 1 by linarith))] with n hn htop
      have hpos : 0 ≤ (semigroupPrefixCard (S n) (2 * x n) : ℝ) / n := by positivity
      exact ⟨by positivity, (le_add_of_nonneg_right hpos).trans (hn.trans htop.le)⟩)
  have hfr := limitingFreiman U X 1 (P s) (b - a) c x y hblock le_rfl
    hP.le_atTop hN hm hw hc
  have hmass := le_of_tendsto_of_tendsto (hc.add hlo) (hhi.add h1) hbound
  simp only [Nat.cast_one, div_one] at hfr
  rcases min_le_iff.mp hfr with h | h <;>
    linarith [min_le_left (b - a) (2 * P s), min_le_right (b - a) (2 * P s)]

end Erdos361.Reciprocal
