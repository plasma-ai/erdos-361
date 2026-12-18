module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Growth of the O1 donor

Donor sums lie in the corresponding multiple of the donor window. When the donor has step `1`
and its span exceeds three times its mass, Lev's increments are unsaturated at arities two and
three. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

open Shared

/-- Lev's two unsaturated increments, with a common allowance for the finite endpoint errors. -/
private theorem o1_card_growth {X : Finset ℕ} {lo hi m : ℕ} (hlo : lo ∈ X) (hhi : hi ∈ X)
    (hX : X ⊆ Finset.Icc lo hi) (hstep : differenceStep X lo = 1) (hcard : 3 ≤ X.card)
    (hspan : 3 * X.card ≤ hi - lo) (hm : m = 2 ∨ m = 3) :
    (if m = 2 then 3 else 6) * X.card ≤ (m • X).card + 8 := by
  have h₂ := Anchors.card_nsmul_add_min_le hlo hhi hX hstep hcard 1
  have h₃ := Anchors.card_nsmul_add_min_le hlo hhi hX hstep hcard 2
  rw [one_nsmul, min_eq_right (by omega)] at h₂
  rw [min_eq_right (by omega)] at h₃
  norm_num at h₂ h₃
  rcases hm with rfl | rfl <;> norm_num <;> omega

/-- A lower limit for the normalized size of a donor sumset bounds its profile window. -/
theorem o1_growth_of_card_lower {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b c : ℝ} (hP : StandingProfile U S P a) (hbc : b ≤ c)
    {X : ℕ → Finset ℕ} {hi : ℕ → ℕ}
    (htop : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 b))
    (hev : ∀ᶠ n in U, (∀ z ∈ X n, z ∈ S n) ∧ leastPositive (S n) ∈ X n ∧
      X n ⊆ Finset.Icc (leastPositive (S n)) (hi n))
    (m : ℕ) {f : ℕ → ℝ} {q e : ℝ} (hL : Tendsto f U (𝓝 q))
    (hF : ∀ᶠ n in U, f n ≤ (((m • X n).card : ℝ) / n) + e / n) :
    q ≤ P (m * c) - P (m * a) := by
  classical
  let lo (n : ℕ) := leastPositive (S n)
  have hHi : Tendsto (fun n => ((m * hi n : ℕ) : ℝ) / n) U (𝓝 (m * b)) := by
    simpa only [Nat.cast_mul, mul_div_assoc] using htop.const_mul (m : ℝ)
  have hLo : Tendsto (fun n => ((m * lo n : ℕ) : ℝ) / n) U (𝓝 (m * a)) := by
    simpa only [lo, Nat.cast_mul, mul_div_assoc] using hP.scale.const_mul (m : ℝ)
  have hUpper := profileAlongCutoffs U S P hP.toIsProfile (fun n => m * hi n) _ hHi
  have hLower := profileAlongCutoffs U S P hP.toIsProfile (fun n => m * lo n) _ hLo
  have hErr := (tendsto_const_div_atTop_nhds_zero_nat (1 + e)).mono_left hP.le_atTop
  have hR := (hUpper.sub hLower).add hErr
  have hle : q ≤ P (m * b) - P (m * a) + 0 := by
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [hev, hF] with n hn hFn
    obtain ⟨hXS, hLo, hX⟩ := hn
    have hlo : lo n ≤ hi n := (Finset.mem_Icc.mp (hX hLo)).2
    have hml : m * lo n ≤ m * hi n := Nat.mul_le_mul_left _ hlo
    let G := ((Finset.Ioc (m * lo n) (m * hi n)).filter (· ∈ S n))
    have hsub : m • X n ⊆ insert (m * lo n) G := by
      intro z hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_Icc.mp (Anchors.nsmul_subset_Icc hX m hz)
      rcases eq_or_lt_of_le hz₁ with h | h
      · rw [← h]
        exact Finset.mem_insert_self _ _
      · rw [← Nat.mul_add, Nat.add_sub_of_le hlo] at hz₂
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨h, hz₂⟩, Anchors.mem_of_mem_nsmul hXS hz⟩)
    have hC : (m • X n).card ≤ G.card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hcount := semigroupPrefixCard_eq_add (S n) hml
    change semigroupPrefixCard (S n) (m * hi n) = semigroupPrefixCard (S n) (m * lo n) + G.card at hcount
    have hC' : ((m • X n).card : ℝ) ≤ (G.card : ℝ) + 1 := by exact_mod_cast hC
    change f n ≤
      (semigroupPrefixCard (S n) (m * hi n) : ℝ) / n -
        (semigroupPrefixCard (S n) (m * lo n) : ℝ) / n + (1 + e) / n
    rw [hcount, Nat.cast_add, ← sub_div, add_sub_cancel_left]
    calc
      f n ≤ ((m • X n).card : ℝ) / n + e / n := hFn
      _ ≤ ((G.card : ℝ) + 1) / n + e / n :=
        add_le_add_left (div_le_div_of_nonneg_right hC' (Nat.cast_nonneg n)) _
      _ = _ := by rw [add_div, add_div 1 e, add_assoc]
  have hmono := profile_monotone hP.toIsProfile (mul_le_mul_of_nonneg_left hbc (Nat.cast_nonneg m))
  linarith

/-- Two or three step-one donor copies give the growth row in original physical units. -/
theorem o1_growth_stepOne_of_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b c : ℝ} (hP : StandingProfile U S P a) (hp : 0 < P c) (hbc : b ≤ c) (hspan : 3 * P c < b - a)
    {X : ℕ → Finset ℕ} {hi : ℕ → ℕ}
    (hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P c)))
    (htop : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 b))
    (hev : ∀ᶠ n in U, (∀ z ∈ X n, z ∈ S n) ∧ leastPositive (S n) ∈ X n ∧ hi n ∈ X n ∧
      X n ⊆ Finset.Icc (leastPositive (S n)) (hi n) ∧ differenceStep (X n) (leastPositive (S n)) = 1)
    {m : ℕ} (hm : m = 2 ∨ m = 3) :
    ((if m = 2 then 3 else 6 : ℕ) : ℝ) * P c ≤ P (m * c) - P (m * a) := by
  let lo (n : ℕ) := leastPositive (S n)
  let κ : ℕ := if m = 2 then 3 else 6
  have hwidth : Tendsto (fun n => ((hi n - lo n : ℕ) : ℝ) / n) U (𝓝 (b - a)) := by
    refine (htop.sub hP.scale).congr' ?_
    filter_upwards [hev] with n hn
    have hle := (Finset.mem_Icc.mp (hn.2.2.2.1 hn.2.1)).2
    rw [Nat.cast_sub hle, sub_div]
  have hw : ∀ᶠ n in U, 3 * (X n).card ≤ hi n - lo n := by
    have hlim := (hwidth.sub (hmass.const_mul 3)).eventually (lt_mem_nhds (sub_pos.mpr hspan))
    filter_upwards [hlim, hP.le_atTop (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← mul_div_assoc, ← sub_div, div_pos_iff_of_pos_right hn', sub_pos] at h
    exact_mod_cast h.le
  refine o1_growth_of_card_lower hP hbc htop (hev.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.2.1⟩)
    m (hmass.const_mul (κ : ℝ)) (e := 8) ?_
  filter_upwards [hev, hw, eventually_block_large hP.le_atTop hmass hp hwidth] with n hn hwn hcard
  obtain ⟨_, hlo, hhi, hX, hstep⟩ := hn
  have hN : κ * (X n).card ≤ (m • X n).card + 8 := o1_card_growth hlo hhi hX hstep hcard.2.1 hwn hm
  rw [← mul_div_assoc, ← Nat.cast_mul, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hN) (Nat.cast_nonneg _)

/-- The step-one growth bound when the Lev parameter is `5`. -/
theorem o1_growth_stepOne {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b c : ℝ} (hP : StandingProfile U S P a) (hp : 0 < P c) (hbc : b ≤ c) (hspan : 5 * P c ≤ b - a)
    {X : ℕ → Finset ℕ} {hi : ℕ → ℕ}
    (hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P c)))
    (htop : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 b))
    (hev : ∀ᶠ n in U, (∀ z ∈ X n, z ∈ S n) ∧ leastPositive (S n) ∈ X n ∧ hi n ∈ X n ∧
      X n ⊆ Finset.Icc (leastPositive (S n)) (hi n) ∧ differenceStep (X n) (leastPositive (S n)) = 1)
    {m : ℕ} (hm : m = 2 ∨ m = 3) :
    ((if m = 2 then 3 else 6 : ℕ) : ℝ) * P c ≤ P (m * c) - P (m * a) :=
  o1_growth_stepOne_of_width hP hp hbc (by linarith) hmass htop hev hm

end Erdos361.Row6
