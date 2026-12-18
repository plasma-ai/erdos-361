module

public import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Rows.Row10.Row
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Reciprocal.LevGrowth
import Erdos361.Exact.RigidLevNormalize
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Full span and doubling beyond one third

The order-five upper bound is strictly increasing, so a competitive
prefix reaches its cutoff. The gcd divides six by packing. A saturated
second Lev increment would force the subsequent increments to fill
the diameter, contradicting omission of the target.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

theorem ramp_more_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a y : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n) (hl : 1 / 3 ≤ y) (hu : y ≤ 17 / 36) :
    P y ≤ (2 * y - 1 / 4) / 5 := by
  have hrow := row10_holds y (by norm_num; exact hl) (by norm_num; exact hu)
  have h := Shared.profileLeOfThreshold U S P 6 y _ hP.toIsProfile (by linarith)
    (hd.and hP.omits) hrow
  norm_num at h
  linarith

theorem ramp_more_span {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n) (hc : 1 / 3 < c) (hc' : c ≤ 3 / 8)
    (hm : (2 * c - 1 / 4) / 5 ≤ P c) :
    Tendsto (fun n => (((prefixMembers (S n) ⌊c * n⌋₊).sup id : ℕ) : ℝ) / n) U (𝓝 c) := by
  obtain ⟨y, b, _, hbc, hb, hy, _, htop⟩ :=
    exists_prefixTop hP (by linarith : 0 ≤ c) (by linarith : 0 < P c)
  have heq : b = c := by
    have hx := Shared.profile_monotone hP.toIsProfile (le_max_left b (1 / 3))
    have hu := ramp_more_cap hP hd (le_max_right b (1 / 3))
      (max_le (by linarith) (by norm_num))
    rw [hb] at hx
    rcases le_total b (1 / 3) with h | h
    · rw [max_eq_right h] at hu hx
      linarith
    · rw [max_eq_left h] at hu hx
      linarith
  subst b
  apply hy.congr'
  filter_upwards [htop] with n h
  have hsup : (prefixMembers (S n) ⌊c * n⌋₊).sup id = y n := le_antisymm
    (Finset.sup_le fun _ hz => (Finset.mem_Icc.mp (h.2.2 hz)).2)
    (Finset.le_sup (f := id) h.2.1)
  rw [hsup]

private theorem ramp_more_finite {n E : ℕ} {S : AddSubmonoid ℕ} {A : Finset ℕ}
    (hd : 6 ∣ n) (hn : n ∉ S) (hs : A ⊆ Finset.Icc 1 E) (ha : ∀ x ∈ A, x ∈ S)
    (hl : n ≤ 12 * A.card) (hu : 2 * E ≤ n) (hm : E < 4 * (A.card - 1)) :
    A.gcd id = 1 ∧ 3 * A.card ≤ (insert 0 A + insert 0 A).card := by
  obtain ⟨d, L, B, hgd, hdpos, hcard, _, hE, hz, ht, hB, hg, hb, hscale, heq⟩ :=
    rigid_lev_normalize hs (by omega)
  have hd3 : d ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul_right L (show 4 ≤ d by omega)
    omega
  have hdvd := dvd_trans (by interval_cases d <;> decide : d ∣ 6) hd
  have hSB (x : ℕ) (hx : x ∈ B) : d * x ∈ S := by
    by_cases hx0 : x = 0
    · simp [hx0]
    exact ha _ (hscale x hx hx0)
  have hspan : 2 * (B.card - 2) < L := by
    by_contra! h
    have hfull (j : ℕ) : B.card + j * L ≤ (repeatedSumset B (j + 1)).card := by
      induction j with
      | zero => simp [repeatedSumset]
      | succ j ih =>
        have hle := Nat.mul_le_mul_right (B.card - 2) (show 2 ≤ j + 1 + 1 by omega)
        have hstep := lev_growth hz ht hB hg (by omega) (j + 1)
        rw [min_eq_left (by omega : L ≤ (j + 1 + 1) * (B.card - 2) + 1)] at hstep
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact (Nat.add_le_add_right ih L).trans hstep
    have hL : L ≤ d * L := Nat.le_mul_of_pos_left _ hdpos
    have homit := rigid_lev_omission (J := 12) hn hdvd hdpos hSB hB (by omega)
    have hgrowth := hfull 11
    rw [show 11 + 1 = 12 by rfl] at hgrowth
    interval_cases d <;> omega
  have hd1 : d = 1 := by
    by_contra h
    have := Nat.mul_le_mul_right L (show 2 ≤ d by omega)
    omega
  have h2 := lev_growth hz ht hB hg (by omega) 1
  rw [show repeatedSumset B 1 = B from one_nsmul B,
    show repeatedSumset B (1 + 1) = B + B from two_nsmul B] at h2
  rw [← heq hd1]
  exact ⟨by omega, by omega⟩

theorem ramp_more_double {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n) (hc : 1 / 3 < c) (hc' : c ≤ 3 / 8)
    (hm : (2 * c - 1 / 4) / 5 ≤ P c) (hu : P (2 * c) ≤ 3 * P c) :
    (∀ᶠ n in U, (prefixMembers (S n) ⌊c * n⌋₊).gcd id = 1) ∧
    Tendsto (fun n => (((insert 0 (prefixMembers (S n) ⌊c * n⌋₊)) +
      (insert 0 (prefixMembers (S n) ⌊c * n⌋₊))).card : ℝ) / n) U (𝓝 (3 * P c)) := by
  let C (n : ℕ) := prefixMembers (S n) ⌊c * n⌋₊
  let B (n : ℕ) := insert 0 (C n)
  have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hlim : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  have hpos := hP.le_atTop (eventually_gt_atTop 0)
  have hlo : ∀ᶠ n in U, (C n).gcd id = 1 ∧
      3 * ((C n).card : ℝ) / n ≤ ((B n + B n).card : ℝ) / n := by
    filter_upwards [hd, hP.omits, hpos,
      (hlim.sub hone).eventually (lt_mem_nhds (by linarith : c / 4 < P c - 0))]
      with n hd hn hn0 h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hf := Nat.floor_le (mul_nonneg (show 0 ≤ c by linarith) hn'.le)
    rw [← sub_div, lt_div_iff₀ hn'] at h
    have hl : n ≤ 12 * (C n).card := by
      exact_mod_cast (show (n : ℝ) ≤ 12 * (C n).card by
        linarith [mul_lt_mul_of_pos_right hc hn'])
    have hus : 2 * ⌊c * n⌋₊ ≤ n := by
      exact_mod_cast (show 2 * (⌊c * n⌋₊ : ℝ) ≤ n by
        linarith [mul_le_mul_of_nonneg_right hc' hn'.le])
    have hms : ⌊c * n⌋₊ + 4 < 4 * (C n).card := by
      exact_mod_cast (show (⌊c * n⌋₊ : ℝ) + 4 < 4 * (C n).card by linarith)
    obtain ⟨hg, h2⟩ := ramp_more_finite (A := C n) hd hn
      (fun _ hx => Finset.mem_Icc.mpr (mem_prefixMembers.mp hx).1)
      (fun _ hx => (mem_prefixMembers.mp hx).2) hl hus (by omega)
    exact ⟨hg, div_le_div_of_nonneg_right (by exact_mod_cast h2) hn'.le⟩
  refine ⟨hlo.mono fun _ h => h.1, ?_⟩
  have hup : ∀ᶠ n in U, ((B n + B n).card : ℝ) / n ≤ prefixDensity (S n) n (2 * c) + 1 / n := by
    filter_upwards [hpos] with n hn
    have hf := Nat.floor_le (mul_nonneg (show 0 ≤ c by linarith) (Nat.cast_nonneg n))
    have hmem (x : ℕ) (hx : x ∈ B n) : x ≤ ⌊c * n⌋₊ ∧ x ∈ S n := by
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact ⟨Nat.zero_le _, (S n).zero_mem⟩
      exact ⟨(mem_prefixMembers.mp h).1.2, (mem_prefixMembers.mp h).2⟩
    have hsub : B n + B n ⊆ insert 0 (prefixMembers (S n) ⌊2 * c * n⌋₊) := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨hx', hxS⟩ := hmem x hx
      obtain ⟨hy', hyS⟩ := hmem y hy
      by_cases h : x + y = 0
      · rw [h]
        exact Finset.mem_insert_self ..
      refine Finset.mem_insert_of_mem (mem_prefixMembers.mpr
        ⟨⟨by omega, Nat.le_floor ?_⟩, (S n).add_mem hxS hyS⟩)
      rw [Nat.cast_add]
      linarith [Nat.cast_le (α := ℝ) |>.mpr hx', Nat.cast_le (α := ℝ) |>.mpr hy']
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)
    rw [prefixDensity, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg n)
  have hlow := hlim.const_mul 3
  have hhigh := (hP.tendsto (2 * c)).add hone
  rw [add_zero] at hhigh
  have hlower : ∀ᶠ n in U, 3 * (((C n).card : ℝ) / n) ≤ ((B n + B n).card : ℝ) / n :=
    hlo.mono fun _ h => by rw [← mul_div_assoc]; exact h.2
  have heq := le_antisymm (le_of_tendsto_of_tendsto hlow hhigh
    (hlower.and hup |>.mono fun _ h => h.1.trans h.2)) hu
  rw [← heq] at hhigh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh hlower hup

end Erdos361.Reciprocal
