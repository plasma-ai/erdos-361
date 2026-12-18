module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Z2
import Erdos361.UpperBound.Rows.T7.Shadow
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reflected mass rows of the step-one donor boxes

The `h`-fold sum of the physical donor omits each reflected member of the
profile interval. Subtracting Lev's lower bound on the sumset from the filled
length of that interval bounds the mass of the reflected row.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row4

open Shared

/-- The mass in a reflected layer above an actual step-one donor. -/
theorem profile_sub_le_of_stepOne_reflection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b c : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hp : 0 < P c) (hb : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hspan : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hev : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
      differenceStep (prefixMembers (S n) ⌊c * n⌋₊) (leastPositive (S n)) = 1 ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
      prefixMembers (S n) ⌊c * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (h : ℕ) {l u : ℝ} (hl : 1 - h * b ≤ l) (hu : u ≤ 1 - h * a) :
    P u - P l ≤ ∑ i ∈ Finset.range h, (b - a - min (b - a) ((i + 1) * P c)) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let X (n : ℕ) := prefixMembers (S n) ⌊c * n⌋₊
  let W (n : ℕ) := y n - x n
  have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  have hlarge := eventually_block_large hP.le_atTop hmass hp hspan
  let B (i n : ℕ) := min (W n) ((i + 1) * ((X n).card - 2) + 1)
  have hB (i : ℕ) : Tendsto (fun n => (B i n : ℝ) / n) U (𝓝 (min (b - a) ((i + 1) * P c))) := by
    have hsmall : Tendsto (fun n : ℕ => (2 * ((i : ℝ) + 1) - 1) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
    have hlim := hspan.min ((hmass.const_mul ((i : ℝ) + 1)).sub hsmall)
    simp only [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hlarge] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
    have hN : 2 ≤ (X n).card := by have := hn.2.1; omega
    dsimp only [B, W]
    conv_rhs => rw [Nat.cast_min, ← min_div_div_right hnR.le]
    push_cast [Nat.cast_sub hN]
    congr 1
    rw [← mul_div_assoc, ← sub_div]
    congr 1
    ring
  let D : ℝ := ∑ i ∈ Finset.range h, (b - a - min (b - a) ((i + 1) * P c))
  have hD : Tendsto (fun n => (h : ℝ) * ((W n : ℝ) / n) - ∑ i ∈ Finset.range h, (B i n : ℝ) / n)
      U (𝓝 D) := by
    simpa only [D, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_sub] using
      (hspan.const_mul (h : ℝ)).sub (tendsto_finsetSum (Finset.range h) fun i _ => hB i)
  have htrim (ε : ℝ) (hε : 0 < ε) : P (u - ε) - P (l + ε) ≤ D := by
    let ε' := ε / (h + 1)
    have hε' : 0 < ε' := by dsimp only [ε']; positivity
    have hhε' : (h : ℝ) * ε' ≤ ε := by
      dsimp only [ε']
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    refine le_of_tendsto_of_tendsto ((hP.tendsto (u - ε)).sub (hP.tendsto (l + ε))) hD ?_
    filter_upwards [hev, hlarge, hP.omits,
      hP.scale.eventually (gt_mem_nhds (lt_add_of_pos_right a hε')),
      hb.eventually (lt_mem_nhds (sub_lt_self b hε'))] with n hn hg hnot hxn hyn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hg.1
    have hxn' := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hnR).mp hxn).le (Nat.cast_nonneg (α := ℝ) h)
    have hyn' := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hnR).mp hyn).le (Nat.cast_nonneg (α := ℝ) h)
    let A := prefixMembers (S n) ⌊(u - ε) * n⌋₊ \ prefixMembers (S n) ⌊(l + ε) * n⌋₊
    have hfin := T7.card_reflected_le (j := 1) (h := h) (A := A) (d := 1)
      (show 1 ≤ (1 : ℕ) by decide) (fun z hz => (mem_prefixMembers.mp hz).2)
      hn.2.2.1 hn.1 hn.2.2.2 hg.2.1 hn.2.1 hnot (by
        intro z hz
        obtain ⟨hzU, hzL⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨⟨hzpos, hzup⟩, hzS⟩ := mem_prefixMembers.mp hzU
        have hzl : ⌊(l + ε) * n⌋₊ < z := by
          by_contra! hz'
          exact hzL (mem_prefixMembers.mpr ⟨⟨hzpos, hz'⟩, hzS⟩)
        have hzR := T7.le_of_le_floor hzpos hzup
        have hzL' := Nat.lt_of_floor_lt hzl
        have hL := mul_le_mul_of_nonneg_right hl hnR.le
        have hU := mul_le_mul_of_nonneg_right hu hnR.le
        have hh := mul_le_mul_of_nonneg_right hhε' hnR.le
        refine ⟨hzS, Subsingleton.elim _ _, ?_, ?_⟩
        · rw [one_mul]
          exact_mod_cast (show (z : ℝ) + h * x n ≤ n by nlinarith only [hzR, hxn', hU, hh])
        · rw [one_mul]
          exact_mod_cast (show (n : ℝ) ≤ z + h * y n by nlinarith only [hzL', hyn', hL, hh]))
    have hfinR : (A.card : ℝ) + ∑ i ∈ Finset.range h, (B i n : ℝ) ≤ (h : ℝ) * W n := by
      exact_mod_cast (by simpa only [Nat.div_one, B, W] using hfin :
        A.card + ∑ i ∈ Finset.range h, B i n ≤ h * W n)
    have hcard : (semigroupPrefixCard (S n) ⌊(u - ε) * n⌋₊ : ℝ) ≤
        A.card + semigroupPrefixCard (S n) ⌊(l + ε) * n⌋₊ := by
      rw [← card_prefixMembers, ← card_prefixMembers]
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    change (semigroupPrefixCard (S n) ⌊(u - ε) * n⌋₊ : ℝ) / n -
      (semigroupPrefixCard (S n) ⌊(l + ε) * n⌋₊ : ℝ) / n ≤
      (h : ℝ) * ((W n : ℝ) / n) - ∑ i ∈ Finset.range h, (B i n : ℝ) / n
    rw [← sub_div, ← Finset.sum_div, ← mul_div_assoc, ← sub_div, div_le_div_iff_of_pos_right hnR]
    linarith only [hfinR, hcard]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 2 := by positivity
  have hu' := profile_sub_le hP.toIsProfile (show u - ε / 2 ≤ u by linarith)
  have hl' := profile_sub_le hP.toIsProfile (show l ≤ l + ε / 2 by linarith)
  linarith only [hu', hl', htrim (ε / 2) hε']

end Erdos361.Row4
