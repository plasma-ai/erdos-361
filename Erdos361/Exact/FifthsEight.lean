module

public import Erdos361.UpperBound.Anchors.A7.Projection
public import Erdos361.UpperBound.Shared.Basic
import all Erdos361.Exact.FourLargeProjection
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.T3.Reflect
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Order eight at two fifths

If three labels survive, the target is four modulo eight and every
nonzero label is odd. Doubling one such class and reflecting in the
target costs enough width to force the mass below one tenth.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Three labels whose triple misses the target admit a nonzero
label whose quadruple is the target. -/
private theorem fifths_eight_target {n : ℕ} (h30 : 30 ∣ n) (C : Finset (ZMod 8))
    (h0 : 0 ∈ C) (hc : C.card = 3) (hmiss : (n : ZMod 8) ∉ C + C + C) :
    ∃ r ∈ C, (n : ZMod 8) = (r + r) + (r + r) := by
  have h4 : 4 ∣ n := by
    by_contra h
    have := four_eight h30 h C h0 hmiss
    omega
  have h8 : ¬ 8 ∣ n := by
    intro h
    apply hmiss
    rw [(ZMod.natCast_eq_zero_iff n 8).mpr h]
    simpa using Finset.add_mem_add (Finset.add_mem_add h0 h0) h0
  have hn : (n : ZMod 8) = 4 := by
    rw [← ZMod.natCast_mod n 8, show n % 8 = 4 by omega]
    norm_num
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < (C.erase 0).card by
    rw [Finset.card_erase_of_mem h0]
    omega)
  obtain ⟨hr0, hrC⟩ := Finset.mem_erase.mp hr
  have key : ∀ r : ZMod 8, r ≠ 0 → 4 ≠ r → 4 ≠ r + r → 4 = (r + r) + (r + r) := by
    decide +kernel
  refine ⟨r, hrC, ?_⟩
  rw [hn] at hmiss ⊢
  apply key r hr0 <;> intro h <;> apply hmiss <;> rw [h]
  · simpa using Finset.add_mem_add (Finset.add_mem_add hrC h0) h0
  · simpa using Finset.add_mem_add (Finset.add_mem_add hrC hrC) h0

/-- Count the other classes by width and the chosen class by reflection. -/
private theorem fifths_eight_bound {S : AddSubmonoid ℕ} {n E : ℕ}
    (h30 : 30 ∣ n) (hn : n ∉ S) (hx : n ≤ 8 * leastPositive S) (hE : 5 * E ≤ 2 * n)
    (hdiv : 8 ∣ 2 * leastPositive S)
    (hcard : (Row13.largeSupport S (2 * leastPositive S) E 8).card ≤ 3)
    (hmiss : (n : ZMod 8) ∉ (let C := Row13.largeSupport S (2 * leastPositive S) E 8;
      C + C + C)) : 80 * semigroupPrefixCard S E ≤ 7 * n + 220 := by
  classical
  let C := Row13.largeSupport S (2 * leastPositive S) E 8
  change C.card ≤ 3 at hcard
  by_cases hsmall : C.card ≤ 2
  · have h := (A7.prefix_card_mul_le (E := E) (S := S) (by decide : 0 < 8) hdiv).trans
      (Nat.mul_le_mul_right _ hsmall)
    omega
  have hc : C.card = 3 := by omega
  have h0 : (0 : ZMod 8) ∈ C := by
    simpa using A7.mem_largeSupport (E := E) hdiv S.zero_mem (Nat.zero_le E)
  obtain ⟨r, hr, hn4⟩ := fifths_eight_target h30 C h0 hc hmiss
  let X := prefixMembers S E
  let F (i : ZMod 8) := X.filter (fun z : ℕ => (z : ZMod 8) = i)
  have hX : ∀ z ∈ X, (z : ZMod 8) ∈ C := fun z hz =>
    A7.mem_largeSupport hdiv (mem_prefixMembers.mp hz).2 (mem_prefixMembers.mp hz).1.2
  have hsplit : semigroupPrefixCard S E = (F r).card + ∑ i ∈ C.erase r, (F i).card := by
    rw [← card_prefixMembers]
    change X.card = _
    rw [Finset.card_eq_sum_card_fiberwise hX]
    exact (Finset.add_sum_erase C (fun i => (F i).card) hr).symm
  have hrest : 8 * (∑ i ∈ C.erase r, (F i).card) ≤ 2 * (E - leastPositive S + 8) := by
    rw [Finset.mul_sum]
    have hf (i : ZMod 8) (_ : i ∈ C.erase r) :
        8 * (F i).card ≤ E - leastPositive S + 8 := by
      apply card_mul_le_of_same_label (by decide : 0 < 8) _ i
      intro z hz
      obtain ⟨hzX, hzr⟩ := Finset.mem_filter.mp hz
      exact ⟨leastPositive_le_of_mem_prefixMembers hzX, (mem_prefixMembers.mp hzX).1.2, hzr⟩
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_erase_of_mem hr, hc,
      show (3 : ℕ) - 1 = 2 by decide] using Finset.sum_le_sum hf
  rcases (F r).eq_empty_or_nonempty with hF | hF
  · rw [hF, Finset.card_empty] at hsplit
    omega
  have hxE : leastPositive S ≤ E := by
    obtain ⟨z, hz⟩ := hF
    have hzX := (Finset.mem_filter.mp hz).1
    exact (leastPositive_le_of_mem_prefixMembers hzX).trans (mem_prefixMembers.mp hzX).1.2
  have hgrowth := Shared.sumsetGrowth 2 ![F r, F r] (by norm_num) fun i => by
    fin_cases i <;> exact hF
  rw [Fin.sum_univ_two] at hgrowth
  change (F r).card + (F r).card ≤ (0 + F r + F r).card + 1 at hgrowth
  rw [zero_add] at hgrowth
  have hrefl := card_le_of_reflect (e := 8) (c := r + r) (u := 2 * leastPositive S)
    (v := 2 * E) (by norm_num) hn (by omega) (by omega) hn4 (F r + F r) (by
      intro z hz
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨hpX, hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqX, hqr⟩ := Finset.mem_filter.mp hq
      have hp₁ := leastPositive_le_of_mem_prefixMembers hpX
      have hq₁ := leastPositive_le_of_mem_prefixMembers hqX
      have hp₂ := (mem_prefixMembers.mp hpX).1.2
      have hq₂ := (mem_prefixMembers.mp hqX).1.2
      refine ⟨S.add_mem (mem_prefixMembers.mp hpX).2 (mem_prefixMembers.mp hqX).2,
        by omega, by omega, ?_⟩
      rw [Nat.cast_add, hpr, hqr])
  omega

/-- An order-eight quotient cannot carry one tenth of the target
through two fifths at minimum scales at least two fifteenths. -/
theorem fifths_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n)) (ha : 2 / 15 ≤ a)
    (hm : P (2 / 5) = 1 / 10)
    (h8 : ∀ᶠ n in U, 8 ∣ 2 * leastPositive (S n) ∧
      let C := Row13.largeSupport (S n) (2 * leastPositive (S n)) ⌊(2 : ℝ) / 5 * n⌋₊ 8
      C.card ≤ 3 ∧ (n : ZMod 8) ∉ C + C + C) : False := by
  let E (n : ℕ) := ⌊(2 : ℝ) / 5 * n⌋₊
  let N (n : ℕ) := semigroupPrefixCard (S n) (E n)
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (P (2 / 5))) := hP.tendsto _
  have hx := hP.scale.eventually (lt_mem_nhds (show 1 / 8 < a by linarith))
  have hδ := (tendsto_const_div_atTop_nhds_zero_nat (220 : ℝ)).mono_left hP.le_atTop
  have hlim := le_of_tendsto_of_tendsto (hN.const_mul 80) (hδ.const_add 7) (by
    filter_upwards [hS, hP.omits, h8, hx, hP.le_atTop (eventually_gt_atTop 0)]
      with n hnS hskip hquot hscale hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [lt_div_iff₀ hn'] at hscale
    have hs : n ≤ 8 * leastPositive (S n) := by
      exact_mod_cast (show (n : ℝ) ≤ 8 * leastPositive (S n) by linarith)
    have hE : 5 * E n ≤ 2 * n := by
      have : (E n : ℝ) ≤ 2 / 5 * n := Nat.floor_le (by positivity)
      exact_mod_cast (show 5 * (E n : ℝ) ≤ 2 * n by linarith)
    have hb : 80 * N n ≤ 7 * n + 220 :=
      fifths_eight_bound hnS.1 hskip hs hE hquot.1 hquot.2.1 hquot.2.2
    rw [mul_div_assoc', div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    exact_mod_cast hb)
  linarith

end Erdos361.Reciprocal
