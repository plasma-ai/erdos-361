module

public import Erdos361.UpperBound.Anchors.A15.HighGrowthGeometry
public import Erdos361.UpperBound.Rows.Row20.Basic

import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A single tail excludes both exceptional rank-two growth quotients -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A15

open Shared Row20 T6

private theorem multiples11 : ∀ b q : ZMod 11, q ≠ 0 →
    ∃ j : Fin 11, (j.val : ZMod 11) * q = b := by decide +kernel

private theorem multiples13 : ∀ b q : ZMod 13, q ≠ 0 →
    ∃ j : Fin 13, (j.val : ZMod 13) * q = b := by decide +kernel

private theorem copies_in_power {e : ℕ} {Q : Finset (ZMod e)} {q : ZMod e}
    (hz : 0 ∈ Q) (hq : q ∈ Q) (h j : ℕ) (hle : j ≤ h) :
    (j : ZMod e) * q ∈ sumFinset (fun _ : Fin h => Q) := by
  induction h generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [sumFinset]
  | succ h ih =>
    change (j : ZMod e) * q ∈ sumFinset (fun _ : Fin h => Q) + Q
    cases j with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact Finset.mem_add.mpr ⟨0, by simpa using ih 0 (Nat.zero_le h), 0, hz, by simp⟩
    | succ j =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact Finset.mem_add.mpr ⟨_, ih j (by omega), q, hq, rfl⟩

/-- In rank two the only nonzero input label has a stronger first-height floor
from the doubled periodic tail. The resulting physical bound excludes both
orders eleven and thirteen on the entire third high strip. -/
theorem highThird_rank_two_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x : ℕ → ℕ} {a : ℝ} {e : ℕ} {Q : Finset (ZMod e)} {b : ZMod e}
    (hP : StandingProfile U S P a) (hx : IsActualPeriod U S x a)
    (har : a ≤ anchor / 5)
    (he : e = 11 ∨ e = 13) (hQ : Q.card = 2) (hzero : 0 ∈ Q)
    (hf : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧
      GrowthQuotient (S n) n (x n) e ⌊(anchor - 3 * a) * n⌋₊ ∧
      (rowResidues (S n) (x n) ⌊(anchor - 3 * a) * n⌋₊).image
        (ZMod.cast : ZMod (x n) → ZMod e) = Q)
    (hscore : P anchor ≤ (3 / 4) * a + P (anchor - 3 * a)) : P anchor ≤ benchmark := by
  classical
  let t := anchor - 3 * a
  have ht : a ≤ t := by dsimp [t]; linarith only [har, hx.pos]
  have ht₀ : 0 ≤ t := hx.pos.le.trans ht
  have he₀ : 0 < e := by rcases he with h | h <;> omega
  have he₃ : (3 : ℝ) < e := by rcases he with rfl | rfl <;> norm_num
  have : NeZero e := ⟨he₀.ne'⟩
  have hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q) := by
    obtain ⟨n, hn, hqn, hQn⟩ := hf.exists
    have h := hqn.2.2.2.2.1
    rwa [hn, hQn] at h
  obtain ⟨q, hq₀, hset⟩ : ∃ q : ZMod e, q ≠ 0 ∧ Q = {0, q} := by
    obtain ⟨r, q, hrq, hQeq⟩ := Finset.card_eq_two.mp hQ
    rw [hQeq] at hzero
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzero
    rcases hzero with h | h
    · subst r
      exact ⟨q, hrq.symm, hQeq⟩
    · subst q
      exact ⟨r, hrq, hQeq.trans (Finset.pair_comm _ _)⟩
  have hq : q ∈ Q := by simp [hset]
  obtain ⟨j, hj⟩ : ∃ j : Fin e, (j.val : ZMod e) * q = b := by
    rcases he with rfl | rfl
    · exact multiples11 b q hq₀
    · exact multiples13 b q hq₀
  have hj₇ : 7 < j.val := by
    by_contra! h
    exact hmiss (hj ▸ copies_in_power hzero hq 7 j.val h)
  let k := j.val - 2
  have hk : k ≤ e - 3 := by have := j.isLt; omega
  have hk' : (k : ℝ) ≤ (e : ℝ) - 3 := by
    have hd : 3 ≤ e := Nat.cast_le.mp he₃.le
    exact_mod_cast hk
  have hTail : ProfileTail U S (1 : ZMod e) (q + q) (2 * t) := by
    intro ε hε
    filter_upwards [hf, hx.mem] with n hn hxS z hz hzn
    have hres : (z : ZMod e) ∈ sumFinset (fun _ : Fin 2 =>
        (rowResidues (S n) (x n) ⌊t * n⌋₊).image (ZMod.cast : ZMod (x n) → ZMod e)) := by
      change (z : ZMod e) ∈ (0 : Finset (ZMod e)) + _ + _
      rw [zero_add, hn.2.2]
      rw [one_mul] at hz
      rw [hz]
      exact Finset.mem_add.mpr ⟨q, hq, q, hq, rfl⟩
    have hc : 2 * ⌊t * n⌋₊ ≤ z := by
      have hfl : (⌊t * n⌋₊ : ℝ) ≤ t * n := Nat.floor_le (mul_nonneg ht₀ (Nat.cast_nonneg n))
      have hn' := mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)
      exact_mod_cast (show (2 : ℝ) * ⌊t * n⌋₊ ≤ z by linarith only [hfl, hn', hzn])
    exact growth_tail hxS hn.2.1.2.1 hn.2.1.2.2.2.1 le_rfl hc hres
  have hu : IsUnit ((1 : ℕ) : ZMod e) := by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod e))
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP ht₀ he₀ hu
  have hEsub : E ⊆ {q.val} := by
    intro i hi
    obtain ⟨n, hi', hn, hG, hQn⟩ := ((D.first_mem_min i hi).and hf).exists
    obtain ⟨hT, hS, hs⟩ := mem_labelMembers.mp hi'.1
    have hmod : (D.first i n : ZMod e) = (i : ZMod e) := by simpa using hs
    have hQ' : (i : ZMod e) ∈ Q := by
      rw [← hQn, ← hmod]
      exact Finset.mem_image.mpr ⟨(D.first i n : ZMod (x n)), natCast_mem_rowResidues hS hT.2,
        ZMod.cast_natCast hG.2.1 _⟩
    have hir := Finset.mem_Ioo.mp (hE hi)
    have hi₀ : (i : ZMod e) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hir.2, ZMod.val_zero] at hv
      omega
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hQ'
    exact Finset.mem_singleton.mpr (by
      have hv := congrArg ZMod.val (hQ'.resolve_left hi₀)
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hir.2] at hv)
  let floor : ℝ := (1 - 2 * t) / ((e : ℝ) - 3)
  have hflo : floor ≤ t := by
    apply (div_le_iff₀ (sub_pos.mpr he₃)).mpr
    rcases he with rfl | rfl <;> norm_num [t, anchor] at har ⊢ <;> linarith only [har]
  have hp : (e : ℝ) * P t ≤ (t - a) + (t - floor) := by
    rw [D.total]
    have hz := D.zero_mass
    rw [min_eq_left ht] at hz
    by_cases hqr : q.val ∈ E
    · have hEq : E = {q.val} := Finset.Subset.antisymm hEsub (Finset.singleton_subset_iff.mpr hqr)
      have hqv : q.val ≠ 0 := by
        intro h
        apply hq₀
        rw [← ZMod.natCast_zmod_val q, h, Nat.cast_zero]
      have hb : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = b :=
        hf.mono fun _ hn => by simpa using hn.1
      have hcong : (∑ _ : Fin k, (q.val : ZMod e)) + (q + q) = b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ZMod.natCast_zmod_val, ← hj]
        have hjk : j.val = k + 2 := by dsimp [k]; omega
        rw [hjk, Nat.cast_add]
        ring
      have hh := first_word_ge_of_tail D hP hu (by positivity : 0 ≤ 2 * t)
        (by simpa only [Nat.cast_one] using hTail) hb
          (fun _ : Fin k => q.val) (fun _ => hqr) hcong
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      have hh₀ := (D.height_mem _ hqr).1
      have hcost := hh.trans (mul_le_mul_of_nonneg_right hk' hh₀)
      have hfloor : floor ≤ D.height q.val := by
        apply (div_le_iff₀ (sub_pos.mpr he₃)).mpr
        simpa only [mul_comm] using hcost
      have hpack := (D.packing _ hqr).trans (sub_le_sub_left hfloor t)
      have hEq' : insert 0 E = insert 0 {q.val} := congrArg (insert 0) hEq
      rw [hEq', Finset.sum_insert (by simpa only [Finset.mem_singleton] using hqv.symm),
        Finset.sum_singleton]
      exact add_le_add hz hpack
    · have hEq : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
        have hi' := Finset.mem_singleton.mp (hEsub hi)
        exact hqr (hi' ▸ hi)
      simp [hEq]
      linarith only [hz, hflo]
  change P anchor ≤ (3 / 4) * a + P t at hscore
  rcases he with rfl | rfl
  · norm_num [floor, t, benchmark, anchor] at hp hscore har ⊢
    linarith only [hp, hscore, har]
  · norm_num [floor, t, benchmark, anchor] at hp hscore har ⊢
    linarith only [hp, hscore, har]

end Erdos361.A15
