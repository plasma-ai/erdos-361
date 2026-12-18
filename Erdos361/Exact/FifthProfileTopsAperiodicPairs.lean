module

public import Erdos361.UpperBound.Outer.LowBands.Band5PreliminaryWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Increasing the zero-label mass in the preliminary bounds -/

@[expose] public section

namespace Erdos361.Reciprocal.FifthAperiodic

open Certificates.Band5Onset (Physical Completes u)
open Certificates.Band5Transport (Word label)
open Certificates.LowBandsDense Certificates.LowBandsDense.Kernel
open Certificates.LowBandsDense.Band5ShiftedScan

/-- Retain every nonzero mass and assign the zero label mass w. -/
noncomputable def charge (m : ℕ → ℝ) (w : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then w else m i

variable {d b r : ℕ} [NeZero d] {A : Finset (ZMod d)}
    {a w : ℝ} {m z : ℕ → ℝ}

/-- The individual bound on zero uses only the box and the half-mass test. -/
theorem charge_single (hb : b < d) (hb₀ : b ≠ 0)
    (hw : w ≤ u) (hh : Completes d b (0 :: labelList A) 0 0 → 2 * w ≤ u)
    (hpre : PreliminaryCaps d b r (labelList A) (fun i => (massScale : ℝ) * m i))
    (i : ℕ) (hi : i ∈ 0 :: labelList A) :
    (massScale : ℝ) * charge m w i ≤
      individualUpper d b r (reach d (labelList A) 1) (reach d (labelList A) 3) i := by
  by_cases hi₀ : i = 0
  swap
  · simpa only [charge, ite_eq_right hi₀] using hpre.single i hi
  subst i
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [charge, ite_eq_left rfl]
  refine individualUpper_sound (spanUpper_sound ?_ ?_) ?_ ?_ ?_
  · norm_num [massScale, units, u] at hw ⊢
    linarith
  · intro h _ hn
    have hzero := (band5_hit_one_iff A hd).mpr (by simp)
    simp [hzero] at hn
  · intro _ _ _ h
    exact (h rfl).elim
  · intro _ _ h
    exact (hb₀ (by simpa using h.symm)).elim
  · intro h
    have hc := hh (band5_completes_of_hit A hb hd hd (by simpa [shiftedTarget] using h))
    norm_num [massScale, units, u] at hc ⊢
    linarith

/-- In a word mixing zero with a nonzero label, delete every zero
before applying the closure bound to the other label. -/
private theorem charge_absent (hphys : Physical d b r (0 :: labelList A) a m z)
    (hw : w ≤ u) {i h k : ℕ} (hi : i ∈ 0 :: labelList A) (hi₀ : i ≠ 0)
    (hk : 0 < k) (hmiss : hit (reach d (labelList A) 1) (k * i % d) = false) :
    (h : ℝ) * ((massScale : ℝ) * w) + (k : ℝ) * ((massScale : ℝ) * m i) ≤
      ((h + k - 1) * units : ℕ) := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hW : Word (0 :: labelList A) (List.replicate k i) := by
    refine ⟨by simp [hk.ne'], fun j hj => ?_⟩
    exact (List.eq_of_mem_replicate hj).symm ▸ ⟨hi₀, hi⟩
  have hlabel : label d (List.replicate k i) ∉ 0 :: labelList A := by
    rw [label, List.sum_replicate_nat]
    exact fun hm => Bool.false_ne_true (hmiss.symm.trans
      ((band5_hit_one_iff A (Nat.mod_lt _ hd)).mpr hm))
  have hcl := hphys.closure _ hW
  rw [ite_eq_right hlabel, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hcl
  have h₁ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) h)
  have h₂ := mul_le_mul_of_nonneg_left (hphys.box i hi) (Nat.cast_nonneg (α := ℝ) k)
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ h + k by omega), Nat.cast_add, Nat.cast_one]
  norm_num [massScale, units, u] at hcl h₁ h₂ ⊢
  nlinarith only [hcl, h₁, h₂]

/-- New pair charges need only the completed pairs involving zero. -/
theorem charge_pair (hA : (0 : ZMod d) ∈ A) (hb : b < d)
    (hphys : Physical d b r (0 :: labelList A) a m z)
    (hw₀ : 0 ≤ w) (hw : w ≤ u)
    (hcomp : ∀ j ∈ 0 :: labelList A, j ≠ 0 → Completes d b (0 :: labelList A) 0 j →
      w + m j ≤ u)
    (hpre : PreliminaryCaps d b r (labelList A) (fun i => (massScale : ℝ) * m i))
    (hsingle : ∀ i ∈ 0 :: labelList A, (massScale : ℝ) * charge m w i ≤
      individualUpper d b r (reach d (labelList A) 1) (reach d (labelList A) 3) i)
    (i : ℕ) (hi : i ∈ 0 :: labelList A) (j : ℕ) (hj : j ∈ 0 :: labelList A) (hij : i ≠ j) :
    (massScale : ℝ) * charge m w i + (massScale : ℝ) * charge m w j ≤
      pairUpper d b r (reach d (labelList A) 1) (reach d (labelList A) 3) i j
        (individualUpper d b r (reach d (labelList A) 1) (reach d (labelList A) 3) i)
        (individualUpper d b r (reach d (labelList A) 1) (reach d (labelList A) 3) j) := by
  by_cases hz : i = 0 ∨ j = 0
  swap
  · obtain ⟨hi₀, hj₀⟩ := not_or.mp hz
    simpa only [charge, ite_eq_right hi₀, ite_eq_right hj₀] using hpre.pair i hi j hj hij
  have hm (l : ℕ) (hl : l ∈ 0 :: labelList A) : 0 ≤ (massScale : ℝ) * charge m w l := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    unfold charge
    split
    · exact hw₀
    · exact hphys.mass_nonneg l hl
  refine pairUpper_sound (hsingle i hi) (hsingle j hj) (hm i hi) (hm j hj) ?_ ?_ ?_
  · intro h
    have h' : charge m w i + charge m w j ≤ u := by
      have hi' := (cast_mem hA hi).2
      have hj' := (cast_mem hA hj).2
      rcases h with h | h
      · have hmem : (i + j) % d ∈ 0 :: labelList A := by
          rcases hz with rfl | rfl
          · simpa [Nat.mod_eq_of_lt hj'] using hj
          · simpa [Nat.mod_eq_of_lt hi'] using hi
        exact (Bool.false_ne_true (h.symm.trans
          ((band5_hit_one_iff A (Nat.mod_lt _ (NeZero.pos d))).mpr hmem))).elim
      have hc := band5_completes_of_hit A hb hi' hj' h
      rcases hz with rfl | rfl
      · simpa [charge, hij.symm] using hcomp j hj hij.symm hc
      · have hc' : Completes d b (0 :: labelList A) 0 i := by
          simpa [Completes] using hc
        simpa [charge, hij, add_comm] using hcomp i hi hij hc'
    norm_num [massScale, units, u] at h' ⊢
    linarith
  · intro h k hh hk _ hmiss
    rcases hz with rfl | rfl
    · simp only [mul_zero, zero_add] at hmiss
      simpa [charge, hij.symm] using
        charge_absent (h := h) hphys hw hj hij.symm hk hmiss
    · simp only [mul_zero, add_zero] at hmiss
      simpa [charge, hij, add_comm] using
        charge_absent (h := k) hphys hw hi hij hh hmiss
  · intro _ _ _ _ _ hi₀ hj₀
    exact (hz.elim hi₀ hj₀).elim

end Erdos361.Reciprocal.FifthAperiodic
