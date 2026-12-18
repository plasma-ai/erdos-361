module

public import Erdos361.Certificates.Row16UpperCover.Data
public import Erdos361.UpperBound.Rows.Row16.LateInterleavedWitness
import Erdos361.Certificates.Row16UpperCover.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sound extraction of a physical upper interleaved witness -/

@[expose] public section

namespace Erdos361.Certificates.Row16UpperCover

open Row17MediumUpper (Plane Holds)
open Erdos361.Row16

@[simp] private theorem frac_two (n : ℕ) : ((NQ.ofFrac n 2).val : ℝ) = (n : ℝ) / 2 := by
  norm_num [NQ.val, NQ.den, NQ.ofFrac]

@[simp] private theorem frac_hundred (n : ℕ) : ((NQ.ofFrac n 100).val : ℝ) = (n : ℝ) / 100 := by
  norm_num [NQ.val, NQ.den, NQ.ofFrac]

@[simp] private theorem rampForm_val (s a : ℝ) : rampForm.val s a = lateRamp s := by
  norm_num [rampForm, lateRamp, NQ.val, NQ.den, NQ.ofFrac]
  ring

@[simp] private theorem retained_val (r : Route) (s a : ℝ) :
    r.retained.val s a = s - r.windows * a := by
  simp [Route.retained, NQ.val_ofNat, mul_comm]

@[simp] private theorem allowance_val (r : Route) (s a : ℝ) :
    r.allowance.val s a = lateRamp s - (r.windows : ℝ) * a / 4 := by
  norm_num [Route.allowance, NQ.val, NQ.den, NQ.ofFrac]
  ring

@[simp] private theorem residue_val (r : Route) (s a : ℝ) :
    r.residue.val s a = 4 * s - 1 - r.windows * a := by
  norm_num [Route.residue, NQ.val, NQ.den, NQ.ofNat]
  ring

/-- The exact affine inequalities of a checked route give the physical witness. -/
theorem route_sound {r : Route} {s a : ℝ} (hvalid : r.valid = true)
    (hrows : Holds r.conditions s a) : Nonempty (UpperInterleavedWitness s a) := by
  have hvalid' := Bool.and_eq_true_iff.mp hvalid
  have hk : 2 ≤ r.windows := Nat.ble_eq.mp hvalid'.1
  let p := r.windows / 2
  let q := r.windows - p
  have hsum : p + q = r.windows := by dsimp [p, q]; omega
  have hp : 0 < p := by dsimp [p]; omega
  have hpq : p ≤ q := by dsimp [p, q]; omega
  have hA : r.retained.val s a = lateRetained s a p q := by simp [lateRetained, hsum]
  have hT : r.allowance.val s a = lateAllowance s a p q := by simp [lateAllowance, hsum]
  have hR : r.residue.val s a = lateResidue s a p q := by simp [lateResidue, hsum]
  have hmode : (r.extra.val : ℝ) = 0 ∨ (r.extra.val : ℝ) = 4 / 5 ∧ 3 / 100 ≤ a := by
    by_cases hs : r.shifted
    · have h := hrows (Plane.minimum.sub (Plane.constant (NQ.ofFrac 3 100)))
        (by simp [Route.conditions, hs])
      right
      constructor
      · norm_num [Route.extra, hs, NQ.val, NQ.den, NQ.ofFrac]
      · norm_num [NQ.val, NQ.den, NQ.ofFrac] at h
        linarith only [h]
    · left
      simp [Route.extra, hs, NQ.val_ofNat]
  have hnonneg : 0 ≤ lateRetained s a p q := by
    rw [← hA]
    exact hrows _ (by simp [Route.conditions])
  have hdoubled : lateResidue s a p q ≤ (p : ℝ) * a := by
    have h := hrows ((Plane.minimum.mul (NQ.ofNat p)).sub r.residue)
      (by simp [Route.conditions, p])
    simpa only [Plane.val_sub, Plane.val_mul, Plane.val_minimum, NQ.val_ofNat, Rat.cast_natCast,
      hR, sub_nonneg, mul_comm a (p : ℝ)] using h
  have htail : lateResidue s a p q ≤ (p : ℝ) * a / 2 + (r.extra.val : ℝ) * a := by
    have h := hrows ((Plane.minimum.mul ((NQ.ofFrac p 2).add r.extra)).sub r.residue)
      (by simp [Route.conditions, p])
    simp only [Plane.val_sub, Plane.val_mul, Plane.val_minimum, NQ.val_add, Rat.cast_add,
      frac_two, hR] at h
    nlinarith only [h]
  refine ⟨⟨p, q, r.extra.val, hp, hpq, hmode, hnonneg, hdoubled, htail, ?_⟩⟩
  dsimp only
  rcases hfinish : r.finish with _ | _ | j
  · left
    have h0 := hrows r.allowance (by simp [Route.conditions, hfinish])
    have h1 := hrows ((r.allowance.sub r.retained).add Plane.minimum)
      (by simp [Route.conditions, hfinish])
    rw [hT] at h0
    simp only [Plane.val_add, Plane.val_sub, Plane.val_minimum, hA, hT] at h1
    exact ⟨h0, by linarith only [h1]⟩
  · right
    right
    have hw : r.windows = 4 := by simpa [Route.valid, hfinish] using hvalid'.2
    have h0 := hrows r.allowance (by simp [Route.conditions, hfinish])
    have h1 := hrows (((Plane.minimum.mul (NQ.ofNat 3)).sub Plane.cutoff).add
        (rampForm.mul (NQ.ofNat 2))) (by simp [Route.conditions, hfinish])
    have h2 := hrows ((((Plane.constant (NQ.ofNat 1)).sub (Plane.cutoff.mul (NQ.ofNat 2))).add
        (rampForm.mul (NQ.ofNat 2))).sub (Plane.minimum.mul (NQ.ofNat 8)))
      (by simp [Route.conditions, hfinish])
    have h3 := hrows ((rampForm.mul (NQ.ofNat 16)).sub (Plane.constant (NQ.ofNat 1)))
      (by simp [Route.conditions, hfinish])
    norm_num [NQ.val_ofNat] at h1 h2 h3
    exact ⟨hsum.trans hw, hT ▸ h0, by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩
  · right
    left
    have hj : j < 20 := by simpa [Route.valid, hfinish] using hvalid'.2
    have hL := hrows (r.retained.sub (Plane.constant (NQ.ofFrac j 100)))
      (by simp [Route.conditions, hfinish])
    have hU := hrows ((Plane.constant (NQ.ofFrac (j + 1) 100)).sub r.retained)
      (by simp [Route.conditions, hfinish])
    have h16 := hrows ((r.allowance.mul (NQ.ofNat 16)).sub r.retained)
      (by simp [Route.conditions, hfinish])
    have hc := hrows (r.allowance.sub (chordForm j r.retained))
      (by simp [Route.conditions, hfinish])
    simp only [Plane.val_sub, Plane.val_constant, frac_hundred, sub_nonneg] at hL hU
    simp only [Plane.val_sub, Plane.val_mul, NQ.val_ofNat, Nat.cast_ofNat,
      hA, hT, sub_nonneg] at h16
    norm_num at h16
    have hbound : ((j + 1 : ℕ) : ℝ) / 100 ≤ 1 / 5 := by
      have hk' : ((j + 1 : ℕ) : ℝ) ≤ 20 := by exact_mod_cast (show j + 1 ≤ 20 by omega)
      linarith only [hk']
    have hcap := chordForm_sound j hj r.retained s a hL hU
    simp only [Plane.val_sub, sub_nonneg, hT] at hc
    exact ⟨hA ▸ (hU.trans hbound), by linarith only [h16], hA ▸ hcap.trans hc⟩

end Erdos361.Certificates.Row16UpperCover

namespace Erdos361.Row16

open Erdos361.Certificates
open Erdos361.Certificates.Row16UpperCover

/-- Every minimum and cutoff in the late residual region has an exact interleaved witness. -/
theorem upper_interleaved_cover {s a : ℝ} (hs₀ : 256 / 825 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : 2 / 3 * (1 / 3 - s) ≤ a) (ha₁ : a ≤ 17 / 200) : Nonempty (UpperInterleavedWitness s a) := by
  have hl : (startQ.val : ℝ) ≤ s := by simpa [startQ, NQ.val, NQ.den, NQ.ofFrac] using hs₀
  have hu : s ≤ (stopQ.val : ℝ) := by simpa [stopQ, NQ.val, NQ.den, NQ.ofFrac] using hs₁
  have ha : bottom.val s ≤ a := by
    norm_num [bottom, Row15Cells.Affine.val, NQ.val, NQ.den, NQ.ofFrac, NQ.ofNat]
    linarith only [ha₀]
  have htop : a ≤ top.val s := by
    simpa [top, NQ.val, NQ.den, NQ.ofFrac] using ha₁
  obtain ⟨r, hv, he⟩ := coverCheck_sound coverData_ok hl hu ha htop
  exact route_sound hv he

end Erdos361.Row16
