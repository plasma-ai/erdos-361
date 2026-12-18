module

public import Erdos361.UpperBound.Rows.Row0.Window.WindowScan
import Erdos361.UpperBound.Rows.Row0.GapWord
import Mathlib.RingTheory.ZMod.LocalRing

/-! # Passing from normalized searches to arbitrary projected windows -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

variable {e : ℕ} [NeZero e] {B : Finset (ZMod e)} {b u : ZMod e} {q : ℕ}

omit [NeZero e] in
private theorem image_power (u : ZMod e) (B : Finset (ZMod e)) (q : ℕ) :
    (q • B).image (u * ·) = q • B.image (u * ·) :=
  Finset.image_nsmul (AddMonoidHom.mulLeft u) B q

omit [NeZero e] in
/-- Scale both the target and the support, absorbing the multiplier into the affine slope. -/
theorem covered_of_unit (hu : IsUnit u)
    (hc : CoveredFrom (B.image (u * ·)) (u * b) q) : CoveredFrom B b q := by
  have hinj : Function.Injective (u * ·) := fun _ _ h => hu.mul_right_inj.mp h
  have hcard := Finset.card_image_of_injective B hinj
  intro h hq hr
  obtain ⟨K, hfit, w, v, hw, hcov⟩ := hc h hq (by rwa [hcard])
  refine ⟨K, hfit, u * w, v, fun h => hw (hinj (h.trans (mul_zero u).symm)), ?_⟩
  intro x hx
  obtain ⟨α, hα, β, hβ, hgood, hrest⟩ := hcov (u * x) (by
    rwa [mul_comm u x, mul_assoc])
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hα
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hβ
  refine ⟨i, hi, j, hj, ?_, ?_⟩
  · rw [hcard] at hgood
    exact hgood.imp (fun h hij => h (congrArg (u * ·) hij))
      (fun ha => ha.imp_left fun h => hinj (h.trans (mul_zero u).symm))
  · rw [← image_power, ← mul_add, ← mul_sub, ← mul_sub] at hrest
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hrest
    exact hinj heq ▸ hy

omit [NeZero e] in
/-- A unit in a sumset over a local ring requires a unit among its summands. -/
private theorem unit_letter [IsLocalRing (ZMod e)] {a : ZMod e} (ha : a ∈ q • B)
    (hu : IsUnit a) : ∃ x ∈ B, IsUnit x := by
  induction q generalizing a with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at ha
    exact (not_isUnit_zero (ha ▸ hu)).elim
  | succ q ih =>
    rw [succ_nsmul] at ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp ha
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h | h
    · exact ih hx h
    exact ⟨y, hy, h⟩

private theorem local_of_order (he : e = 16 ∨ e = 27 ∨ e = 32) : IsLocalRing (ZMod e) := by
  rcases he with rfl | rfl | rfl
  · exact inferInstanceAs (IsLocalRing (ZMod (2 ^ 4)))
  · exact inferInstanceAs (IsLocalRing (ZMod (3 ^ 3)))
  · exact inferInstanceAs (IsLocalRing (ZMod (2 ^ 5)))

/-- Every admissible input at the five composite orders has a cover if its search passes. -/
theorem covered_of_scan {r n : ℕ} (he : e = 18 ∨ e = 24 ∨ e = 16 ∨ e = 27 ∨ e = 32)
    (hr : 2 ≤ r) (hsize : e < q * r) (hcard : B.card = r) (hzero : 0 ∈ B)
    (hn : 60060 ∣ n) (hb : (n : ZMod e) = b) (hmiss : b ∉ q • B)
    (hgrow : q * r ≤ (q • B).card + (q - 1)) (hscan : CoversScan e r q) :
    CoveredFrom B b q := by
  obtain ⟨u, hu, hnorm⟩ : ∃ u : ZMod e, IsUnit u ∧
      (e ≠ 18 → e ≠ 24 → (1 : ZMod e) ∈ B.image (u * ·)) := by
    by_cases h : e = 18 ∨ e = 24
    · exact ⟨1, isUnit_one, fun h₁ h₂ => (h.elim h₁ h₂).elim⟩
    let _ : IsLocalRing (ZMod e) := local_of_order (by tauto)
    have hgr : q * B.card ≤ (q • B).card + (q - 1) := by rwa [hcard]
    have htop : 1 ∈ (q + q) • B := mem_add_power_of_growth hgr hgr (by
      rw [hcard]
      have := Nat.mul_le_mul_left q hr
      omega) 1
    obtain ⟨x, hx, hunit⟩ := unit_letter htop isUnit_one
    exact ⟨↑hunit.unit⁻¹, (hunit.unit⁻¹).isUnit, fun _ _ =>
      Finset.mem_image.mpr ⟨x, hx, hunit.val_inv_mul⟩⟩
  have hinj : Function.Injective (u * ·) := fun _ _ h => hu.mul_right_inj.mp h
  have hd : Nat.gcd 60060 e ∣ (u * b).val := by
    rw [← hb, ← ZMod.natCast_zmod_val u, ← Nat.cast_mul, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right 60060 e)).mpr
      (Dvd.dvd.mul_left ((Nat.gcd_dvd_left 60060 e).trans hn) _)
  obtain ⟨m, hm, hmB⟩ := scanWindow_complete (B := B.image (u * ·)) (q := q) (by omega) hr
    ((Finset.card_image_of_injective _ hinj).trans hcard)
    (Finset.mem_image.mpr ⟨0, hzero, mul_zero _⟩) hnorm hd
    (by
      rw [← image_power]
      intro h
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
      exact hmiss (hinj heq ▸ hy))
    (by rwa [← image_power, Finset.card_image_of_injective _ hinj])
  apply covered_of_unit hu
  simpa only [hmB, ZMod.natCast_zmod_val] using hscan _ _ hm

end Erdos361.Row0
