module

public import Erdos361.Exact.OuterProfileData
public import Erdos361.Certificates.BandsScalar.RankMain
import Mathlib.Data.Rat.Cast.Order

/-! # Strict scalar trims for the outer bands -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.BandsScalar

/-- Test the normalized trim against the quadratic at the join. -/
private def strictTrimOK (k : ℕ) (b : Branch) : Bool :=
  let x := NQ.nsmul ((k + 1) * (k + 2)) b.trim
  ((NQ.ofNat (2 * k + 4)).add ((trimTheta k).mul x)).lt (x.mul x)

private theorem strict_trims :
    data.all (fun p => p.2.all (strictTrimOK p.1)) = true := by
  decide +kernel

/-- A branch threshold is strictly above the large-scale cutoff. -/
private theorem strict_trim_sound {k : ℕ} {b : Branch} (hb : strictTrimOK k b = true) :
    2 * (k : ℝ) + 4 < (real b.trim / bandBaseline k) ^ 2 -
      (if k < 28 then 3 / 2 else 1) * (real b.trim / bandBaseline k) := by
  let x := NQ.nsmul ((k + 1) * (k + 2)) b.trim
  have hx : real x = real b.trim / bandBaseline k := by
    simp only [x, real, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, bandBaseline]
    push_cast
    rw [div_div_eq_mul_div, div_one, mul_comm]
  rw [← hx, ← real_trimTheta, lt_sub_iff_add_lt, pow_two]
  change ((NQ.ofNat (2 * k + 4)).add ((trimTheta k).mul x)).lt (x.mul x) = true at hb
  have h := (NQ.lt_iff _ _).mp hb
  rw [NQ.val_add, NQ.val_ofNat, NQ.val_mul, NQ.val_mul] at h
  unfold real
  exact_mod_cast h

/-- Outside the large-scale case the minimum is strictly below
each stored trim, including when the limiting mass equals the baseline. -/
theorem outer_scalar_trim {k : ℕ} (hk : 18 ≤ k) {a s : ℝ}
    (ha : ¬ OuterLargeScale k a s) (W : ScalarBandWitness k) (b : Branch)
    (hb : b ∈ W.branches) : a < real b.trim := by
  have hall := List.all_eq_true.mp strict_trims _ W.dataMem
  have hcheck := List.all_eq_true.mp hall b hb
  exact lt_of_not_ge fun hle => ha (Or.inr (Or.inr
    ⟨hk, real b.trim, (W.trimRange b hb).1, hle, strict_trim_sound hcheck⟩))

end Erdos361.Reciprocal
