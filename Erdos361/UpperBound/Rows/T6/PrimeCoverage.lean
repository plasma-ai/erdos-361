module

public import Erdos361.UpperBound.Rows.T6.PrimeCore
public import Erdos361.Certificates.T6TripledWidths.CoreCoverage

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! # Coverage of the  prime progressions by the existing finite tables -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.T6

open Vosper Erdos361.Certificates.T6TripledWidths

/-- The normalized progression and its omitted target, indexed by the
position of zero within the progression. -/
def primeProgressionKey (p k i : ℕ) : CoreKey :=
  ⟨p, ((-(i : ZMod p) - i - i) + ((p - 1 : ℕ) : ZMod p)).val,
    (List.range p).filter (fun r => decide ((r + i) % p < k))⟩

/-- The finite arithmetic list for the extremal prime orders. -/
def primeProgressionOrders : List ℕ := [17, 23, 29, 41, 47, 53]

private theorem primeProgressions_covered : primeProgressionOrders.all (fun p =>
    (List.range ((p + 1) / 3)).all fun i =>
      knownKeys.contains (primeProgressionKey p ((p + 1) / 3) i)) = true := by
  decide +kernel

/-- Cauchy–Davenport and Vosper reduce the six prime-order families to the
seventy-two normalized starts already in the width tables. -/
theorem prime_progression_mem_knownKeys {p : ℕ} (hp : p.Prime) (hp' : p ∈ primeProgressionOrders)
    {Q : Finset (ZMod p)} (hQ₀ : 0 ∈ Q) (hc : 2 ≤ Q.card) (hsize : p + 1 = 3 * Q.card)
    {b : ZMod p} (hb : b ∉ Q + Q + Q) :
    ∃ (u : ZMod p) (c : CoreKey), IsUnit u ∧ c ∈ knownKeys ∧ c.order = p ∧
      (c.target : ZMod p) = u * b ∧ c.support.toFinset = Q.image (fun x => (u * x).val) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, d, hd, hQ, htarget⟩ := g29_primeCore hp hc hsize hb
  have hz : (0 : ZMod p) ∈ apSegment a d Q.card := hQ ▸ hQ₀
  obtain ⟨i, hi, hzero⟩ := mem_apSegment.mp hz
  let u := d⁻¹
  have hu : IsUnit u := isUnit_iff_ne_zero.mpr (inv_ne_zero hd)
  have hdu : u * d = 1 := inv_mul_cancel₀ hd
  have hstart : u * a = -(i : ZMod p) := by
    have h := congrArg (u * ·) hzero.symm
    simp only [mul_zero, mul_add, nsmul_eq_mul, mul_left_comm u (i : ZMod p), hdu, mul_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have himage : Q.image (u * ·) = apSegment (-(i : ZMod p)) 1 Q.card := by
    conv_lhs => rw [hQ]
    rw [image_mul_apSegment, hdu, hstart]
  have hk : (p + 1) / 3 = Q.card := by omega
  have hkey := List.all_eq_true.mp (List.all_eq_true.mp primeProgressions_covered p hp') i
    (List.mem_range.mpr (by rwa [hk]))
  rw [hk] at hkey
  refine ⟨u, primeProgressionKey p Q.card i, hu, List.contains_iff_mem.mp hkey, rfl, ?_, ?_⟩
  · simp only [primeProgressionKey, ZMod.natCast_zmod_val]
    rw [htarget, mul_add, mul_add, mul_add, hstart, nsmul_eq_mul, mul_left_comm u, hdu, mul_one]
    ring
  · have hnormalized : Q.image (fun x => (u * x).val) = (apSegment (-(i : ZMod p)) 1 Q.card).image ZMod.val := by
      simpa only [Finset.image_image, Function.comp_def] using
        congrArg (fun C : Finset (ZMod p) => C.image ZMod.val) himage
    rw [hnormalized]
    ext r
    simp only [primeProgressionKey, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hr, hi⟩
      have hcast : (r : ZMod p) = -(i : ZMod p) + ((r + i) % p : ℕ) • (1 : ZMod p) := by
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_mod, Nat.cast_add]
        ring
      exact Finset.mem_image.mpr ⟨(r : ZMod p), mem_apSegment.mpr ⟨(r + i) % p, hi, hcast⟩,
        ZMod.val_natCast_of_lt hr⟩
    · intro hr
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨j, hj, hjv⟩ := mem_apSegment.mp hv
      have hcast : ((v.val + i : ℕ) : ZMod p) = j := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, hjv, nsmul_eq_mul, mul_one]
        ring
      have heq := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : j < p)] at heq
      exact ⟨v.val_lt, heq ▸ hj⟩

end Erdos361.T6
