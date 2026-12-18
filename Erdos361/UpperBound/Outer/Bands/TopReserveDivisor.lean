module

public import Erdos361.UpperBound.Outer.CandidateBounds
import Erdos361.UpperBound.Outer.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! # The unique inaccessible divisor of a small top modulus -/

@[expose] public section

namespace Erdos361

/-- A proper positive divisor has at least a factor of two of room. -/
private theorem twice_le_of_proper_dvd {a b : ℕ} (h : a ∣ b) (hlt : a < b) : 2 * a ≤ b := by
  obtain ⟨c, rfl⟩ := h
  have hc : 2 ≤ c := by
    by_contra! hh
    interval_cases c <;> simp_all
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left a hc

/-- For top modulus below `4(k+2)`, each proper divisor missing the target is already
a prime power. Its cofactor is either two or three. -/
theorem topReserve_missing_divisor {k n d e : ℕ} (hn : 0 < n) (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hd : d < 4 * (k + 2)) (he : 0 < e) (hed : e ∣ d) (helt : e < d) (hen : ¬ e ∣ n) :
    (∃ p v : ℕ, p.Prime ∧ 0 < v ∧ e = p ^ v) ∧ (d = 2 * e ∨ d = 3 * e) := by
  obtain ⟨p, v, hp, hv, hqe, hqn⟩ := exists_prime_pow_dvd_not_dvd he hn hen
  have hq : k + 2 ≤ p ^ v := by
    by_contra! h
    exact hqn (hdiv _ (pow_pos hp.pos _) (by omega))
  have he2 := twice_le_of_proper_dvd hed helt
  have hEq : e = p ^ v := by
    by_contra! hh
    have hlt : p ^ v < e := lt_of_le_of_ne (Nat.le_of_dvd he hqe) (Ne.symm hh)
    have := twice_le_of_proper_dvd hqe hlt
    omega
  refine ⟨⟨p, v, hp, hv, hEq⟩, ?_⟩
  obtain ⟨c, hc⟩ := hed
  have hc4 : c < 4 := by
    by_contra! hh
    have h := Nat.mul_le_mul_left e hh
    omega
  interval_cases c <;> simp_all [Nat.mul_comm]

/-- There is at most one proper missing divisor of a top modulus below `4(k+2)`
if every integer through `k+1` divides the target. -/
theorem topReserve_missing_divisor_unique {k n d e f : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hd : d < 4 * (k + 2))
    (he : 0 < e) (hed : e ∣ d) (helt : e < d) (hen : ¬ e ∣ n)
    (hf : 0 < f) (hfd : f ∣ d) (hflt : f < d) (hfn : ¬ f ∣ n) : e = f := by
  obtain ⟨⟨p, u, hp, _, heu⟩, _⟩ := topReserve_missing_divisor hn hdiv hd he hed helt hen
  obtain ⟨⟨q, v, hq, _, hfv⟩, _⟩ := topReserve_missing_divisor hn hdiv hd hf hfd hflt hfn
  have hke : k + 2 ≤ e := by by_contra! hh; exact hen (hdiv _ he (by omega))
  have hkf : k + 2 ≤ f := by by_contra! hh; exact hfn (hdiv _ hf (by omega))
  by_cases hpq : p = q
  · subst q
    have hscale {a b : ℕ} (hab : a ∣ b) (hka : k + 2 ≤ a) (hb : b ∣ d) (hb' : b < d)
        (ha : 0 < b) : a = b := by
      by_contra! hne
      have h := twice_le_of_proper_dvd hab (lt_of_le_of_ne (Nat.le_of_dvd ha hab) hne)
      have := twice_le_of_proper_dvd hb hb'
      omega
    rcases le_total u v with huv | hvu
    · exact hscale (heu ▸ hfv ▸ pow_dvd_pow p huv) hke hfd hflt hf
    · exact (hscale (hfv ▸ heu ▸ pow_dvd_pow p hvu) hkf hed helt he).symm
  · have hcop : e.Coprime f := by
      rw [heu, hfv]
      exact ((hp.coprime_iff_not_dvd.mpr (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).pow_left _).pow_right _
    have hprod := Nat.le_of_dvd (show 0 < d by omega) (hcop.mul_dvd_of_dvd_of_dvd hed hfd)
    have hlarge := Nat.mul_le_mul hke hkf
    nlinarith

/-- All labels outside the multiples of the proper missing divisor can reach the target.
The test is valid at every top modulus below `4(k+2)`. -/
theorem topReserve_accessible_of_not_dvd {k n d e : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hd : d < 4 * (k + 2))
    (he : 0 < e) (hed : e ∣ d) (helt : e < d) (hen : ¬ e ∣ n)
    (r : ZMod d) (hr : ¬ e ∣ r.val) : ∃ t : ℕ, t • r = (n : ZMod d) := by
  have : NeZero d := ⟨by omega⟩
  have hr0 : 0 < r.val := by by_contra! h; exact hr (Nat.eq_zero_of_le_zero h ▸ dvd_zero _)
  have hg : Nat.gcd r.val d ∣ n := by
    by_contra hgn
    have hf := Nat.gcd_pos_of_pos_left d hr0
    have hfl := (Nat.gcd_le_left d hr0).trans_lt (ZMod.val_lt r)
    have heq := topReserve_missing_divisor_unique hk hn hdiv hd he hed helt hen hf
      (Nat.gcd_dvd_right _ _) hfl hgn
    exact hr (heq ▸ Nat.gcd_dvd_left _ _)
  obtain ⟨t, ht⟩ := exists_mul_modEq_of_gcd_dvd (by omega) hg
  refine ⟨t, ?_⟩
  have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr ht
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using h

end Erdos361
