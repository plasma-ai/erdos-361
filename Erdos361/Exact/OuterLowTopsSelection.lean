module

public import Erdos361.Exact.OuterLowTopsLayer
public import Erdos361.Exact.OuterLowTopsPeriodicQuotient
import Erdos361.Exact.OuterLowTwo
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Selecting the first dense quotient in bands six through nine -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ} {k d : ℕ}

/-- A missing order and a label whose last window is more than half full. -/
def OuterLowShift (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (t : ℝ) (d : ℕ) : Prop :=
  (∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n) ∧
    ∃ r : ZMod d, ∀ᶠ n in U, leastPositive (S n) / d <
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card

/-- If the missing quotient has no dense label, all of its labels are sparse
simultaneously. -/
private theorem outer_low_tops_sparse [NeZero d] (h : ¬ OuterLowShift U S t d)
    (hd : ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n) :
    ∀ᶠ n in U, ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
      ⌊t * n⌋₊ r).card ≤ leastPositive (S n) / d := by
  refine eventually_all.mpr fun r => ?_
  by_contra hno
  exact h ⟨hd, r, (Ultrafilter.eventually_not.mpr hno).mono fun _ hn => lt_of_not_ge hn⟩

/-- At a first dense quotient, every proper missing divisor is sparse.
The same holds at a large top quotient if there is no smaller dense order. -/
theorem outer_low_tops_below {M : ℕ} (h : ∀ q < M, ¬ OuterLowShift U S t q)
    (hd : ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n) (hM : d < 2 * M) :
    OuterLowSparseBelow U S t d := by
  intro q hq hqd hlt hmiss c
  have : NeZero q := ⟨hq.ne'⟩
  have hle := Nat.le_of_dvd (show 0 < d - q by omega) (Nat.dvd_sub hqd (dvd_refl q))
  have hh : ∀ᶠ n in U, q ∣ leastPositive (S n) ∧ ¬ q ∣ n :=
    (hd.and hmiss).mono fun _ hn => ⟨hqd.trans hn.1.1, hn.2⟩
  exact (outer_low_tops_sparse (h q (by omega)) hh).mono fun _ hn => hn c

private theorem small_top_orders :
    ∀ k ∈ List.range 10, 6 ≤ k → ∀ d ∈ List.range 32, 0 < d → ¬ d ∣ outerLowMod k →
      (k + 3) * ((d - 2) / k + 1) < 2 * d ∨
        (k + 2 ≤ d ∧ d ≤ outerPrimeLimit k ∧ (d - 2) / k + 1 ≤ 2) := by
  decide +kernel

/-- The Kneser size bound and the half-window bound leave at most two labels
at a competitive small order. -/
theorem outer_low_tops_small (D : OuterLowData U S P a t k) [NeZero d] (hu : d < 32)
    (hd : ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n)
    (hrow : ∀ᶠ n in U, Support d k (rowResidues (S n) d ⌊t * n⌋₊))
    (h : ¬ OuterLowShift U S t d) : OuterProfileTwo U S t k := by
  have hk := D.hk
  have hk' := D.hk'
  have hd0 := NeZero.pos d
  let m := (d - 2) / k + 1
  have hsize : ∀ᶠ n in U, (rowResidues (S n) d ⌊t * n⌋₊).card ≤ m := by
    filter_upwards [hrow] with n hn
    have hj := hn.card
    have hle := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
      (show ((rowResidues (S n) d ⌊t * n⌋₊).card - 1) * k ≤ d - 2 by
        rw [Nat.mul_comm]
        omega)
    unfold m
    omega
  obtain ⟨n, hn, -, hdn⟩ := (D.hdiv.and hd).exists
  rcases small_top_orders k (List.mem_range.mpr (by omega)) hk d (List.mem_range.mpr hu)
      hd0 (fun h => hdn (h.trans hn)) with hsmall | ⟨hl, hp, hm⟩
  · exfalso
    have ht : 0 < t := lt_of_lt_of_le (by unfold bandJoin bandBaseline; positivity) D.hl
    have hb : P t ≤ m * t / (2 * d) := by
      apply profile_le_of_sparse D.hP.toIsProfile ht.le hd0
      filter_upwards [D.hx, hd, hsize, outer_low_tops_sparse h hd] with n hx hn hs hf
      exact ⟨hx, hn.1, hs, hf⟩
    have hsmall' : ((k : ℝ) + 3) * m < 2 * (d : ℝ) := by exact_mod_cast hsmall
    have hle := (div_le_div_iff₀ (by positivity) (by positivity)).mp (D.hm.trans hb)
    linarith only [hle, mul_lt_mul_of_pos_right hsmall' ht]
  · exact outer_low_two D hl hp ((hd.and hsize).mono fun _ hn =>
      ⟨hn.1.1, hn.1.2, hn.2.trans hm⟩)

private theorem small_shift_orders :
    ∀ k ∈ List.range 10, 6 ≤ k → ∀ d ∈ List.range 16, 0 < d → ¬ d ∣ outerLowMod k →
      k = 6 ∧ d = 9 ∨ outerLowExceptional k d := by
  unfold outerLowExceptional
  decide +kernel

/-- The only small shifted order outside the exceptional list is nine,
where fourfold aperiodicity already gives the required size bound. -/
theorem outer_low_tops_small_shift (D : OuterLowData U S P a t k) [NeZero d] (hu : d < 16)
    (hd : ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n)
    (hrow : ∀ᶠ n in U, Support d (k - 2) (rowResidues (S n) d ⌊t * n⌋₊))
    (he : ¬ outerLowExceptional k d) : OuterProfileTwo U S t k := by
  obtain ⟨n, hn, -, hdn⟩ := (D.hdiv.and hd).exists
  have hk := D.hk'
  obtain ⟨rfl, rfl⟩ := (small_shift_orders k (List.mem_range.mpr (by omega)) D.hk d
    (List.mem_range.mpr hu) (NeZero.pos d) (fun h => hdn (h.trans hn))).resolve_right he
  apply outer_low_two D (d := 9) (by decide) (by decide)
  filter_upwards [hd, hrow] with n hn hr
  exact ⟨hn.1, hn.2, by have := hr.card; omega⟩

end Erdos361.Reciprocal
