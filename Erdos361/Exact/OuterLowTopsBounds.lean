module

public import Erdos361.Exact.OuterLowTopsStrictBounds
import Erdos361.Exact.OuterLowTopsSelection
import Erdos361.Exact.OuterLowTopsPeriodic
import Erdos361.Exact.OuterLowTopsFull
import Mathlib.Tactic.Positivity

/-! # Bounded quotients of competitive low-band prefixes -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ} {k : ℕ}

/-- At the first dense order all proper missing quotients are sparse.
Periodicity and the exceptional orders are handled before using the strict caps. -/
private theorem outer_low_tops_dense (C : OuterLowStrictCaps) (D : OuterLowData U S P a t k)
    (h : ∃ d < (if k ≤ 7 then 32 else 30), OuterLowShift U S t d) :
    OuterProfileTwo U S t k := by
  classical
  let d := Nat.find h
  obtain ⟨hu, hd, r, hfib⟩ : d < (if k ≤ 7 then 32 else 30) ∧ OuterLowShift U S t d :=
    Nat.find_spec h
  have hd0 : 0 < d := by
    obtain ⟨n, hx, hdx, -⟩ := (D.hx.and hd).exists
    exact Nat.pos_of_dvd_of_pos hdx hx
  let : NeZero d := ⟨hd0.ne'⟩
  by_cases he : outerLowExceptional k d
  · exact outer_low_tops_periodic D hd hu hfib (.inr he)
  by_cases hr : ∀ᶠ n in U, Support d (k - 2) (rowResidues (S n) d ⌊t * n⌋₊)
  swap
  · exact outer_low_tops_periodic D hd hu hfib (.inl (Ultrafilter.eventually_not.mpr hr))
  rcases lt_or_ge d 16 with hl | hl
  · exact outer_low_tops_small_shift D hl hd hr he
  have hsparse : OuterLowSparseBelow U S t d := by
    refine outer_low_tops_below (M := d) (fun q hq hshift => ?_) hd (by omega)
    exact Nat.find_min h hq ⟨hq.trans hu, hshift⟩
  have he' : ¬ (k = 9 ∧ d = 17) := fun h =>
    he (.inr (.inr (.inr ⟨h.1, .inr h.2⟩)))
  have ht : 0 ≤ t := le_trans (by unfold bandJoin bandBaseline; positivity) D.hl
  obtain ⟨μ, z, hL⟩ := exists_labelProfile U (S := S) ht d
  have hz := outer_low_tops_deficit D hl (by split at hu <;> omega) he' hd hsparse hL
  exact (outer_low_tops_strict_shifted_of_caps C D hl he' hu hd hfib hr hL hz).elim

/-- A bounded top quotient or a dense shifted label forces a two-class prefix.
Without a dense label, the small top orders use the half-window estimate. -/
theorem outer_low_tops_of_caps (C : OuterLowStrictCaps) (D : OuterLowData U S P a t k)
    {d : ℕ} [NeZero d] (hd : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n)
    (hc : (d < (if k = 9 then 40 else 44) ∧ ∀ᶠ n : ℕ in U,
      Support d k (rowResidues (S n) d ⌊t * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊t * n⌋₊) k (n : ZMod d)) ∨
      (d < (if k ≤ 7 then 32 else 30) ∧ ∃ r : ZMod d, ∀ᶠ n : ℕ in U,
        leastPositive (S n) / d < 2 * (windowFiber (S n) (leastPositive (S n)) d
          ⌊t * n⌋₊ r).card)) : OuterProfileTwo U S t k := by
  by_cases h : ∃ q < (if k ≤ 7 then 32 else 30), OuterLowShift U S t q
  · exact outer_low_tops_dense C D h
  push Not at h
  rcases hc with ⟨hu, hr⟩ | ⟨hu, hfib⟩
  swap
  · exact (h d hu ⟨hd, hfib⟩).elim
  rcases lt_or_ge d (if k ≤ 7 then 32 else 30) with hl | hl
  · exact outer_low_tops_small D (by split at hl <;> omega) hd (hr.mono fun _ hn => hn.1)
      (h d hl)
  have h44 : d < 44 := by split at hu <;> omega
  have h30 : 30 ≤ d := by split at hl <;> omega
  have hsparse := outer_low_tops_below h hd (by split <;> omega)
  have ht : 0 ≤ t := le_trans (by unfold bandJoin bandBaseline; positivity) D.hl
  obtain ⟨μ, z, hL⟩ := exists_labelProfile U (S := S) ht d
  have hz := outer_low_tops_deficit D (by omega) h44 (by omega) hd hsparse hL
  exact (outer_low_tops_strict_of_caps C D hl hu hd hr hL hz).elim

end Erdos361.Reciprocal
