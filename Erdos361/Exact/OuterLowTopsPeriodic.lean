module

public import Erdos361.Exact.OuterLowTopsPeriodicQuotient
import Erdos361.Exact.OuterLowTopsPeriodicDividing
import Erdos361.Exact.OuterLowTopsPeriodicSix
import Erdos361.Exact.OuterLowTwo
import Erdos361.UpperBound.Outer.LowBands.Band6Exceptional
import Erdos361.UpperBound.Outer.LowBands.Band7Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Two classes from periodic shifted sums and exceptional orders -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
  {a t : ℝ} {k : ℕ}

/-- The exceptional orders allow at most two labels at a competitive
cutoff. At the sixth join this uses strictness of the prime comparison. -/
private theorem periodic_exceptional (D : OuterLowData U S P a t k)
    {d : ℕ} (hd : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n) {r : ZMod d}
    (hfib : ∀ᶠ n in U, leastPositive (S n) / d <
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card)
    (he : outerLowExceptional k d) : OuterProfileTwo U S t k := by
  have ht : 0 ≤ t := (show 0 ≤ bandJoin k by unfold bandJoin bandBaseline; positivity).trans D.hl
  have hk := D.hk'
  unfold outerLowExceptional at he
  refine outer_low_two D (d := d) (by omega) (by rw [outerPrimeLimit, ite_eq_left hk]; omega) ?_
  have hfull := (D.hx.and (hd.and hfib)).mono fun _ h =>
    And.intro h.1 (And.intro h.2.1.1 (And.intro h.2.1.2 h.2.2))
  have hf := (D.hx.and (hd.and hfib)).mono fun _ h =>
    And.intro h.1 (And.intro h.2.1.1 h.2.2)
  suffices h : ∀ᶠ n : ℕ in U, (rowResidues (S n) d ⌊t * n⌋₊).card ≤ 2 from
    (hd.and h).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
  have hm := D.hm'
  have hl := D.hl
  rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rcases h with rfl | h
    · have h4 := D.hdiv.mono fun _ h => (by decide : 4 ∣ outerLowMod 6).trans h
      exact (band6_eight_support D.hP ht (by simpa using D.hu.le) h4 hf).mono fun _ h => by
        have := h.card
        omega
    · exact periodic_six_prime D h hfull
  · rcases h with rfl | h
    · have h3 := D.hdiv.mono fun _ h => (by decide : 3 ∣ outerLowMod 7).trans h
      exact band7_nine_card_le D.hP ht (by simpa using D.hu.le) h3 hf
    · refine (band7_exceptional D.hP D.hs ht (by simpa using D.hu.le) h hfull).resolve_left ?_
      norm_num [bandJoin, bandBaseline] at hm hl
      linarith
  · exact band8_exceptional D.hP ht (by simpa using D.hu.le) h hf
  · refine (band9_exceptional D.hP D.hs ht (by simpa using D.hu.le) h hfull).resolve_left ?_
    norm_num [bandJoin, bandBaseline] at hm hl
    linarith

/-- A proper quotient missing the target has two labels, unless the
three-label strip comparison forces a dense exceptional order. -/
private theorem periodic_missing (D : OuterLowData U S P a t k) {e : ℕ}
    (hl : k + 2 ≤ e) (hu : e ≤ outerPrimeLimit k)
    (he : e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13) (hen : ∀ᶠ n : ℕ in U, ¬ e ∣ n)
    (hrow : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧
      Support e (k - 2) (rowResidues (S n) e ⌊t * n⌋₊)) : OuterProfileTwo U S t k := by
  have hk := D.hk
  have : NeZero e := ⟨by omega⟩
  by_cases h : (k = 6 ∧ (e = 11 ∨ e = 13)) ∨ (k = 7 ∧ e = 13)
  · rcases sparse_or_exists_halfFull U S t e with hs | ⟨r, hf⟩
    · exact (periodic_sparse D (by omega) (by omega) hrow hs).elim
    · exact periodic_exceptional D ((hrow.and hen).mono fun _ h => ⟨h.1.1, h.2⟩)
        hf (by unfold outerLowExceptional; omega)
  refine outer_low_two D hl hu ?_
  filter_upwards [hrow, hen] with n hn hne
  refine ⟨hn.1, hne, ?_⟩
  have hcard := hn.2.card
  by_contra! hlarge
  have hmul := Nat.mul_le_mul_left (k - 2)
    (show 2 ≤ (rowResidues (S n) e ⌊t * n⌋₊).card - 1 by omega)
  omega

/-- At every cutoff from the join up to the next reciprocal, a periodic
shifted sumset or a dense exceptional order gives two primitive classes. -/
theorem outer_low_tops_periodic (D : OuterLowData U S P a t k) {d : ℕ} [NeZero d]
    (hd : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n)
    (hl : d < (if k ≤ 7 then 32 else 30)) {r : ZMod d}
    (hfib : ∀ᶠ n in U, leastPositive (S n) / d <
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card)
    (hc : (∀ᶠ n in U, ¬ Support d (k - 2) (rowResidues (S n) d ⌊t * n⌋₊)) ∨
      outerLowExceptional k d) : OuterProfileTwo U S t k := by
  rcases hc with hc | hc
  swap
  · exact periodic_exceptional D hd hfib hc
  obtain ⟨e, c, hed, he, hke, hrow⟩ := periodic_quotient D hd hfib hc
  have hs := hrow.mono fun _ h => And.intro h.1 h.2.1
  rcases periodic_orders D (hd.mono fun _ h => h.2) hl hed he hke with
    ⟨horder, hen⟩ | ⟨hl', hu', horder, hen⟩
  · exfalso
    rcases or_assoc.mpr horder with h | ⟨rfl, rfl⟩
    · exact periodic_dividing D h hke hen hrow
    · rcases sparse_or_exists_halfFull U S t 12 with h | ⟨r', h⟩
      · exact periodic_sparse D (by omega) (by omega) hs h
      · exact periodic_six_twelve D hen ((D.hx.and (hs.and h)).mono fun _ h =>
          ⟨h.1, h.2.1.1, h.2.2, h.2.1.2⟩)
  · exact periodic_missing D hl' hu' horder hen hs

end Erdos361.Reciprocal
