module

public import Erdos361.UpperBound.Outer.LowBands.Band5Join
public import Erdos361.UpperBound.Outer.LowBands.Band5Upper
public import Erdos361.Certificates.LowBandsDense.Band5ScanTargets
public import Erdos361.Certificates.LowBandsDense.Band5Aperiodic
import Erdos361.UpperBound.Outer.LowBands.Band5Aperiodic
import Erdos361.UpperBound.Outer.LowBands.Band5JoinResidual
import Erdos361.UpperBound.Outer.LowBands.Band5Periodic
import Erdos361.UpperBound.Outer.LowBands.Band5PrimeUpper
import Erdos361.UpperBound.Outer.LowBands.Band5Trim

/-! # Band 5 from the remaining shifted quotients -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates.LowBandsDense.Band5ShiftedScan

/-- The shifted quotient comparisons below the high trim suffice for the upper bound. -/
theorem semigroupUpperOnBand_five_of_shifted
    (hshifted : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
      {a : ℝ} {d e : ℕ} {r : ZMod d}, StandingProfile U S P a →
      (∀ᶠ n : ℕ in U, 420 ∣ n) → a ≤ 5 / 42 → Band5ShiftedCase U S d e r →
      P (4 / 21) ≤ 1 / 42) : SemigroupUpperOnBand 5 := by
  refine semigroupUpperOnBand_five_of_join_and_prime ?_ bandFivePrimeBound
  intro U S P a hP ha hn hx
  rcases le_or_gt a (5 / 42) with hlow | hhigh
  · exact band5_join_of_branches hP ha hn hx (fun _ _ _ hc => hshifted hP hn hlow hc)
      fun hlarge => band5_residual_le hP hn hx
        (hlarge.1.mono fun _ ⟨d, hd, hdx, hdn, hA, _⟩ => ⟨d, hd, hdx, hdn, hA⟩) hlarge.2
  · exact Or.inl (band5_trim_le hP (hn.mono fun _ h => (by decide : 2 ∣ 420).trans h) hhigh)

/-- A covered mark in every orbit of the target-fixing automorphisms supplies the remaining
comparison for the Band 5 upper bound. -/
theorem semigroupUpperOnBand_five_of_coverage
    (hcover : ∀ (d b : ℕ) [NeZero d], (d, b) ∈ Certificates.LowBandsDense.Band5FastEnumeration.targets →
      ∀ j : ZMod d, ∃ τ : ZMod d ≃+ ZMod d, τ (b : ZMod d) = b ∧
        CoversMark d b (τ j)) :
    SemigroupUpperOnBand 5 := by
  apply semigroupUpperOnBand_five_of_shifted
  intro U S P a d e r hP hn ha hc
  have he := hc.quotient_ge
  obtain ⟨n, hfib⟩ := hc.fiber.exists
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hfib.2.1 hfib.1
  rcases lt_or_eq_of_le (Nat.le_of_dvd hd hc.quotient_dvd) with hlt | heq
  · exact band5_periodic_shiftedCase_le hP ha hn hc hlt
  subst e
  let : NeZero d := ⟨hd.ne'⟩
  apply band5_aperiodic_shiftedCase_le_of_coverage hP ha hn hc
  intro b hbd hdiv hg
  have hd6 : d ≠ 6 := fun h => hc.order_missing (h.symm ▸ (by decide : 6 ∣ 420))
  have hd7 : d ≠ 7 := fun h => hc.order_missing (h.symm ▸ (by decide : 7 ∣ 420))
  have ht := Certificates.LowBandsDense.Band5FastEnumeration.targets_iff d
    (List.mem_range.mpr hc.order_lt) b (List.mem_range.mpr (hbd.trans hc.order_lt))
  exact hcover d b (ht.mpr ⟨by omega, hc.order_missing, hc.order_ne_eleven,
    hc.order_ne_thirteen, hdiv, hbd, hg⟩)

/-- A checked mark in every orbit of the target-fixing automorphisms supplies the remaining
comparison for the Band 5 upper bound. -/
theorem semigroupUpperOnBand_five_of_scan_representatives
    (hscan : ∀ (d b : ℕ) [NeZero d], (d, b) ∈ Certificates.LowBandsDense.Band5FastEnumeration.targets →
      ∀ j : ZMod d, ∃ τ : ZMod d ≃+ ZMod d, τ (b : ZMod d) = b ∧
        Certificates.LowBandsDense.Band5FastEnumeration.checkPrefix d b (τ j).val [] = true) :
    SemigroupUpperOnBand 5 := by
  apply semigroupUpperOnBand_five_of_coverage
  intro d b _ ht j
  obtain ⟨τ, hτ, hcheck⟩ := hscan d b ht j
  exact ⟨τ, hτ, fun _ hAs hr hmiss =>
    Certificates.LowBandsDense.Band5FastEnumeration.passes_or_has_certificate_fast hAs hr hmiss hcheck⟩

/-- The full finite scan gives a checked mark in every orbit by using the identity. -/
theorem semigroupUpperOnBand_five_of_scan
    (hscan : ∀ d b : ℕ, (d, b) ∈ Certificates.LowBandsDense.Band5FastEnumeration.targets →
      ∀ j < d, Certificates.LowBandsDense.Band5FastEnumeration.checkPrefix d b j [] = true) :
    SemigroupUpperOnBand 5 := by
  apply semigroupUpperOnBand_five_of_scan_representatives
  intro d b _ ht j
  exact ⟨AddEquiv.refl _, rfl, hscan d b ht j.val (ZMod.val_lt j)⟩

end Erdos361
