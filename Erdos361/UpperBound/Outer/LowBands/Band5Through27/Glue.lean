module

public import Erdos361.UpperBound.Outer.LowBands.Band5Complete
public import Erdos361.UpperBound.Outer.LowBands.Band5Through27.TopSplit
import Erdos361.UpperBound.Outer.LowBands.Band5Aperiodic
import Erdos361.UpperBound.Outer.LowBands.Band5Periodic

/-! # Band 5 assembly with the shifted scan through order 27 -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense
open Band5FastEnumeration

/-- The residual comparison when the top order is large and all missing orders through 27
have sparse fibers. -/
def Band5ResidualThrough27 : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n : ℕ in U, 420 ∣ n) →
    (∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) →
    (∀ᶠ n : ℕ in U, ∃ d, 52 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊)) →
    (∀ d, 0 < d → d < 28 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) →
    P (4 / 21) ≤ 1 / 42

/-- When the least dense order is at least 28, the original minimality premise gives sparse
fibers through order 27. The fivefold top quotient may have an independent order. -/
private theorem band5_shifted_above27_le (hres : Band5ResidualThrough27)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {d e : ℕ}
    {r : ZMod d} (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : a ≤ 5 / 42) (hd : 28 ≤ d) (hc : Band5ShiftedCase U S d e r) :
    P (4 / 21) ≤ 1 / 42 := by
  have hx := hc.fiber.mono fun _ h => h.1
  have hhalf : ∀ j : ℕ, 0 < j → j < 28 → ∀ᶠ n : ℕ in U,
      j ∣ leastPositive (S n) → ¬ j ∣ n → ∀ q : ZMod j,
        2 * (windowFiber (S n) (leastPositive (S n)) j ⌊(4 / 21 : ℝ) * n⌋₊ q).card ≤
          leastPositive (S n) / j := by
    intro j hj hlt
    exact hc.sparse j hj (hlt.trans_le hd)
  have ht : a ≤ 4 / 21 := ha.trans (by norm_num)
  rcases band5_top_cases_through27 hP ht hn hx hhalf with h | htop
  · exact h
  · exact hres hP hn hx (htop.mono fun _ ⟨q, hq, hqx, hqn, hAs, _⟩ =>
      ⟨q, hq, hqx, hqn, hAs⟩) hhalf

/-- The smaller shifted scan suffices once the revised large-top comparison is proved. -/
theorem semigroupUpperOnBand_five_of_scan_through27 (hres : Band5ResidualThrough27)
    (hscan : ∀ (d b : ℕ) [NeZero d], d < 28 → (d, b) ∈ targets → ∀ j : ZMod d,
      ∃ τ : ZMod d ≃+ ZMod d, τ (b : ZMod d) = b ∧ checkPrefix d b (τ j).val [] = true) :
    SemigroupUpperOnBand 5 := by
  apply semigroupUpperOnBand_five_of_shifted
  intro U S P a d e r hP hn ha hc
  rcases lt_or_ge d 28 with hdlt | hd28
  swap
  · exact band5_shifted_above27_le hres hP hn ha hd28 hc
  have he := hc.quotient_ge
  obtain ⟨n, hfib⟩ := hc.fiber.exists
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hfib.2.1 hfib.1
  rcases lt_or_eq_of_le (Nat.le_of_dvd hd hc.quotient_dvd) with hlt | heq
  · exact band5_periodic_shiftedCase_le hP ha hn hc hlt
  subst e
  let : NeZero d := ⟨hd.ne'⟩
  apply band5_aperiodic_shiftedCase_le_of_representatives hP ha hn hc
  intro b hbd hdiv hg j
  have hd6 : d ≠ 6 := fun h => hc.order_missing (h.symm ▸ (by decide : 6 ∣ 420))
  have hd7 : d ≠ 7 := fun h => hc.order_missing (h.symm ▸ (by decide : 7 ∣ 420))
  have ht := targets_iff d (List.mem_range.mpr hc.order_lt) b
    (List.mem_range.mpr (hbd.trans hc.order_lt))
  exact hscan d b hdlt (ht.mpr ⟨by omega, hc.order_missing, hc.order_ne_eleven,
    hc.order_ne_thirteen, hdiv, hbd, hg⟩) j

end Erdos361
