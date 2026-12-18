module

public import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sparse fibers of a bounded quotient

The Apéry count: the members of `S` through `E` are at most `E / x` rows of residues modulo the
least positive member `x`. When `d ∣ x`, the residues of a row lying over a label modulo `d` are
at most the members of that label in the last window, its fiber. If the row modulo `d` has at
most `m` labels and no fiber is more than half full, the row has at most `m x / (2 d)` residues,
and the profile at the cutoff is at most `m s / (2 d)`. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- The residues of a row over a label are at most the members of that label in the last
window. -/
theorem card_filter_rowResidues_le_windowFiber {S : AddSubmonoid ℕ} {x d Y : ℕ} (hxS : x ∈ S)
    (hx : 0 < x) (hdx : d ∣ x) (r : ZMod d) :
    ((rowResidues S x Y).filter fun c => (c.cast : ZMod d) = r).card ≤
      (windowFiber S x d Y r).card := by
  classical
  refine le_trans (Finset.card_le_card (t := (windowFiber S x d Y r).image (Nat.cast : ℕ → ZMod x))
    fun c hc => ?_) Finset.card_image_le
  obtain ⟨hc, hcr⟩ := Finset.mem_filter.mp hc
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hyY, hyS⟩ := Finset.mem_filter.mp hy
  have hyY := Finset.mem_range.mp hyY
  -- The largest member through `Y` of the residue of `y`.
  set z := y + (Y - y) / x * x
  have hzS : z ∈ S := S.add_mem hyS (by simpa [smul_eq_mul] using S.nsmul_mem hxS ((Y - y) / x))
  have hzY : z ≤ Y := by have := Nat.div_mul_le_self (Y - y) x; omega
  have hzx : Y < z + x := by
    have := Nat.lt_div_mul_add (a := Y - y) hx
    omega
  have hzc : (z : ZMod x) = (y : ZMod x) := by simp [z]
  refine Finset.mem_image.mpr ⟨z, ?_, hzc⟩
  unfold windowFiber lastWindow
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hzx⟩,
    ?_, hzS⟩
  rw [← ZMod.cast_natCast hdx z, hzc, hcr]

/-- A row modulo `x` has at most as many residues as the fibers of its labels modulo `d`. -/
theorem card_rowResidues_le_sum_windowFiber {S : AddSubmonoid ℕ} {x d Y : ℕ} (hxS : x ∈ S)
    (hx : 0 < x) (hdx : d ∣ x) :
    (rowResidues S x Y).card ≤ ∑ r ∈ rowResidues S d Y, (windowFiber S x d Y r).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := (ZMod.cast : ZMod x → ZMod d))
    (t := rowResidues S d Y) fun c hc => by
      rw [← image_cast_rowResidues hdx]
      exact Finset.mem_image_of_mem _ hc]
  exact Finset.sum_le_sum fun r _ => card_filter_rowResidues_le_windowFiber hxS hx hdx r

/-- **Apéry count.** The members of `S` through `E` are at most `E / x` rows. -/
theorem semigroupPrefixCard_le_rows {S : AddSubmonoid ℕ} (hx : 0 < leastPositive S) (E : ℕ) :
    semigroupPrefixCard S E ≤ E / leastPositive S * (rowResidues S (leastPositive S) E).card := by
  classical
  rw [semigroupPrefixCard_eq_sum_rowResidues (leastPositive_mem hx) hx
    (fun y hy hy0 => by unfold leastPositive; exact Nat.sInf_le ⟨hy0, hy⟩) E]
  calc ∑ i ∈ Finset.range (E / leastPositive S), (rowResidues S (leastPositive S)
        (E - i * leastPositive S)).card
      ≤ ∑ _i ∈ Finset.range (E / leastPositive S), (rowResidues S (leastPositive S) E).card :=
        Finset.sum_le_sum fun i _ => Finset.card_le_card (rowResidues_mono _ _ (Nat.sub_le _ _))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Sparse fibers.** If along the ultrafilter `d` divides the least positive member, the row
modulo `d` through `s n` has at most `m` labels and no fiber is more than half full, then the
profile at `s` is at most `m s / (2 d)`. -/
theorem profile_le_of_sparse {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) {s : ℝ} (hs : 0 ≤ s) {d m : ℕ} (hd : 0 < d)
    (h : ∀ᶠ n : ℕ in l, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      (rowResidues (S n) d ⌊s * n⌋₊).card ≤ m ∧
      ∀ r, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊s * n⌋₊ r).card ≤
        leastPositive (S n) / d) :
    P s ≤ m * s / (2 * d) := by
  refine le_of_tendsto (hP.tendsto s) ?_
  filter_upwards [h, hP.le_atTop (eventually_gt_atTop 0)] with n ⟨hx, hdx, hm, hfib⟩ hn
  set x := leastPositive (S n)
  set E := ⌊s * n⌋₊
  obtain ⟨q, hq⟩ := hdx
  have hxq : x / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
  -- Twice the row is at most `m q`.
  have hrow : 2 * (rowResidues (S n) x E).card ≤ m * q := by
    have := card_rowResidues_le_sum_windowFiber (S := S n) (Y := E) (leastPositive_mem hx) hx
      ⟨q, hq⟩
    have hsum : 2 * ∑ r ∈ rowResidues (S n) d E, (windowFiber (S n) x d E r).card ≤
        (rowResidues (S n) d E).card * q := by
      rw [Finset.mul_sum]
      calc ∑ r ∈ rowResidues (S n) d E, 2 * (windowFiber (S n) x d E r).card
          ≤ ∑ _r ∈ rowResidues (S n) d E, q := Finset.sum_le_sum fun r _ => hxq ▸ hfib r
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    nlinarith
  -- Twice `d` times the count is at most `m E`.
  have hcount : 2 * d * semigroupPrefixCard (S n) E ≤ m * E := by
    have h1 := semigroupPrefixCard_le_rows hx E
    have h2 : E / x * x ≤ E := Nat.div_mul_le_self E x
    calc 2 * d * semigroupPrefixCard (S n) E ≤ 2 * d * (E / x * (rowResidues (S n) x E).card) :=
          Nat.mul_le_mul_left _ h1
      _ = d * (E / x) * (2 * (rowResidues (S n) x E).card) := by ring
      _ ≤ d * (E / x) * (m * q) := Nat.mul_le_mul_left _ hrow
      _ = m * (E / x * (d * q)) := by ring
      _ ≤ m * E := by rw [← hq]; exact Nat.mul_le_mul_left _ h2
  have hE : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hcount' : (2 * d : ℝ) * semigroupPrefixCard (S n) E ≤ m * (s * n) := by
    have : ((2 * d * semigroupPrefixCard (S n) E : ℕ) : ℝ) ≤ ((m * E : ℕ) : ℝ) := by
      exact_mod_cast hcount
    push_cast at this
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold prefixDensity
  rw [div_le_div_iff₀ hn' (by positivity)]
  nlinarith

end Erdos361
