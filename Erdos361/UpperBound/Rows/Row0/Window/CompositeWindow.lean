module

public import Erdos361.UpperBound.Rows.Row0.Window.ScanCases
public import Erdos361.UpperBound.Rows.Row0.Window.WindowRelabel

/-! # Half-fiber bound at the composite orders of rank at least three -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- The order, cardinality and minimum arity of each composite case in the window bounds. -/
def CompositeSlot (e r q : ℕ) : Prop :=
  (e = 16 ∧ r = 3 ∧ q = 6) ∨
  (e = 18 ∧ r = 3 ∧ q = 7) ∨
  (e = 18 ∧ r = 4 ∧ q = 5) ∨
  (e = 24 ∧ r = 3 ∧ q = 9) ∨
  (e = 24 ∧ r = 4 ∧ q = 7) ∨
  (e = 27 ∧ r = 3 ∧ q = 10) ∨
  (e = 27 ∧ r = 4 ∧ q = 7) ∨
  (e = 27 ∧ r = 5 ∧ q = 6) ∨
  (e = 27 ∧ r = 6 ∧ q = 5) ∨
  (e = 27 ∧ r = 7 ∧ q = 4) ∨
  (e = 32 ∧ r = 3 ∧ q = 12) ∨
  (e = 32 ∧ r = 4 ∧ q = 9) ∨
  (e = 32 ∧ r = 7 ∧ q = 5)

private theorem slot_checked {e r q : ℕ} [NeZero e] (hs : CompositeSlot e r q) :
    (e = 18 ∨ e = 24 ∨ e = 16 ∨ e = 27 ∨ e = 32) ∧ 2 ≤ r ∧ e < q * r ∧ CoversScan e r q := by
  rcases hs with
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact ⟨by decide, by decide, by decide, covers_16_3_6⟩
  · exact ⟨by decide, by decide, by decide, covers_18_3_7⟩
  · exact ⟨by decide, by decide, by decide, covers_18_4_5⟩
  · exact ⟨by decide, by decide, by decide, covers_24_3_9⟩
  · exact ⟨by decide, by decide, by decide, covers_24_4_7⟩
  · exact ⟨by decide, by decide, by decide, covers_27_3_10⟩
  · exact ⟨by decide, by decide, by decide, covers_27_4_7⟩
  · exact ⟨by decide, by decide, by decide, covers_27_5_6⟩
  · exact ⟨by decide, by decide, by decide, covers_27_6_5⟩
  · exact ⟨by decide, by decide, by decide, covers_27_7_4⟩
  · exact ⟨by decide, by decide, by decide, covers_32_3_12⟩
  · exact ⟨by decide, by decide, by decide, covers_32_4_9⟩
  · exact ⟨by decide, by decide, by decide, covers_32_7_5⟩

/-- A projected window in any of these slots satisfies the required vacancy estimate. -/
theorem half_zero_of_composite_slot {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y z : ℝ} {x T : ℕ → ℕ} {e g q h : ℕ} [NeZero e] {B : Finset (ZMod e)}
    {b : ZMod e} (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45)
    (hg : 0 < g) (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hy : IsActualPeriod U S x Y) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) (hlarge : Y / h < z)
    (hrank : h * B.card + 2 ≤ e + h) (hzero : 0 ∈ B) (hmiss : b ∉ h • B)
    (hgrow : q * B.card ≤ (q • B).card + (q - 1)) (hq : q ≤ h)
    (hs : CompositeSlot e B.card q) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  obtain ⟨ho, hr, hsize, hscan⟩ := slot_checked hs
  obtain ⟨n, hn, hbn⟩ := (hdiv.and hb).exists
  have hmiss' : b ∉ q • B := fun h => hmiss (Finset.nsmul_subset_nsmul_right hzero hq h)
  obtain ⟨K, hfit, hc⟩ := covered_of_scan ho hr hsize rfl hzero hn hbn hmiss' hgrow hscan h hq hrank
  exact half_zero_of_affine_cover hP hdiv hexcess ha₁ ha₂ hg hgx hy he hT hz hfix hb ht
    hbudget hlarge hrank hfit hc

end Erdos361.Row0
