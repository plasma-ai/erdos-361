module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Erdos361.UpperBound.General.Fibers
import Mathlib.Tactic.Linarith

/-! # Finite reverse-pair caps at a small minimum -/

@[expose] public section

namespace Erdos361.Row10

/-- All multiples of the order strictly past the integer cutoff belong to the monoid. -/
def FiniteConductor (S : AddSubmonoid ℕ) (d T : ℕ) : Prop :=
  ∀ z : ℕ, d ∣ z → T < z → z ∈ S

/-- In a saturated quotient, the doubled zero fiber supplies a conductor as soon as
twice its cutoff fits the ceiling plus one period. -/
private theorem conductor_of_saturated {S : AddSubmonoid ℕ} {n x u v e C : ℕ}
    {A B : Finset (ZMod e)} (hs : SaturatedWindowPair S n x u v e A B)
    (hxS : x ∈ S) (hx : 0 < x) (hu : 2 * u ≤ C + x) : FiniteConductor S e C := by
  intro z hz hC
  exact mem_of_halfFull_windowFiber hxS hx hs.orderPos hs.orderDvd (hs.halfFull.1 0 hs.zero)
    (by simpa only [add_zero] using (ZMod.natCast_eq_zero_iff z e).mpr hz) (by omega)

/-- A lower bound on the saturated order gives its rational pair cap. -/
private theorem saturated_cap {S : AddSubmonoid ℕ} {n x u v e D : ℕ} {A B : Finset (ZMod e)}
    (hs : SaturatedWindowPair S n x u v e A B) (he : D ≤ e)
    (hex : x < 2 * ((rowResidues S x u).card + (rowResidues S x v).card)) :
    2 * (D : ℝ) * ((rowResidues S x u).card + (rowResidues S x v).card) ≤ (D + 1) * (x : ℝ) := by
  let M := (rowResidues S x u).card + (rowResidues S x v).card
  have h : 2 * M * e ≤ (e + 1) * x := calc
    _ ≤ 2 * ((A.card + B.card) * (x / e)) * e := by
      exact Nat.mul_le_mul_right e (Nat.mul_le_mul_left 2 hs.capacity)
    _ = (e + 1) * x := by
      rw [Nat.mul_assoc 2, Nat.mul_assoc (A.card + B.card), Nat.div_mul_cancel hs.orderDvd,
        ← Nat.mul_assoc, hs.rank]
  have h' : (2 : ℝ) * M * e ≤ ((e : ℝ) + 1) * x := by exact_mod_cast h
  have hx' : (x : ℝ) ≤ 2 * M := by exact_mod_cast hex.le
  have he' : (D : ℝ) ≤ e := by exact_mod_cast he
  have hM : (M : ℝ) = (rowResidues S x u).card + (rowResidues S x v).card := by
    simp [M]
  nlinarith [mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hx')]

/-- For a reversed pair the shorter slot is under the order-five conductor ceiling;
equal slots exclude order five by parity instead. The cap improves from `4/7` to
`6/11` whenever the shorter slot is also below the order-seven and order-nine gate. -/
theorem smallMin_pair_caps {S : AddSubmonoid ℕ} {n x u v T D : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hn6 : 6 ∣ n) (huv : u ≤ v)
    (hbudget : 2 * (u + v) + 1 ≤ n + x) (hfive : u = v ∨ 2 * u ≤ T + x)
    (h5 : ¬ FiniteConductor S 5 T) (h7 : ¬ FiniteConductor S 7 D)
    (h9 : ¬ FiniteConductor S 9 D) :
    let M : ℝ := (rowResidues S x u).card + (rowResidues S x v).card
    M ≤ 4 * x / 7 ∧ (2 * u ≤ D + x → M ≤ 6 * x / 11) := by
  intro M
  by_cases hex : x < 2 * ((rowResidues S x u).card + (rowResidues S x v).card)
  · have hn2 := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans hn6)
    obtain ⟨e, A, B, hs⟩ := halfWordSaturatedWindow hxS hx hn hn2 huv hbudget hex
    have he1 : e ≠ 1 := fun h => hs.targetNotDvd (h ▸ one_dvd n)
    have he3 : e ≠ 3 := fun h => hs.targetNotDvd (h ▸ (by decide : 3 ∣ 6).trans hn6)
    have he5 : e ≠ 5 := by
      rintro rfl
      rcases hfive with rfl | h
      · have hAB := hs.shortProjection.symm.trans hs.longProjection
        have hrank := hs.rank
        rw [hAB] at hrank
        omega
      · exact h5 (conductor_of_saturated hs hxS hx h)
    obtain ⟨k, hk⟩ := hs.orderOdd
    constructor
    · have h := saturated_cap hs (show 7 ≤ e by omega) hex
      change (2 : ℝ) * 7 * M ≤ (7 + 1) * x at h
      linarith
    · intro hD
      have he7 : e ≠ 7 := by
        rintro rfl
        exact h7 (conductor_of_saturated hs hxS hx hD)
      have he9 : e ≠ 9 := by
        rintro rfl
        exact h9 (conductor_of_saturated hs hxS hx hD)
      have h := saturated_cap hs (show 11 ≤ e by omega) hex
      change (2 : ℝ) * 11 * M ≤ (11 + 1) * x at h
      linarith
  · have h : 2 * M ≤ (x : ℝ) := by
      dsimp [M]
      exact_mod_cast le_of_not_gt hex
    constructor <;> intros <;> linarith [Nat.cast_nonneg (α := ℝ) x]

end Erdos361.Row10
