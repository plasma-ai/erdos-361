module

public import Erdos361.UpperBound.Vosper
import Erdos361.UpperBound.Shared.Window
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Vosper.Theorem

/-! # Forced progressions from the missing power -/

@[expose] public section

open scoped Pointwise
open Vosper

namespace Erdos361.Row0

/-- Without a progression each sum through the penultimate one gains the entire rank. -/
theorem progression_of_omission {e h : ℕ} {B : Finset (ZMod e)} {b : ZMod e}
    (hp : e.Prime) (hh : 2 ≤ h) (h0 : 0 ∈ B) (hr : 2 ≤ B.card)
    (hsize : e < h * B.card) (hmiss : b ∉ h • B) :
    ∃ a d : ZMod e, d ≠ 0 ∧ B = apSegment a d B.card := by
  have : NeZero e := ⟨hp.ne_zero⟩
  have hsmall (k : ℕ) (hk : k < h) : (k • B).card + B.card ≤ e := by
    by_contra! h
    obtain ⟨x, hx, y, hy, heq⟩ := Shared.exists_add_eq_of_card_lt
      (A := k • B) (B := B) (by rwa [ZMod.card]) b
    apply hmiss
    apply Finset.nsmul_subset_nsmul_right h0 (show k + 1 ≤ _ from hk)
    rw [succ_nsmul]
    exact Finset.mem_add.mpr ⟨x, hx, y, hy, heq⟩
  by_contra hno
  have hgrow (k : ℕ) (hk : k < h) : k * B.card ≤ (k • B).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk₀ : k = 0
      · simp [hk₀]
      have hi := ih (by omega)
      have htwo : 2 ≤ (k • B).card :=
        le_trans hr (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hi)
      have hcd := ZMod.cauchy_davenport hp
        (Finset.card_pos.mp (show 0 < (k • B).card by omega)) (show B.Nonempty from ⟨0, h0⟩)
      have hle := hsmall (k + 1) hk
      rw [succ_nsmul] at hle
      have hlo := (min_le_iff.mp hcd).resolve_left (by omega)
      rw [succ_nsmul, Nat.succ_mul]
      by_contra! hlt
      obtain ⟨_, a, d, hd, _, hB⟩ := vosper hp htwo hr (by omega) (by omega)
      exact hno ⟨a, d, hd, hB⟩
  have hi := hgrow (h - 1) (by omega)
  have hle := hsmall (h - 1) (by omega)
  rw [Nat.sub_mul, one_mul] at hi
  omega

end Erdos361.Row0
