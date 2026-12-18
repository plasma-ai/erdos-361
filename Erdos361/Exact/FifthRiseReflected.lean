module

public import Erdos361.Exact.FifthsBandWindow
import all Erdos361.Exact.FinalNineShape

/-!
# The reflected bound below two fifths

Any term above the reflected window near three fifths has a
complement well inside the double of the first band. Two distinct
first-band terms complete it, so the window bound applies.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The reflected maximum stays at n/5 + 1 through the rising interval. -/
theorem fifth_rise_high {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n) (hl : 3 * n ≤ 8 * N) (hu : 5 * N + 20 ≤ 2 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 20 * (Ioc (n / 6) (n / 5) \ (A ∩ Icc 1 N)).card ≤ n) :
    A.card ≤ n / 5 + 1 := by
  let D := n / 100000
  let M := max N (2 * n / 5 - D)
  have hM : N ≤ M ∧ M ≤ 2 * n / 5 ∧ 2 * n / 5 ≤ M + D := by unfold M; omega
  have hholes : 1000 * (Ioc (n / 6) (n / 5) \ A).card ≤ D := by
    have := card_le_card (sdiff_subset_sdiff (Subset.refl (Ioc (n / 6) (n / 5)))
      (show A ∩ Icc 1 N ⊆ A from inter_subset_left))
    unfold D
    omega
  have hsub : A ⊆ Icc 1 (n - M - 1) := by
    intro x hx
    have hx' := mem_Icc.mp (hA hx)
    refine mem_Icc.mpr ⟨hx'.1, ?_⟩
    by_contra! h
    unfold D at *
    exact final_nine_gap ha (by omega) hholes hx (by omega) (k := 2) (by decide) (by decide)
      (by omega) (by omega)
  have hpre : A ∩ Icc 1 N ⊆ A ∩ Icc 1 M :=
    subset_inter inter_subset_left (inter_subset_right.trans (Icc_subset_Icc le_rfl hM.1))
  have h := fifths_band_window_high ((by decide : 30 ∣ 420).trans hd) hn hM.2.2
    (by omega) hsub ha ((Nat.mul_le_mul_left _
      (card_le_card (sdiff_subset_sdiff Subset.rfl hpre))).trans hh)
  omega

end Erdos361.Reciprocal
