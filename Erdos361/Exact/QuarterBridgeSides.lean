module

public import Erdos361.Exact.FinalBandRankSides
public import Erdos361.Exact.FinalBandShape
import Erdos361.Exact.TenHighLeftRank
import Erdos361.Exact.TenRank

/-!
# The two sides of the three bands above three sevenths

Write n = 7V, U = n / 8 and t = V - U. Split each band t / 2
sites past its lower endpoint. If the midpoint is selected, its
complement gives the stronger pair constraints on the lower sides.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The partitions 1133 and 1223 give the lower endpoint bound.
When the prefix also avoids n / 2 use the partitions 13 and 22. -/
theorem quarter_bridge_left {A X Y Z : Finset ℕ} {n U V t D : ℕ}
    (hd : 14 ∣ n) (hU : U = n / 8) (hV : 7 * V = n) (hw : U + t = V)
    (ha : Avoids A n) (hD : 1 ≤ D) (ht : 100 * D ≤ t)
    (hx : X ⊆ A ∩ Icc (U - D) (U + t / 2))
    (hy : Y ⊆ A ∩ Icc (2 * U - D) (2 * U + t / 2))
    (hz : Z ⊆ A ∩ Icc (3 * U - D) (3 * U + t / 2))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) (hsz : 2 ≤ Z.card) :
    X.card + Y.card + Z.card + 6 * t ≤ 3 * n / 28 + 3 + 3 * (t / 2) ∧
      (Avoids A (n / 2) →
        X.card + Y.card + Z.card + 6 * t ≤ 3 * n / 28 + 2 + 3 * (t / 2)) := by
  have cx := card_le_card (hx.trans inter_subset_right)
  have cy := card_le_card (hy.trans inter_subset_right)
  have cz := card_le_card (hz.trans inter_subset_right)
  rw [Nat.card_Icc] at cx cy cz
  constructor
  · have hempty : (∅ : Finset ℕ) ⊆ A ∩ Icc (4 * U) (4 * U) := empty_subset _
    have h₁ := ten_high_left_rank (i := 2) (j := 2) (k := 0) ha hx hz hempty
      (by omega) (by omega) (by omega) (by decide) (by decide) hsx hsz (by decide) (by omega)
    have h₂ := ten_high_left_rank (i := 1) (j := 2) (k := 1) ha hx hy hz
      (by omega) (by omega) (by omega) (by decide) (by decide)
      (by omega) hsy (by omega) (by omega)
    omega
  · intro hh
    have h₁ : n / 2 + X.card + Z.card < U + t / 2 + (3 * U + t / 2) + 2 := by
      by_contra! h
      obtain ⟨S, hS, _, he⟩ := ten_high_left_pair (s := n / 2) hx hz
        (by omega) (by omega) le_rfl (by omega) (by omega) h (by omega)
      exact hh S (mem_powerset.mpr hS) he
    have h₂ : n / 2 + 2 * Y.card < 2 * (2 * U + t / 2) + 3 := by
      by_contra! h
      obtain ⟨S, hS, _, he⟩ := ten_high_left_double (s := n / 2) hy
        (by omega) le_rfl hsy h (by omega)
      exact hh S (mem_powerset.mpr hS) he
    omega

theorem quarter_bridge_local {n N D : ℕ} {A : Finset ℕ}
    (hd : 14 ∣ n) (hA : A ⊆ Icc 1 N) (hN : N + D ≤ 4 * (n / 8)) (ha : Avoids A n)
    (hD : 1200 ≤ D) (hH : 1000 * (Ioc (n / 8) (n / 7) \ A).card ≤ D) :
    ∀ x ∈ A, x ∈ Icc 1 D ∨ x ∈ Icc (n / 8 - D) (n / 7 + D) ∨
      x ∈ Icc (2 * (n / 8) - D) (2 * (n / 7) + D) ∨
      x ∈ Icc (3 * (n / 8) - D) (3 * (n / 7) + D) := by
  have h7 : 7 * (n / 7) = n := Nat.mul_div_cancel' ((by decide : 7 ∣ 14).trans hd)
  have hn : 7 * (n / 7) = 8 * (n / 8) + n % 8 := by omega
  rw [← h7] at ha
  intro x hx
  have hx' := mem_Icc.mp (hA hx)
  have := final_band_local_term hn ha hD hH hx (by omega)
  simp only [mem_Icc]
  omega

end Erdos361.Reciprocal
