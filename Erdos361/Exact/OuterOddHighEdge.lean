module

public import Erdos361.Exact.BandHighMiddle

/-!
# Odd sites below the lower edge at the join

The two offsets from the first chosen odd term have step two.
Any empty pair charged by their chains starts at or above twice
that term, beyond the pairs used by the even prefix.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Missing odd sites and late empty pairs cover the excess of
the odd progression below U. -/
theorem outer_odd_high_edge {m n U D N M t : ℕ} {A : Finset ℕ}
    (hm : 8 ≤ m) (hme : 2 ∣ m) (hn : n = m * U) (hu : 7 * D ≤ U)
    (hN : N + 1 = U + 2 * D) (hM : U + D / 2 ≤ M) (ht : t < U)
    (hd : 100 * (m * (U - t)) ≤ D) (ha : Avoids A n) (htA : t ∈ A) (hto : t % 2 = 1) :
    (U - t + 1) / 2 ≤ (((Icc t M).filter (fun x => x % 2 = 1)) \ A).card +
      ((Ioc N (n / 2)).filter (fun x => 8 * U < 4 * x + D ∧ x ∉ A ∧ n - x ∉ A)).card := by
  let B := (Icc t M).filter fun x => x % 2 = 1
  let g := m * (U - t)
  have hg : 8 * (U - t) ≤ g := Nat.mul_le_mul_right _ hm
  have hge : 2 ∣ g := dvd_mul_of_dvd_left hme _
  have hne : 2 ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left hme _
  have hsum : n = m * t + g := by
    unfold g
    rw [← Nat.mul_add, Nat.add_sub_of_le ht.le, hn]
  change 100 * g ≤ D at hd
  have hB (j : ℕ) (_hj : 0 < j) (hjg : j < g) (hjw : 2 ∣ j) : t + j ∈ B :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hcount := band_high_middle_offsets (h := n / 2) (d := (U - t + 1) / 2)
    (w := 2) (W := 2 * t) (by omega) (by omega) hsum (by decide) hge
    (by omega) (by omega) hB le_rfl ha htA
  refine hcount.trans (Nat.add_le_add_left (card_le_card ?_) _)
  intro x hx
  obtain ⟨hx, ha, hb⟩ := mem_filter.mp hx
  obtain ⟨hl, hr⟩ := mem_Ico.mp hx
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hr.le⟩, by omega, ha, hb⟩

end Erdos361.Reciprocal
