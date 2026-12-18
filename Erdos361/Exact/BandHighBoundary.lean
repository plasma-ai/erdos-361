module

public import Erdos361.Reciprocal.Definitions
import Erdos361.Exact.BandHighMiddle
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Max

/-!
# Rounding the lower boundary of the complementary prefix

At a minimum t below the target boundary T, the deficit n - (k+1)t
pays for T-t disjoint offset pairs. A deficit of one or two gives
the extra term at odd order. At even order a deficit of two leads
to a single chain ending at the midpoint.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem band_high_deficit {n r u t T D h : ℕ}
    (hr : 4 ≤ r) (heven : n = 2 * h) (hu : u = n / r)
    (hT : T = u + if n % r = 0 ∨ (Odd r ∧ n % r ≤ 2) then 0 else 1)
    (ht : t < T) (hn : n = r * t + D) :
    2 * (T - t) < D ∨ (Even r ∧ D = 2 ∧ T - t = 1) := by
  have heq : n = r * u + n % r := by rw [hu, Nat.add_comm, Nat.mod_add_div]
  have htu : t ≤ u := by split at hT <;> omega
  have hle := Nat.mul_le_mul_left r htu
  have hD : D = r * (u - t) + n % r := by rw [Nat.mul_sub]; omega
  have hmul := Nat.mul_le_mul_right (u - t) hr
  by_cases h : t < u
  · left
    split at hT
    · omega
    · rename_i h'
      have : n % r ≠ 0 := fun hz => h' (Or.inl hz)
      omega
  have hres : ¬ (n % r = 0 ∨ (Odd r ∧ n % r ≤ 2)) := by
    intro hres
    rw [ite_eq_left hres] at hT
    omega
  rw [ite_eq_right hres] at hT
  rw [show u = t by omega] at heq
  by_cases hlarge : 2 < n % r
  · left
    omega
  have he : Even r := (Nat.not_odd_iff_even).mp (fun ho => hres (Or.inr ⟨ho, by omega⟩))
  have hpos : n % r ≠ 0 := fun hz => hres (Or.inl hz)
  refine Or.inr ⟨he, ?_, by omega⟩
  obtain ⟨s, hs⟩ := he
  have hde : D = n % r := by omega
  rw [hs, Nat.add_mul] at hn
  omega

/-- The portion from S through V costs at most its canonical width
plus the empty pairs from W through the midpoint. -/
theorem band_high_boundary {A : Finset ℕ} {k n u T S B V W h : ℕ}
    (hk : 3 ≤ k) (hu : u = n / (k + 1)) (heven : n = 2 * h)
    (hT : T = u + if n % (k + 1) = 0 ∨ (Odd (k + 1) ∧ n % (k + 1) ≤ 2) then 0 else 1)
    (hsmall : (k + 1) * B + B ≤ u) (hV : u + k * B + k ≤ V) (hW : W + 2 * B ≤ 2 * u)
    (ha : Avoids A n) (hsep : ∀ y ∈ A, S < y → u < y + B) :
    (A ∩ Finset.Ioc S V).card ≤ V - T + 1 +
      ((Finset.Icc W h).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let C := A ∩ Finset.Ioc S V
  by_cases hc : C.Nonempty
  · let t := C.min' hc
    obtain ⟨htA, htI⟩ := Finset.mem_inter.mp (Finset.min'_mem C hc)
    have htmin : ∀ y ∈ C, t ≤ y := fun _ hy => Finset.min'_le _ _ hy
    have hsub : C ⊆ A ∩ Finset.Icc t V := fun y hy => Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hy).1, Finset.mem_Icc.mpr
        ⟨htmin y hy, (Finset.mem_Ioc.mp (Finset.mem_inter.mp hy).2).2⟩⟩
    have hc' := Finset.card_le_card hsub
    change C.card ≤ _
    rcases le_or_gt T t with htT | htT
    · have hsize := Finset.card_le_card (hsub.trans Finset.inter_subset_right)
      rw [Nat.card_Icc] at hsize
      omega
    have ht : u < t + B := hsep t htA (Finset.mem_Ioc.mp htI).1
    have htu : t ≤ u := by split at hT <;> omega
    have hTV : T ≤ V := by split at hT <;> omega
    let D := (k + 1) * (u - t) + n % (k + 1)
    have hn : n = (k + 1) * t + D := by
      unfold D
      rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le htu, hu, Nat.add_comm, Nat.mod_add_div]
    have hD : D < t ∧ t + D ≤ V := by
      have hs : n % (k + 1) < k + 1 := Nat.mod_lt n (Nat.succ_pos k)
      have hmul := Nat.mul_le_mul_left (k + 1) (show u - t + 1 ≤ B by omega)
      rw [Nat.mul_succ] at hmul
      have hmul' := Nat.mul_le_mul_left k (show u - t ≤ B by omega)
      simp only [Nat.succ_mul] at hmul hsmall
      unfold D
      rw [Nat.succ_mul]
      omega
    rcases band_high_deficit (by omega) heven hu hT htT hn with hmany | ⟨he, hd, heq⟩
    · have hm := band_high_middle (by omega) heven hn hmany hD.1 hD.2 (by omega : W ≤ 2 * t) ha htA
      have hholes := Finset.card_le_card (Finset.filter_subset_filter
        (fun y => y ∉ A ∧ n - y ∉ A) (Finset.Ico_subset_Icc_self (a := W) (b := h)))
      omega
    · have hm := band_high_middle_two (V := V) (by omega) he heven (hd ▸ hn)
        (by omega) (by omega) (by omega : W ≤ 2 * t) ha htA
      omega
  · change C.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hc, Finset.card_empty]
    omega

end Erdos361.Reciprocal
