module

public import Erdos361.Exact.BandHighMiddle
import Mathlib.Data.Finset.Max

/-! # The odd progression at seven thirtieths

Charge each odd position below 5D to a missing odd site or a complementary
pair above the range already charged by the largest even term.
-/

@[expose] public section

namespace Erdos361.Reciprocal

theorem fourth_local_odd_boundary {D v : ℕ} {A : Finset ℕ}
    (hd : 2 ∣ D) (hn : 10 ^ 18 ≤ D) (ha : Avoids A (30 * D))
    (hsmall : ∀ x ∈ A, x ≤ 7 * D → x % 2 = 1 → 5 * D ≤ x + D / 10 ^ 8)
    (hv : v ≤ D / 10) (hve : v % 2 = 0) :
    ((A ∩ Finset.Icc 1 (7 * D - 1 - v)).filter (fun x => x % 2 = 1)).card ≤ D - v / 2 +
      ((Finset.Ioc (19 * D / 2 + D / 10) (15 * D)).filter
        (fun y => y ∉ A ∧ 30 * D - y ∉ A)).card := by
  let N := 7 * D - 1 - v
  let C := (A ∩ Finset.Icc 1 N).filter (fun x => x % 2 = 1)
  change C.card ≤ _
  by_cases hc : C.Nonempty
  · let t := C.min' hc
    obtain ⟨ht, hodd⟩ := Finset.mem_filter.mp (show t ∈ C from Finset.min'_mem C hc)
    have htA := (Finset.mem_inter.mp ht).1
    let B := (Finset.Icc t N).filter (fun x => x % 2 = 1)
    have hsub : C ⊆ B ∩ A := by
      intro y hy
      have hty : t ≤ y := Finset.min'_le C y hy
      obtain ⟨hy, hyodd⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyA, hyI⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hty, (Finset.mem_Icc.mp hyI).2⟩, hyodd⟩, hyA⟩
    have hmaps : Set.MapsTo (fun x => x / 2) B (Finset.Icc (t / 2) (N / 2)) := by
      intro x hx
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hl, Nat.div_le_div_right hu⟩
    have hinj : Set.InjOn (fun x => x / 2) B := by
      intro x hx y hy he
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      change x / 2 = y / 2 at he
      omega
    have hsize := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Nat.card_Icc] at hsize
    have hN : N = 2 * (5 * D / 2 + (D - v / 2)) - 1 := by unfold N; omega
    have hcount := Finset.card_le_card hsub
    have hsplit := Finset.card_sdiff_add_card_inter B A
    rcases le_or_gt (5 * D) t with htlo | htlo
    · omega
    have hnear := hsmall t htA (by omega) hodd
    let g := 30 * D - 6 * t
    let d := (5 * D - t + 1) / 2
    have hB (j : ℕ) (_hj : 0 < j) (hjg : j < g) (hjw : 2 ∣ j) : t + j ∈ B := by
      unfold g at hjg
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
      unfold N
      omega
    have hoff := band_high_middle_offsets (r := 6) (D := g) (d := d) (w := 2)
      (h := 15 * D) (W := 19 * D / 2 + D / 10 + 1) (by decide) (by omega)
      (by unfold g; omega) (by decide) (by unfold g; omega) (by unfold g d; omega)
      (by unfold g; omega) hB (by omega) ha htA
    have hI : Finset.Ico (19 * D / 2 + D / 10 + 1) (15 * D) ⊆
        Finset.Ioc (19 * D / 2 + D / 10) (15 * D) := by
      intro y hy
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hy
      exact Finset.mem_Ioc.mpr ⟨hl, hu.le⟩
    have hcharge := hoff.trans (Nat.add_le_add_left
      (Finset.card_le_card (Finset.filter_subset_filter _ hI)) _)
    unfold d at hcharge
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hc, Finset.card_empty]
    exact Nat.zero_le _

end Erdos361.Reciprocal
