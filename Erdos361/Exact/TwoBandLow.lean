module

public import Erdos361.Exact.TwoBandDefs
import Erdos361.Exact.TwoBandLocal
import Erdos361.Exact.TwoBandRank

/-! # The short cutoff through the two bands at order seven -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

set_option maxHeartbeats 1000000 in
/-- The two rank bounds and the capacity through N give the
three possible corrections as the second band is truncated. -/
private theorem two_band_low_count {A : Finset ℕ} {U V t r D N : ℕ}
    (hn : 7 * V = 8 * U + 4 * r) (hr : r ≤ 1) (hw : U + t = V)
    (hD : 1200 ≤ D) (ht : 100 * D ≤ t)
    (hl : 282 * (7 * V) ≤ 1000 * N) (hu : 1000 * N ≤ 300 * (7 * V))
    (hA : A ⊆ Icc 1 N) (ha : Avoids A (7 * V))
    (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    A.card ≤ twoBandLow N (7 * V) := by
  have hbase : (3 * (7 * V) + 55) / 56 + r = 3 * t := by omega
  simp only [twoBandLow, show 7 * V / 7 = V by omega]
  by_contra! h
  have hsize : 3 * t ≤ A.card + (2 * V - N) := by split_ifs at h <;> omega
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (U - D) (U + t / 2)
  let Y := A ∩ Icc (2 * U - D) (2 * U + t / 2)
  let R := A ∩ Ioc (U + t / 2) (V + D)
  let S := A ∩ Ioc (2 * U + t / 2) (2 * V + D)
  have hsub : A ⊆ E ∪ X ∪ Y ∪ R ∪ S := by
    intro x hx
    have hp := mem_Icc.mp (hA hx)
    have := two_band_local hn hr hD hH ha hx (by omega)
    simp only [E, X, Y, R, S, mem_union, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    omega
  have hcard : A.card ≤ E.card + X.card + Y.card + R.card + S.card := by
    refine (card_le_card hsub).trans ?_
    iterate 4 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  have hpieces : 4 ≤ X.card ∧ 3 ≤ Y.card ∧ 5 ≤ R.card ∧ 3 ≤ S.card := by
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    have hx := card_le_card (show X ⊆ Icc (U - D) (U + t / 2) from inter_subset_right)
    have hy := card_le_card (show Y ⊆ Icc (2 * U - D) (2 * U + t / 2) from inter_subset_right)
    have hr' := card_le_card (show R ⊆ Ioc (U + t / 2) (V + D) from inter_subset_right)
    have hs := card_le_card (show S ⊆ Ioc (2 * U + t / 2) (2 * V + D) from inter_subset_right)
    simp only [Nat.card_Icc, Nat.card_Ioc] at he hx hy hr' hs
    clear h hbase
    have he' : E.card ≤ D := by omega
    have hx' : X.card ≤ t / 2 + D + 1 := by omega
    have hy' : Y.card ≤ t / 2 + D + 1 := by omega
    have hR' : R.card + t / 2 ≤ t + D := by omega
    have hS' : S.card + t / 2 ≤ 2 * t + D := by omega
    clear he hx hy hr' hs
    omega
  obtain ⟨hx, hy, hR, hS⟩ := hpieces
  have hleft := two_band_left (X := X) (Y := Y) hn hr hw ha hD ht Subset.rfl Subset.rfl hx hy
  obtain ⟨hpair, htop, hdrop⟩ :=
    two_band_right (E := E) (X := R) (Y := S) hn hr hw ha hD ht
      Subset.rfl Subset.rfl Subset.rfl hR hS
  have hcap : S.card ≤ N - (2 * U + t / 2) := by
    rw [← Nat.card_Ioc]
    apply card_le_card
    intro x hx
    obtain ⟨hxA, hxl⟩ := mem_inter.mp hx
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hxl).1, (mem_Icc.mp (hA hxA)).2⟩
  split_ifs at h <;> omega

/-- Density of the first band suffices for the exact short-cutoff bound. -/
theorem two_band_low_upper {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n)
    (hn : 10 ^ 18 ≤ n) (hl : 282 * n ≤ 1000 * N) (hu : 1000 * N ≤ 300 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hH : 10 ^ 12 * (Ioc (n / 8) (n / 7) \ A).card ≤ n) :
    A.card ≤ twoBandLow N n := by
  obtain ⟨w, rfl⟩ := hd
  rw [show 420 * w = 7 * (60 * w) by omega] at ha ⊢
  rw [show 420 * w / 7 = 60 * w by omega] at hH
  exact two_band_low_count (U := 420 * w / 8) (t := 60 * w - 420 * w / 8)
    (r := w % 2) (D := 420 * w / 10 ^ 8) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hA ha (by omega)

end Erdos361.Reciprocal
