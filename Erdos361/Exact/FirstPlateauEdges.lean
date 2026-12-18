module

public import Erdos361.Exact.BandHighLow
import Erdos361.Exact.BandCount
import Erdos361.Exact.BandCountMiddle
import Erdos361.Exact.BandCountTop
import Erdos361.Exact.BandCountPlateauLower
import Erdos361.Exact.BandHighLower
import all Erdos361.Exact.FifthIntervals

/-! # The order-four witnesses and the upper edge of the prefix -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem first_plateau_lower {n N : ℕ} (hd : 60 ∣ n) (hn : 10 ^ 12 ≤ n)
    (hl : n / 4 ≤ N) (hu : 10 * N ≤ 3 * n) :
    n / 20 + 4 ≤ intervalMaximumSize N n ∧
    n / 2 - N + n / 20 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have low := band_plateau_lower (k := 4) (n := n) (u := n / 5)
    (by decide) (by omega) (by omega) hl (by omega)
  have high := band_high_lower (k := 4) (n := n) (N := n / 4) (u := n / 5)
    (h := n / 2) (by decide) (by omega) (by omega) (by omega) (by omega)
  have ht := fifth_trim (n := n) (M := n - n / 4 - 1) (N := n - N - 1)
  constructor <;> omega

/-- Three terms of the dense interval complete any site sufficiently
far above one quarter. Four terms exclude the intermediate sites. -/
theorem first_plateau_edges {n N : ℕ} {A : Finset ℕ} (hd : 60 ∣ n) (hn : 10 ^ 12 ≤ n)
    (hu : 10 * N ≤ 3 * n) (ha : Avoids A n)
    (hh : 10 ^ 9 * (Ioc (n / 5) (n / 4) \ A).card ≤ n) :
    let B := 4 * (4 * ((Ioc (n / 5) (n / 4) \ A).card + 4) + 2)
    ∀ x ∈ A, x ≤ N → x ≤ B ∨ (n / 5 < x + B ∧ x ≤ n / 4 + B) := by
  let H := (Ioc (n / 5) (n / 4) \ A).card
  let B := 4 * (4 * (H + 4) + 2)
  have hH : H = n / 4 - n / 5 - (A ∩ Ioc (n / 5) (n / 4)).card := by
    have h := card_sdiff_add_card_inter (Ioc (n / 5) (n / 4)) A
    rw [Nat.card_Ioc, inter_comm] at h
    unfold H
    omega
  have hb : 1000000 * B ≤ n := by unfold B H; omega
  have hgap := band_high_gap (k := 4) (z := 0) (B := B) (by decide)
    (by omega) (by omega) ha hH rfl (N + 1) (by omega)
  change ∀ x ∈ A, x ≤ N → x ≤ B ∨ (n / 5 < x + B ∧ x ≤ n / 4 + B)
  intro x hx hxN
  refine or_iff_not_imp_left.mpr fun h => ⟨?_, ?_⟩
  · exact band_no_intermediate (k := 4) (z := 0) (B := B) (by decide) (by omega)
      (by omega) ha hx hH rfl (by omega)
  · by_contra! h'
    exact hgap x (mem_Ico.mpr ⟨by omega, by omega⟩) hx

/-- Trim the unused part of the cutoff before applying the plateau
count. The resulting interval has at most H + B holes. -/
theorem first_plateau_low_upper {n N : ℕ} {A : Finset ℕ}
    (hd : 60 ∣ n) (hn : 10 ^ 12 ≤ n) (hl : n / 4 ≤ N) (hu : 10 * N ≤ 3 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 9 * (Ioc (n / 5) (n / 4) \ A).card ≤ n) :
    A.card ≤ n / 20 + 4 := by
  let H := (Ioc (n / 5) (n / 4) \ A).card
  let B := 4 * (4 * (H + 4) + 2)
  let M := min N (n / 4 + B)
  have hm : n / 4 ≤ M ∧ M ≤ n / 4 + B := by unfold M; omega
  have hsub : A ⊆ Icc 1 M := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hA hx)
    have he : x ≤ B ∨ (n / 5 < x + B ∧ x ≤ n / 4 + B) :=
      first_plateau_edges hd hn hu ha hh x hx hxN
    exact mem_Icc.mpr ⟨hx1, by unfold M; omega⟩
  have hholes : (Ioc (n / 5) M \ A).card ≤ H + B := by
    have hs : Ioc (n / 5) M \ A ⊆ (Ioc (n / 5) (n / 4) \ A) ∪ Ioc (n / 4) M := by
      intro x hx
      simp only [mem_union, mem_sdiff, mem_Ioc] at hx ⊢
      grind
    have h := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at h
    unfold H
    omega
  let b := M - n / 4
  have ht : A.card + b ≤ M - (n / 5 - (4 + 1) / 2) + (4 - 2) := by
    apply band_upper_of_top (k := 4) (z := 0) (by decide) (by omega) (by omega)
      (by omega) hsub ha rfl rfl
    · unfold b
      unfold B H at *
      omega
    intro E hEA hE v hBv T hTA hT h hh' htop
    rw [zero_add] at hE hBv htop
    exact band_plateau_top_card_le (k := 4) (by decide) (by unfold b; omega)
      ha hEA hE hBv hTA hT hh' htop
  unfold b at ht
  omega

end Erdos361.Reciprocal
