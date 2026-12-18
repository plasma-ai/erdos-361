module

public import Erdos361.Exact.BandHighLow
import Erdos361.Exact.BandCount
import Erdos361.Exact.BandCountMiddle
import Erdos361.Exact.BandCountTop
import Erdos361.Exact.BandCountPlateauLower
import Erdos361.Exact.BandHighLower
import all Erdos361.Exact.FifthIntervals

/-! # The order-five plateau on the fourth band -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The reciprocal witness persists on the lower side. Trimming
the reflected witness removes at most the change in cutoff. -/
theorem fourth_plateau_lower {n N : ℕ} (hd : 420 ∣ n) (hn : 10 ^ 24 ≤ n)
    (hl : n / 5 ≤ N) (hu : 30 * N ≤ 7 * n) :
    n / 30 + 6 ≤ intervalMaximumSize N n ∧
    n / 2 - N + n / 30 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have hlow := band_plateau_lower (k := 5) (u := n / 6) (n := n)
    (by decide) (by omega) (by omega) hl (by omega)
  have hhigh := band_high_lower (k := 5) (n := n) (N := n / 5) (u := n / 6) (h := n / 2)
    (by decide) (by omega) (by omega) (by omega) (by omega)
  have htrim := fifth_trim (n := n) (N := n - N - 1) (M := n - n / 5 - 1)
  constructor <;> omega

/-- Five terms from the dense interval exclude intermediate sites.
Four exclude sites sufficiently far above one fifth. -/
theorem fourth_plateau_edges {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 24 ≤ n) (hu : 30 * N ≤ 7 * n) (ha : Avoids A n)
    (hh : 10 ^ 18 * (Ioc (n / 6) (n / 5) \ A).card ≤ n) :
    let B := 5 * (5 * ((Ioc (n / 6) (n / 5) \ A).card + 5) + 2)
    ∀ x ∈ A, x ≤ N → x ≤ B ∨ (n / 6 < x + B ∧ x ≤ n / 5 + B) := by
  let H := (Ioc (n / 6) (n / 5) \ A).card
  let B := 5 * (5 * (H + 5) + 2)
  have hH : H = n / 5 - n / 6 - (A ∩ Ioc (n / 6) (n / 5)).card := by
    have h := card_sdiff_add_card_inter (Ioc (n / 6) (n / 5)) A
    rw [Nat.card_Ioc, inter_comm] at h
    unfold H
    omega
  have hb : 100 * B ≤ n := by unfold B H; omega
  have hW : N + 1 + 2 * B ≤ 2 * (n / 6) := by
    have h : 100 ≤ n := by omega
    have h6 : n = 6 * (n / 6) := by omega
    linarith only [hu, hb, h, h6]
  have hgap := band_high_gap (k := 5) (z := 0) (B := B) (by decide)
    (by omega) (by omega) ha hH rfl (N + 1) hW
  change ∀ x ∈ A, x ≤ N → x ≤ B ∨ (n / 6 < x + B ∧ x ≤ n / 5 + B)
  intro x hx hxN
  refine or_iff_not_imp_left.mpr fun h => ⟨?_, ?_⟩
  · exact band_no_intermediate (k := 5) (z := 0) (B := B) (by decide) (by omega)
      (by omega) ha hx hH rfl (by omega)
  · by_contra! h'
    exact hgap x (mem_Ico.mpr ⟨by omega, by omega⟩) hx

/-- Truncate just above one fifth before applying the plateau count.
Every extra site offsets one missing term of the upper interval. -/
theorem fourth_plateau_low {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 24 ≤ n) (hl : n / 5 ≤ N) (hu : 30 * N ≤ 7 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 18 * (Ioc (n / 6) (n / 5) \ A).card ≤ n) :
    A.card ≤ n / 30 + 6 := by
  let H := (Ioc (n / 6) (n / 5) \ A).card
  let B := 5 * (5 * (H + 5) + 2)
  let M := min N (n / 5 + B)
  have hm : n / 5 ≤ M ∧ M ≤ n / 5 + B := by unfold M; omega
  have hsub : A ⊆ Icc 1 M := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hA hx)
    have he : x ≤ B ∨ (n / 6 < x + B ∧ x ≤ n / 5 + B) :=
      fourth_plateau_edges hd hn hu ha hh x hx hxN
    exact mem_Icc.mpr ⟨hx1, by unfold M; omega⟩
  have hholes : (Ioc (n / 6) M \ A).card ≤ H + B := by
    have hs : Ioc (n / 6) M \ A ⊆ (Ioc (n / 6) (n / 5) \ A) ∪ Ioc (n / 5) M := by
      intro x hx
      simp only [mem_union, mem_sdiff, mem_Ioc] at hx ⊢
      grind
    have h := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at h
    unfold H
    omega
  let b := M - n / 5
  have ht : A.card + b ≤ M - (n / 6 - (5 + 1) / 2) + (5 - 2) := by
    apply band_upper_of_top (k := 5) (z := 0) (by decide) (by omega) (by omega)
      (by omega) hsub ha rfl rfl
    · unfold b
      unfold B H at *
      omega
    intro E hEA hE v hBv T hTA hT h hh' htop
    rw [zero_add] at hE hBv htop
    exact band_plateau_top_card_le (k := 5) (by decide) (by unfold b; omega)
      ha hEA hE hBv hTA hT hh' htop
  unfold b at ht
  omega

end Erdos361.Reciprocal
