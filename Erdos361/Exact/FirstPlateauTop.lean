module

public import Erdos361.Reciprocal.Definitions
import all Erdos361.Exact.BandCountTop
import Erdos361.Exact.Prefix
import Mathlib.Tactic.Linarith

/-! # Empty pairs near the midpoint at order four -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- A prefix of the small terms and two terms above W forbid every
site near the midpoint up to the excess in the count. -/
private theorem first_plateau_forbidden {n B W V r : ℕ} {A E T : Finset ℕ}
    (ha : Avoids A n) (hd : 60 ∣ n) (hn : 10 ^ 12 ≤ n)
    (hb : 1000000 * B ≤ n) (hw : W = 9 * n / 40) (hv : V = n / 4 + B)
    (hEA : E ⊆ A) (hE : E ⊆ Icc 1 B) (hTA : T ⊆ A) (hT : T ⊆ Ioc W V)
    (hr : E.card + T.card = n / 4 - W + r) :
    ∀ y : ℕ, n / 2 < y + r → y < n / 2 + r → y ∉ A := by
  have he := card_le_card hE
  have ht := card_le_card hT
  rw [Nat.card_Icc] at he
  rw [Nat.card_Ioc] at ht
  obtain ⟨S, hS, hlo, hhi⟩ : ∃ S ⊆ E, 2 * E.card ≤ (∑ x ∈ S, x) + 1 ∧
      (∑ x ∈ S, x) ≤ 2 * E.card + B := by
    by_cases h : E.card = 0
    · exact ⟨∅, empty_subset _, by simp [h], by simp⟩
    obtain ⟨S, hs, hl, hu⟩ := exists_prefix_sum (z := 0) (L := 0) hE (by decide) (by omega)
    exact ⟨S, hs, by omega, by omega⟩
  intro y hy hy' hyA
  have hav : Avoids (A ∩ Icc 1 V) (n - y) := by
    intro R hR hs
    have hyR : y ∉ R := by
      intro h
      have := (mem_Icc.mp (mem_inter.mp (mem_powerset.mp hR h)).2).2
      omega
    apply ha (insert y R) (mem_powerset.mpr (insert_subset hyA
      ((mem_powerset.mp hR).trans inter_subset_left)))
    rw [sum_insert hyR, hs]
    omega
  have hsub : S ⊆ A ∩ Icc 1 V := by
    intro x hx
    have := mem_Icc.mp (hE (hS hx))
    exact mem_inter.mpr ⟨hEA (hS hx), mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsub' : T ⊆ A ∩ Icc 1 V := by
    intro x hx
    have := mem_Ioc.mp (hT hx)
    exact mem_inter.mpr ⟨hTA hx, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  apply band_reflection (k := 2) (s := 2 * V + 2 + (∑ x ∈ S, x) - (n - y))
    (by decide) hav hsub _ hsub' hT rfl (by omega) (by omega) (by omega)
  intro x hx
  have := mem_Icc.mp (hE (hS hx))
  omega

theorem first_plateau_top {n B : ℕ} {A : Finset ℕ}
    (ha : Avoids A n) (hd : 60 ∣ n) (hn : 10 ^ 12 ≤ n)
    (hb : 1000000 * B ≤ n) :
    (A ∩ Icc 1 B).card + (A ∩ Ioc (9 * n / 40) (n / 4 + B)).card ≤
      n / 4 - 9 * n / 40 +
        ((Ioc (9 * n / 20) (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let E := A ∩ Icc 1 B
  let T := A ∩ Ioc (9 * n / 40) (n / 4 + B)
  let r := E.card + T.card - (n / 4 - 9 * n / 40)
  change E.card + T.card ≤ _
  by_cases hp : 0 < r
  · have he := card_le_card (show E ⊆ Icc 1 B from inter_subset_right)
    have ht := card_le_card (show T ⊆ Ioc (9 * n / 40) (n / 4 + B) from inter_subset_right)
    rw [Nat.card_Icc] at he
    rw [Nat.card_Ioc] at ht
    have hr : E.card + T.card = n / 4 - 9 * n / 40 + r := by unfold r at *; omega
    have hf := first_plateau_forbidden (E := E) (T := T) ha hd hn hb rfl rfl
      inter_subset_left inter_subset_right inter_subset_left inter_subset_right hr
    have hsub : Ioc (n / 2 - r) (n / 2) ⊆
        (Ioc (9 * n / 20) (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
      intro y hy
      have := mem_Ioc.mp hy
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hf _ (by omega) (by omega),
        hf _ (by omega) (by omega)⟩
    have h := card_le_card hsub
    rw [Nat.card_Ioc] at h
    omega
  · unfold r at hp
    omega

end Erdos361.Reciprocal
