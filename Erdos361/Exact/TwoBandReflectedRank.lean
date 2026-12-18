module

public import Erdos361.Exact.TwoBandReflectedDefs
import Erdos361.Exact.TenHighLeftRank
import Erdos361.Exact.TenRank
import Erdos361.Exact.TenSplit

/-!
# Rank bounds for three bands below the midpoint

The lower sides use the partitions 2+3+3 and 1+1+3+3 of eight.
When the midpoint is selected it also rules out two partitions of
four. The upper sides use 1+3+3 and 2+2+3 with the same low terms.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A S : Finset ℕ} {U V t r D p : ℕ}

/-- For a selected midpoint, terms strictly below it cannot sum to it. -/
private theorem two_band_no_half {h : ℕ} (ha : Avoids A (7 * V))
    (hh : 2 * h = 7 * V) (hm : h ∈ A) (hs : S ⊆ A) (hl : ∀ x ∈ S, x ≤ h - 1)
    (hpos : 0 < h) (he : (∑ x ∈ S, x) = h) : False := by
  have hx : h ∉ S := fun h => by have := hl _ h; omega
  apply ha (insert h S) (mem_powerset.mpr (insert_subset hm hs))
  rw [sum_insert hx, he]
  omega

theorem two_band_left_rank (hn : 7 * V = 8 * U + 4 * r) (hr : r ≤ 1)
    (hw : U + t = V) (ha : Avoids A (7 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hl : ∀ j ∈ Icc 1 2, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D)
    (h₃ : t / 2 ≤ (tenRoundHighLo A U t (10 * D) 3).card + 20 * D) :
    tenRoundHighA A U t D 2 + 2 * tenRoundHighA A U t (10 * D) 3 + 4 * r ≤ 3 ∧
    2 * tenRoundHighA A U t D 1 + 2 * tenRoundHighA A U t (10 * D) 3 + 4 * r ≤ 5 ∧
    (r = 0 → 7 * V / 2 ∈ A →
      tenRoundHighA A U t D 1 + tenRoundHighA A U t (10 * D) 3 ≤ 1 ∧
      tenRoundHighA A U t D 2 ≤ 1) := by
  have hX : tenRoundHighLo A U t D 1 ⊆ A ∩ Icc (1 * U - D) (1 * U + t / 2) := Subset.rfl
  have hY : tenRoundHighLo A U t D 2 ⊆ A ∩ Icc (2 * U - D) (2 * U + t / 2) := Subset.rfl
  have hZ : tenRoundHighLo A U t (10 * D) 3 ⊆ A ∩ Icc (3 * U - 10 * D) (3 * U + t / 2) :=
    Subset.rfl
  have hx := hl 1 (by decide)
  have hy := hl 2 (by decide)
  have cx := card_le_card (hX.trans inter_subset_right)
  have cy := card_le_card (hY.trans inter_subset_right)
  have cz := card_le_card (hZ.trans inter_subset_right)
  rw [Nat.card_Icc] at cx cy cz
  have hz : (∅ : Finset ℕ) ⊆ A ∩ Icc (4 * U) (4 * U) := empty_subset _
  unfold tenRoundHighA
  refine ⟨?_, ?_, ?_⟩
  · have := ten_high_left_rank (i := 1) (j := 2) (k := 0) ha hY hZ hz
      (by omega) (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      (by decide) (by omega)
    omega
  · have := ten_high_left_rank (i := 2) (j := 2) (k := 0) ha hX hZ hz
      (by omega) (by omega) (by omega) (by decide) (by decide) (by omega) (by omega)
      (by decide) (by omega)
    omega
  · intro hr₀ hm
    constructor
    · by_contra! h
      obtain ⟨S, hs, hl, he⟩ := ten_high_left_pair (s := 7 * V / 2) (M := 7 * V / 2 - 1)
        hX hZ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact two_band_no_half ha (by omega) hm hs hl (by omega) he
    · by_contra! h
      obtain ⟨S, hs, hl, he⟩ := ten_high_left_double (s := 7 * V / 2) (M := 7 * V / 2 - 1)
        hY (by omega) (by omega) (by omega) (by omega) (by omega)
      exact two_band_no_half ha (by omega) hm hs hl (by omega) he

/-- Reserve the same low sum in the two upper partitions. -/
theorem two_band_right_rank (hn : 7 * V = 8 * U + 4 * r) (hr : r ≤ 1)
    (hw : U + t = V) (ha : Avoids A (7 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hh : ∀ j ∈ Icc 1 2, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D)
    (h₃ : 3 * t ≤ (tenRoundHighHi A U V t (10 * D) 3).card + t / 2 + 20 * D) :
    tenRoundHighB A U V t D 1 + 2 * tenRoundHighB A U V t (10 * D) 3 + p ≤ 0 ∧
      2 * tenRoundHighB A U V t D 2 + tenRoundHighB A U V t (10 * D) 3 + p ≤ 0 := by
  have hX : tenRoundHighHi A U V t D 1 ⊆ Ioc (1 * U + t / 2) (1 * V + D) := inter_subset_right
  have hY : tenRoundHighHi A U V t D 2 ⊆ Ioc (2 * U + t / 2) (2 * V + D) := inter_subset_right
  have hZ : tenRoundHighHi A U V t (10 * D) 3 ⊆ Ioc (3 * U + t / 2) (3 * V + 10 * D) :=
    inter_subset_right
  have hx := hh 1 (by decide)
  have hy := hh 2 (by decide)
  have hsmall (x : ℕ) (h : x ∈ S) := (mem_Icc.mp (mem_inter.mp (hs h)).2).2
  have hno {P Q R : Finset ℕ} (h₁ : P ⊆ tenRoundHighHi A U V t D 1)
      (h₂ : Q ⊆ tenRoundHighHi A U V t D 2) (h₃ : R ⊆ tenRoundHighHi A U V t (10 * D) 3) :
      (∑ x ∈ S, x) + (∑ x ∈ P, x) + (∑ x ∈ Q, x) + (∑ x ∈ R, x) ≠ 7 * V := by
    have h₁' (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (hX (h₁ h))
    have h₂' (x : ℕ) (h : x ∈ Q) := mem_Ioc.mp (hY (h₂ h))
    have h₃' (x : ℕ) (h : x ∈ R) := mem_Ioc.mp (hZ (h₃ h))
    exact ten_no_sum ha (hs.trans inter_subset_left) (h₁.trans inter_subset_left)
      (h₂.trans inter_subset_left) (h₃.trans inter_subset_left)
      (fun x m y l => by have := hsmall x m; have := h₁' y l; omega)
      (fun x m y l => by have := hsmall x m; have := h₂' y l; omega)
      (fun x m y l => by have := hsmall x m; have := h₃' y l; omega)
      (fun x m y l => by have := h₁' x m; have := h₂' y l; omega)
      (fun x m y l => by have := h₁' x m; have := h₃' y l; omega)
      (fun x m y l => by have := h₂' x m; have := h₃' y l; omega)
  unfold tenRoundHighB
  constructor
  · by_contra! h
    obtain ⟨P, hp', R, hr', T, ht', _, _, _, heq⟩ :=
      ten_rank_high (i := 1) (j := 2) (k := 0) (s := 7 * V - p) hX hZ
        (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) (by omega)
        (by decide) (by omega) (by omega)
    rw [subset_empty.mp ht', sum_empty] at heq
    have hbad := hno hp' (empty_subset _) hr'
    rw [sum_empty] at hbad
    omega
  · by_contra! h
    obtain ⟨Q, hq, R, hr', T, ht', _, _, _, heq⟩ :=
      ten_rank_high (i := 2) (j := 1) (k := 0) (s := 7 * V - p) hY hZ
        (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) (by omega)
        (by decide) (by omega) (by omega)
    rw [subset_empty.mp ht', sum_empty] at heq
    have hbad := hno (empty_subset _) hq hr'
    rw [sum_empty] at hbad
    omega

end Erdos361.Reciprocal
