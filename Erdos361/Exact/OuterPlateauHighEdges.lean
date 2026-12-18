module

public import Erdos361.Exact.BandHighMiddleChain

/-!
# Separating empty pairs at the two boundaries of the plateau

Write U = m D and V = U + D. Sites forced by a term near U stay
close to multiples of U. Those forced by a term near V lie at
least D away from both adjacent multiples of U.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The lower boundary only uses pairs close to a multiple of U. -/
private theorem outer_plateau_left_mod {m n U D t d x : ℕ}
    (hn : n = (m + 1) * U) (hu : U = m * D) (hm : 7 ≤ m)
    (ht : t + d = U) (hd : (m + 1) * d < D)
    (hh : x ≤ n / 2) (hr : x % t ≤ (m + 1) * d) :
    ¬ (D ≤ x % U ∧ x % U + D ≤ U) := by
  have hD := Nat.mul_le_mul_right D hm
  have hU : U ≤ n := hn ▸ Nat.le_mul_of_pos_left U (Nat.succ_pos _)
  have hmul : (m + 1) * t + (m + 1) * d = n := by
    rw [← Nat.mul_add, ht, hn]
  let q := x / t
  have hq : q ≤ m := by
    by_contra! h
    have h₁ : (m + 1) * t ≤ q * t := Nat.mul_le_mul_right t h
    have h₂ : q * t ≤ x := Nat.div_mul_le_self _ _
    omega
  have hqd := (Nat.mul_le_mul_right d (Nat.le_succ_of_le hq)).trans_lt hd
  have hx : x + q * d = x % t + q * U := by
    rw [← ht, Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div' x t]
  have hx' : x % U + x / U * U = x := Nat.mod_add_div' _ _
  rintro ⟨hl, hr'⟩
  rcases le_or_gt q (x / U) with h | h
  · have := Nat.mul_le_mul_right U h
    omega
  · have := Nat.mul_le_mul_right U h
    rw [Nat.succ_mul] at this
    omega

/-- At the upper edge the chain advances by V plus a small error.
The last possible site lies below the midpoint. -/
theorem outer_plateau_right_mod {m n U V D t b x : ℕ}
    (hn : n = m * V) (hu : U = m * D) (hv : V = U + D) (hm : 7 ≤ m)
    (ht : t = V + b) (hb : m * b < D)
    (hl : V < x) (hh : x ≤ n / 2) (hr : t ≤ x % t + m * b) :
    D ≤ x % U ∧ x % U + D ≤ U := by
  have hV := Nat.mul_le_mul_right V hm
  have hb' := Nat.le_mul_of_pos_left b (show 0 < m by omega)
  have htpos : 0 < t := by omega
  let q := x / t + 1
  have hx : x + t = x % t + q * t := by
    unfold q
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.mod_add_div' x t]
  have hq : q + 2 ≤ m := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right V h.le
    have h₂ := Nat.mul_le_mul_left q (show V ≤ t by omega)
    rw [Nat.add_mul] at h₁
    omega
  have hqD := Nat.mul_le_mul_right D hq
  rw [Nat.add_mul] at hqD
  have hqb := (Nat.mul_le_mul_right b (show q ≤ m by omega)).trans_lt hb
  have heq : x + t = x % t + (q * U + q * D + q * b) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← hv, ← ht]
    exact hx
  have hmod := Nat.mod_lt x htpos
  have hlo : q * U + D ≤ x := by
    rcases le_or_gt q 1 with h | h
    · have := Nat.mul_le_mul_right U h
      omega
    · have := Nat.mul_le_mul_right D h
      omega
  have hhi : x + D ≤ q * U + U := by omega
  have he : x % U = x - q * U := by
    calc
      _ = (x - q * U + q * U) % U := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Starting at the chosen lower edge, two offset chains either
find a missing prefix term or force a missing complementary pair. -/
theorem outer_plateau_high_left {A : Finset ℕ} {m n N U D t d W : ℕ}
    (hm : 7 ≤ m) (hn : n = (m + 1) * U) (hu : U = m * D)
    (heven : n = 2 * (n / 2)) (ht : t + d = U)
    (hd : (m + 1) * d < D) (hW : t + (m + 1) * d ≤ W)
    (hN : N ≤ 2 * t) (ha : Avoids A n) (htA : t ∈ A) :
    d ≤ (Icc t W \ A).card +
      ((Ioc N (n / 2)).filter fun y =>
        ¬ (D ≤ y % U ∧ y % U + D ≤ U) ∧ y ∉ A ∧ n - y ∉ A).card := by
  let L := (Ioc N (n / 2)).filter fun y =>
    ¬ (D ≤ y % U ∧ y % U + D ≤ U) ∧ y ∉ A ∧ n - y ∉ A
  let p := (m + 1) * d
  let f (x : ℕ) := min (x % t) (p - x % t)
  have hwidth : p < t := by
    have := Nat.mul_le_mul_right D hm
    have : d ≤ (m + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos m)
    unfold p
    omega
  have hstep : 8 * d ≤ p := Nat.mul_le_mul_right d (by omega : 8 ≤ m + 1)
  have hsum : 2 * t + (m - 1) * t + p = n := by
    rw [← Nat.add_mul, show 2 + (m - 1) = m + 1 by omega]
    unfold p
    rw [← Nat.mul_add, ht, hn]
  have hsub : Icc 1 d ⊆ ((Icc t W \ A) ∪ L).image f := by
    intro i hi
    obtain ⟨hi, hid⟩ := mem_Icc.mp hi
    have hmod : (t + i) % t = i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmod' : (t + (p - i)) % t = p - i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hf (x : ℕ) (hx : x % t = i ∨ x % t = p - i) : f x = i := by
      unfold f
      omega
    change t + p ≤ W at hW
    apply mem_image.mpr
    by_cases hy : t + i ∈ A
    · by_cases hz : t + (p - i) ∈ A
      · obtain ⟨x, hxlo, hxhi, hx, hx', hr⟩ :=
          band_high_middle_chain (l := m - 1) ha heven htA hy hz (by omega)
            (by omega) (by omega) (by omega)
        rw [hmod, hmod'] at hr
        have hcut := outer_plateau_left_mod hn hu hm ht hd hxhi.le
          (show x % t ≤ p by omega)
        exact ⟨x, mem_union_right _ (mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨by omega, hxhi.le⟩, hcut, hx, hx'⟩), hf x hr⟩
      · exact ⟨t + (p - i), mem_union_left _
          (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hz⟩), hf _ (Or.inr hmod')⟩
    · exact ⟨t + i, mem_union_left _
        (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hy⟩), hf _ (Or.inl hmod)⟩
  have hcount := ((card_le_card hsub).trans card_image_le).trans
    (card_union_le (Icc t W \ A) L)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcount

end Erdos361.Reciprocal
