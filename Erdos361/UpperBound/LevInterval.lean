module

public import Erdos361.Reciprocal.Lev
import OpenMathAgents.Lev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lev's interval in repeated sumsets -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

/-- Before Lev's growth bound saturates, the sizes grow by the triangular increments
`j * m + 1`. -/
private theorem two_mul_card_ge_of_le_threshold {c : ℕ → ℕ} {L m κ : ℕ}
    (hzero : c 0 = 1) (hsmall : κ * m < L)
    (hgrowth : ∀ j, c j + min L ((j + 1) * m + 1) ≤ c (j + 1))
    (j : ℕ) (hj : j ≤ κ) : 2 + j * ((j + 1) * m + 2) ≤ 2 * c j := by
  induction j with
  | zero => simp [hzero]
  | succ j ih =>
    have hstep := hgrowth j
    have hjm := Nat.mul_le_mul_right m hj
    rw [min_eq_right (by omega)] at hstep
    have hind := ih (by omega)
    have hsum : (j + 1) * ((j + 1 + 1) * m + 2) =
        j * ((j + 1) * m + 2) + 2 * ((j + 1) * m + 1) := by ring
    rw [hsum]
    omega

/-- After Lev's growth bound saturates at `κ`, every step adds `L`. -/
private theorem card_add_mul_le_of_threshold_le {c : ℕ → ℕ} {L m κ : ℕ}
    (hlarge : L ≤ (κ + 1) * m)
    (hgrowth : ∀ j, c j + min L ((j + 1) * m + 1) ≤ c (j + 1))
    (j : ℕ) (hj : κ ≤ j) : c κ + (j - κ) * L ≤ c j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hstep := hgrowth j
    have hjm := Nat.mul_le_mul_right m (show κ + 1 ≤ j + 1 by omega)
    rw [min_eq_left (by omega)] at hstep
    rw [show j + 1 - κ = (j - κ) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega

/-- **Lev's Theorem 2** (V. F. Lev, *Consecutive integers in high-multiplicity sumsets*,
arXiv:0806.4580, Theorem 2). A normalized set `A ⊆ [0, L]` with `0, L ∈ A` and gcd `1` has every
`t ∈ [γ, hL - γ]` as a sum of `h ≥ 2κ` elements of `A`. Here `κ` is Lev's
`⌊(l - 1) / (n - 2)⌋` and `γ = κ (2L - 2 - (κ + 1) (|A| - 2))` is the lower endpoint of Lev's
interval, with Lev's `l`, `n` and `k` written `L`, `|A|` and `h`. -/
theorem lev_thm2 {A : Finset ℕ} {L h κ t : ℕ}
    (hzero : 0 ∈ A) (htop : L ∈ A) (hbounded : A ⊆ Finset.Icc 0 L)
    (hgcd : A.gcd id = 1) (hcard : 3 ≤ A.card)
    (hκ : κ = (L - 1) / (A.card - 2)) (hh : 2 * κ ≤ h)
    (hlower : κ * (2 * L - 2 - (κ + 1) * (A.card - 2)) ≤ t)
    (hupper : t + κ * (2 * L - 2 - (κ + 1) * (A.card - 2)) ≤ h * L) :
    Reciprocal.HasRepeatedSum A h t := by
  set m := A.card - 2 with hm_def
  have hm : 0 < m := by omega
  have hcardL : A.card ≤ L + 1 := by simpa using Finset.card_le_card hbounded
  have hκsmall : κ * m < L := by
    have := Nat.div_mul_le_self (L - 1) m
    rw [← hκ] at this
    omega
  have hκlarge : L ≤ (κ + 1) * m := by
    have := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self ((L - 1) / m))
    rw [← hκ, Nat.succ_eq_add_one] at this
    omega
  have hgrowth := Reciprocal.lev_growth hzero htop hbounded hgcd hcard
  have hfirst := two_mul_card_ge_of_le_threshold
    (c := fun j => (Reciprocal.repeatedSumset A j).card) (by simp) hκsmall hgrowth κ le_rfl
  have hsecond := card_add_mul_le_of_threshold_le
    (c := fun j => (Reciprocal.repeatedSumset A j).card) hκlarge hgrowth (h - κ) (by omega)
  set c1 := (Reciprocal.repeatedSumset A κ).card
  set c2 := (Reciprocal.repeatedSumset A (h - κ)).card
  -- Name the products so that `omega` sees linear facts.
  set P := κ * ((κ + 1) * m) with hP
  set Q := κ * L with hQ
  set R := h * L with hR
  have hPκ : κ * ((κ + 1) * m + 2) = P + 2 * κ := by rw [hP]; ring
  have hγ : κ * (2 * L - 2 - (κ + 1) * m) = 2 * Q - 2 * κ - P := by
    rw [Nat.mul_sub, Nat.mul_sub, hQ, hP]
    ring_nf
  have hQP : Q ≤ P := Nat.mul_le_mul_left κ hκlarge
  have h2QR : 2 * Q ≤ R := by
    have := Nat.mul_le_mul_right L hh
    rw [hR, hQ]
    linarith
  have hsub1 : (h - κ - κ) * L = R - 2 * Q := by
    rw [show h - κ - κ = h - 2 * κ by omega, Nat.sub_mul, hR, hQ]
    ring_nf
  have hsub2 : (h - κ) * L = R - Q := by
    rw [Nat.sub_mul, hR, hQ]
  rw [hsub1] at hsecond
  rw [hPκ] at hfirst
  rw [hγ] at hlower hupper
  have hsplit : h • A = Reciprocal.repeatedSumset A κ + Reciprocal.repeatedSumset A (h - κ) := by
    rw [Reciprocal.repeatedSumset, Reciprocal.repeatedSumset, ← add_nsmul,
      Nat.add_sub_cancel' (by omega)]
  have hmax : max (κ * L) ((h - κ) * L) + 2 ≤ c1 + c2 := by
    rw [max_eq_right (Nat.mul_le_mul_right L (by omega)), hsub2]
    omega
  have hmem := OpenMathAgents.lev_lemma1 (Reciprocal.repeatedSumset_subset_Icc hbounded κ)
    (Reciprocal.repeatedSumset_subset_Icc hbounded (h - κ)) hmax t
    (Finset.mem_Icc.mpr ⟨by rw [← hQ, hsub2]; omega, by omega⟩)
  rw [← hsplit] at hmem
  exact Reciprocal.mem_repeatedSumset.mp hmem

end Erdos361
