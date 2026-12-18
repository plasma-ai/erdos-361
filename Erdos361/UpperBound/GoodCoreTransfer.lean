module

public import Erdos361.UpperBound.Reflection
public import Erdos361.UpperBound.SeedReflectionUpper
public import Erdos361.Reciprocal.GoodCore
import Matijasevick361.GoodCore
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform transfer from distinct summands to repeated summands -/

@[expose] public section

namespace Erdos361

private theorem length_mul_le_sum (L : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, L ≤ x) :
    xs.length * L ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hxs x (List.mem_cons_self ..)
    have htail := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    rw [List.length_cons, Nat.succ_mul, List.sum_cons]
    omega

/-- The cost of permitting repetitions is bounded independently of the cutoff. -/
theorem intervalMaximumSize_le_repetitionMaximum_add_roth {E n h : ℕ} (hE : E ≤ n) (hh : 0 < h) :
    Reciprocal.intervalMaximumSize E n ≤ repetitionMaximum E n + n / h + h * rothNumberNat (n + 1) := by
  classical
  apply Reciprocal.intervalMaximumSize_le
  intro A hA havoid
  let G := Reciprocal.goodCore A h
  let B := G \ Finset.Icc 1 (n / h)
  have hGA : G ⊆ A := Finset.filter_subset ..
  have hBG : B ⊆ G := Finset.sdiff_subset
  have hBE : B ⊆ Finset.Icc 1 E := hBG.trans (hGA.trans hA)
  have hmiss : n ∉ AddSubmonoid.closure (B : Set ℕ) := by
    intro hn
    obtain ⟨xs, hmem, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure hn
    have hlow : ∀ x ∈ xs, n / h + 1 ≤ x := by
      intro x hx
      have hxB : x ∈ B := hmem x hx
      have hxpos := (Finset.mem_Icc.mp (hBE hxB)).1
      have hxnot := (Finset.mem_sdiff.mp hxB).2
      simp only [Finset.mem_Icc, hxpos, true_and] at hxnot
      omega
    have hlen : xs.length ≤ h := by
      by_contra! hlen
      have hprod := Nat.mul_le_mul_right (n / h + 1) (Nat.le_of_lt hlen)
      have hdiv := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self (n / h))
      rw [Nat.mul_comm (n / h + 1) h] at hdiv
      have hsize := length_mul_le_sum _ _ hlow
      omega
    obtain ⟨S, hSA, _, hsumS⟩ := Reciprocal.sum_eq_sum_of_goodCore hlen (fun x hx => hBG (hmem x hx))
    exact havoid S (Finset.mem_powerset.mpr hSA) (hsumS.trans hsum)
  have hBcard : B.card ≤ repetitionMaximum E n :=
    Finset.le_sup (s := ((Finset.Icc 1 E).powerset.filter
      (fun D : Finset ℕ => n ∉ AddSubmonoid.closure (D : Set ℕ)))) (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBE, hmiss⟩)
  have hAn : A ⊆ Finset.range (n + 1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp (hA hx)).2.trans hE))
  have hbad : (A \ G).card ≤ h * rothNumberNat (n + 1) := by
    exact_mod_cast Reciprocal.badCenters_card_le (h := h) hAn
  have hG := Finset.card_sdiff_add_card_eq_card hGA
  have htrim : G.card ≤ B.card + n / h := by
    simpa [B, Nat.card_Icc] using
      (Finset.card_le_card_sdiff_add_card (s := G) (t := Finset.Icc 1 (n / h)))
  omega

/-- The difference between the two extrema is sublinear uniformly in the cutoff. -/
theorem intervalMaximumSize_le_repetitionMaximum_eventually (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ E ≤ n,
      (Reciprocal.intervalMaximumSize E n : ℝ) ≤ (repetitionMaximum E n : ℝ) + ε * n := by
  obtain ⟨h, hh⟩ := exists_nat_gt (2 / ε)
  have hhpos : 0 < (h : ℝ) := (div_pos (by norm_num) hε).trans hh
  have hhn : 0 < h := by exact_mod_cast hhpos
  have hhε := (div_lt_iff₀ hε).mp hh
  have hratio : 1 / (h : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hhpos).mpr
    nlinarith
  obtain ⟨N, hN⟩ := Erdos361Asymptotics.roth_small_nat h ε hε
  refine ⟨max 1 N, by omega, ?_⟩
  intro n hn E hE
  have hroth := hN n ((le_max_right 1 N).trans hn)
  have htrim : ((n / h : ℕ) : ℝ) ≤ ε / 2 * n := by
    calc
      _ ≤ (n : ℝ) / h := Nat.cast_div_le
      _ = (1 / (h : ℝ)) * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg n)
  have hbound : (Reciprocal.intervalMaximumSize E n : ℝ) ≤
      (repetitionMaximum E n : ℝ) + ((n / h : ℕ) : ℝ) + (h : ℝ) * (rothNumberNat (n + 1) : ℝ) := by
    exact_mod_cast intervalMaximumSize_le_repetitionMaximum_add_roth hE hhn
  linarith


/-- Every set omitting the target with repetitions also omits it with distinct summands. -/
theorem repetitionMaximum_le_intervalMaximumSize (E n : ℕ) :
    repetitionMaximum E n ≤ Reciprocal.intervalMaximumSize E n := by
  classical
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, hmiss⟩ := Finset.mem_filter.mp hA
  exact Reciprocal.le_intervalMaximumSize (Finset.mem_powerset.mp hsub)
    (avoids_of_not_mem_closure hmiss)

/-- The normalized maxima differ by a quantity tending to zero uniformly for all endpoints. -/
theorem normalized_distinct_repetition_close (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ E ≤ n,
      |(Reciprocal.intervalMaximumSize E n : ℝ) / n - (repetitionMaximum E n : ℝ) / n| ≤ ε := by
  obtain ⟨N, hN, hbound⟩ := intervalMaximumSize_le_repetitionMaximum_eventually ε hε
  refine ⟨N, hN, ?_⟩
  intro n hn E hE
  have hpos : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hn
  have hlo : (repetitionMaximum E n : ℝ) ≤ Reciprocal.intervalMaximumSize E n := by
    exact_mod_cast repetitionMaximum_le_intervalMaximumSize E n
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlo) hpos.le)]
  exact (div_le_iff₀ hpos).mpr (by linarith [hbound n hn E hE])

/-- Uniform reflection relates the distinct-summand maxima at complementary real cutoffs. -/
theorem distinct_reflection_eventually (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ c : ℝ, 1 / 2 ≤ c → c < 1 →
      |(maximumSizeReal c n : ℝ) - maximumSizeReal (1 - c) n - (c - 1 / 2) * n| ≤ ε * n := by
  obtain ⟨N, hN, htransfer⟩ :=
    intervalMaximumSize_le_repetitionMaximum_eventually (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  refine ⟨max N K, hN.trans_le (le_max_left ..), ?_⟩
  intro n hn c hc hu
  have hnN : N ≤ n := (le_max_left ..).trans hn
  have hnK : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right N K).trans hn
  have hcost := (div_lt_iff₀ hε).mp (hK.trans_le hnK)
  have hlo := distinct_reflected_lower_of_transfer (hN.trans_le hnN) hc hu (htransfer n hnN)
  have hhi := seedReflection_upper c n hc hu.le
  apply abs_le.mpr
  constructor <;> nlinarith

end Erdos361
