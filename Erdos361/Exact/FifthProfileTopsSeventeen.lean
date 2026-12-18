module

public import Erdos361.Exact.FifthProfileData
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The mixed rank comparison at order seventeen -/

@[expose] public section

open Filter Finset
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

private theorem four_levels {μ : ZMod 17 → ℝ} (hμ : ∀ r, μ r ≤ 4 / 21)
    {x y : ℝ} (hx : 1 / 16 ≤ x) (hx' : x ≤ 1 / 8) (hy : 1 / 8 ≤ y)
    (hy' : y ≤ 4 / 21) (hxy : 13 / 56 < x + y)
    (h1 : (univ.filter fun r => 4 / 21 - x < μ r).card ≤ 1)
    (h2 : (univ.filter fun r => 4 / 21 - 1 / 8 < μ r).card ≤ 2)
    (h3 : (univ.filter fun r => 4 / 21 - y < μ r).card ≤ 3)
    (h4 : (univ.filter fun r => 0 < μ r).card ≤ 4) :
    ∑ r, μ r < 17 * (1 / 42) := by
  have hc (t w : ℝ) (m : ℕ) (hw : 0 ≤ w) (hm : (univ.filter fun r => t < μ r).card ≤ m) :
      (∑ r, if t < μ r then w else 0) ≤ m * w := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hw
  have hp (r : ZMod 17) : μ r ≤ (if 4 / 21 - x < μ r then x else 0) +
      (if 4 / 21 - 1 / 8 < μ r then 1 / 8 - x else 0) +
      (if 4 / 21 - y < μ r then y - 1 / 8 else 0) +
      (if 0 < μ r then 4 / 21 - y else 0) := by
    split_ifs <;> linarith [hμ r]
  have hu := sum_le_sum (s := univ) fun r _ => hp r
  simp only [sum_add_distrib] at hu
  have hu₁ := hc _ x _ (by linarith) h1
  have hu₂ := hc _ (1 / 8 - x) _ (by linarith) h2
  have hu₃ := hc _ (y - 1 / 8) _ (by linarith) h3
  have hu₄ := hc _ (4 / 21 - y) _ (by linarith) h4
  push_cast at hu₁ hu₂ hu₃ hu₄
  linarith only [hu, hu₁, hu₂, hu₃, hu₄, hxy]

/-- Five copies of the four cheapest labels and one copy of the
two cheapest cover the target. This sharpens the pure arity bounds. -/
theorem fifth_profile_tops_seventeen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {b : ZMod 17} {μ lam : ZMod 17 → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S (4 / 21) 17 μ lam)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 17) = b) (htail : LabelTail U S 17 0 0)
    (hμ : ∀ r, μ r ≤ 4 / 21)
    (h1 : (univ.filter fun r => 4 / 21 - 1 / 16 < μ r).card ≤ 1)
    (h2 : (univ.filter fun r => 4 / 21 - 1 / 8 < μ r).card ≤ 2)
    (h3 : (univ.filter fun r => 4 / 21 - 1 / 6 < μ r).card ≤ 3)
    (h4 : (univ.filter fun r => 0 < μ r).card ≤ 4) :
    ∑ r, μ r < 17 * (1 / 42) := by
  let A := univ.filter fun r => 4 / 21 - 1 / 14 < μ r
  let B := univ.filter fun r => 4 / 21 - 13 / 70 < μ r
  by_cases hA : A.card ≤ 1
  · exact four_levels hμ (x := 1 / 14) (y := 1 / 6) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA h2 h3 h4
  by_cases hB : B.card ≤ 3
  · exact four_levels hμ (x := 1 / 16) (y := 13 / 70) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h1 h2 hB h4
  let X : Fin (1 + 5) → Finset (ZMod 17) := Fin.append (fun _ : Fin 1 => A) (fun _ : Fin 5 => B)
  let T : Fin (1 + 5) → ℝ := Fin.append (fun _ : Fin 1 => (1 / 14 : ℝ)) (fun _ : Fin 5 => (13 / 70 : ℝ))
  have hpos (i : Fin (1 + 5)) : (X i).Nonempty := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [X] using card_pos.mp (show 0 < A.card by omega)
    · simpa [X] using card_pos.mp (show 0 < B.card by omega)
  have hsum : ∑ i, (X i).card = A.card + 5 * B.card := by
    rw [Fin.sum_univ_add]
    simp [X]
  have htot : ∑ i, T i = 1 := by
    rw [Fin.sum_univ_add]
    norm_num [T, nsmul_eq_mul]
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hcd := Shared.cauchyDavenportMulti 17 (1 + 5) X (by decide) hpos
  have hfull : sumFinset X = univ := by
    apply Finset.eq_univ_of_card
    have htop := Finset.card_le_univ (sumFinset X)
    rw [ZMod.card] at htop ⊢
    omega
  obtain ⟨r, hr, heq⟩ := (mem_sumFinset_iff X b).mp (by simp [hfull])
  have hcost (i : Fin (1 + 5)) : 4 / 21 - T i < μ (r i) ∧ 0 < μ (r i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h := hr (Fin.castAdd 5 j)
      simp [X, A] at h
      exact ⟨by simpa [T] using h, by linarith⟩
    · have h := hr (Fin.natAdd 1 j)
      simp [X, B] at h
      exact ⟨by simpa [T] using h, by linarith⟩
  have hrow := labelTailRow hP hL (by norm_num) (by decide) hb r (fun i => (hcost i).2)
    (show (0 : ℝ) ≤ 0 from le_rfl) (by rw [heq, sub_self]; exact htail)
  have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ => (hcost i).1
  rw [sum_sub_distrib, htot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  linarith only [hrow, hlt]

end Erdos361.Reciprocal
