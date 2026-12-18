module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.UpperBound.Outer.LowBands.Band5PhaseMass
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Pairs of lifts at the fifth join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {d e : ℕ} [NeZero d] [NeZero e]
    {μ z : ZMod d → ℝ} {ν w : ZMod e → ℝ}

private theorem lift_card (hed : e ∣ d) (i : ZMod e) :
    (((Finset.univ : Finset (ZMod d)).filter fun x => ZMod.cast x = i).card : ℝ) =
      (d : ℝ) / e := by
  classical
  let F (j : ZMod e) := (Finset.univ : Finset (ZMod d)).filter fun x => ZMod.cast x = j
  have heq (j : ZMod e) : (F j).card = (F i).card := by
    obtain ⟨u, hu⟩ : ∃ u : ZMod d, (ZMod.cast u : ZMod e) = i - j :=
      ZMod.castHom_surjective hed (i - j)
    apply Finset.card_bij (fun x _ => x + u)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ZMod.cast_add hed, (Finset.mem_filter.mp hx).2, hu]; abel⟩
    · intro x _ y _ h
      exact add_right_cancel h
    · intro y hy
      refine ⟨y - u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel _ _⟩
      rw [ZMod.cast_sub hed, (Finset.mem_filter.mp hy).2, hu]
      abel
  have hc : d = e * (F i).card := by
    calc
      d = (Finset.univ : Finset (ZMod d)).card := by rw [Finset.card_univ, ZMod.card]
      _ = ∑ j, (F j).card := Finset.card_eq_sum_card_fiberwise
        (f := (ZMod.cast : ZMod d → ZMod e)) (by simp)
      _ = e * (F i).card := by
        rw [Finset.sum_congr rfl (fun j _ => heq j), Finset.sum_const, Finset.card_univ,
          ZMod.card, smul_eq_mul]
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne e)), mul_comm]
  exact_mod_cast hc.symm

/-- A lift at least as heavy as the mean exists over each coarse label. -/
theorem fifth_profile_lift_max (hed : e ∣ d) (hL : LabelProfile U S (4 / 21) d μ z)
    (hK : LabelProfile U S (4 / 21) e ν w) (i : ZMod e) :
    ∃ x : ZMod d, ZMod.cast x = i ∧ ν i ≤ μ x := by
  classical
  let F := (Finset.univ : Finset (ZMod d)).filter fun x => ZMod.cast x = i
  obtain ⟨u, hu⟩ : ∃ u : ZMod d, (ZMod.cast u : ZMod e) = i := ZMod.castHom_surjective hed i
  by_contra! h
  have hlt : ∑ x ∈ F, μ x < ∑ _x ∈ F, ν i :=
    Finset.sum_lt_sum_of_nonempty ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      fun x hx => h x (Finset.mem_filter.mp hx).2
  rw [Finset.sum_const, nsmul_eq_mul, show (F.card : ℝ) = d / (e : ℝ) from lift_card hed i,
    band5_sum_labelMass_cast hed hL hK] at hlt
  exact lt_irrefl _ hlt

/-- Reflect the lifts about a prescribed sum. At equality a fixed point of
the reflection rules out pairing all nonzero masses with empty labels. -/
theorem fifth_profile_lift_pair (hed : e ∣ d) (hL : LabelProfile U S (4 / 21) d μ z)
    (hK : LabelProfile U S (4 / 21) e ν w) {i : ZMod e} {q : ZMod d}
    (hq : ZMod.cast q = i + i)
    (hmax : ∀ x : ZMod d, ZMod.cast x = i → μ x ≤ 2 / 21)
    (hmean : 1 / 21 ≤ ν i)
    (hfix : 1 / 21 < ν i ∨ ∃ t : ZMod d, ZMod.cast t = i ∧ t + t = q) :
    ∃ x y : ZMod d, x + y = q ∧ 0 < μ x ∧ 0 < μ y ∧ 2 / 21 ≤ μ x + μ y := by
  classical
  let F := (Finset.univ : Finset (ZMod d)).filter fun x => ZMod.cast x = i
  have hmem {x : ZMod d} (hx : x ∈ F) : q - x ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [ZMod.cast_sub hed, hq, (Finset.mem_filter.mp hx).2, add_sub_cancel_right]⟩
  have heq : ∑ x ∈ F, μ (q - x) = ∑ x ∈ F, μ x := by
    apply Finset.sum_bij (fun x _ => q - x)
    · exact fun _ hx => hmem hx
    · exact fun _ _ _ _ h => sub_right_injective h
    · exact fun y hy => ⟨q - y, hmem hy, sub_sub_cancel _ _⟩
    · exact fun _ _ => rfl
  by_contra! h
  have hle (x : ZMod d) (hx : x ∈ F) : μ x + μ (q - x) ≤ 2 / 21 := by
    by_contra! hgt
    have hx₁ := hmax x (Finset.mem_filter.mp hx).2
    have hx₂ := hmax (q - x) (Finset.mem_filter.mp (hmem hx)).2
    exact (h x (q - x) (add_sub_cancel _ _) (by linarith) (by linarith)).not_ge hgt.le
  have hlo : ∑ _x ∈ F, (2 / 21 : ℝ) ≤ ∑ x ∈ F, (μ x + μ (q - x)) := by
    rw [Finset.sum_const, nsmul_eq_mul, show (F.card : ℝ) = d / (e : ℝ) from lift_card hed i,
      Finset.sum_add_distrib, heq, band5_sum_labelMass_cast hed hL hK]
    linarith [mul_le_mul_of_nonneg_left hmean (show 0 ≤ (d : ℝ) / e by positivity)]
  rcases hfix with hgt | ⟨t, ht, htq⟩
  · have hsum := Finset.sum_le_sum hle
    rw [Finset.sum_const, nsmul_eq_mul, show (F.card : ℝ) = d / (e : ℝ) from lift_card hed i,
      Finset.sum_add_distrib, heq, band5_sum_labelMass_cast hed hL hK] at hsum
    linarith [mul_lt_mul_of_pos_left hgt (show 0 < (d : ℝ) / e by
      exact div_pos (Nat.cast_pos.mpr (NeZero.pos d)) (Nat.cast_pos.mpr (NeZero.pos e)))]
  · apply hlo.not_gt
    refine Finset.sum_lt_sum hle ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, ?_⟩
    rw [← htq, add_sub_cancel_right]
    by_contra! ht'
    exact (h t t htq (by linarith) (by linarith)).not_ge ht'

end Erdos361.Reciprocal
