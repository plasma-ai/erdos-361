module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Rows.T7.LevPrefix
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.General.OrderEightConductor
import Erdos361.UpperBound.General.OrderNineConductor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lev prefix at the second switch

A zero tail from one fifth at order nine forces a strict bound. Its Lev
term is dominated by the step-thirteen packing bound for small cutoffs
and by the step-one Lev bound for large cutoffs.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open T7

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- At one fifth the order-nine term never increases the prefix bound. -/
private theorem lev_nine_le (ht : 0 < t) :
    levBound t (1 / 5) / 9 ≤ max (levBound t 1) (t / 13) := by
  rcases le_total t (13 / 40) with h | h
  · refine le_max_of_le_right ?_
    unfold levBound
    set k := ⌊(1 / 5 : ℝ) / t⌋₊
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk]
      norm_num
      linarith
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hq : 0 ≤ (1 / 5 : ℝ) / (k + 1) := by positivity
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right hk' ht.le]
  · refine le_max_of_le_left ?_
    have hL := levTerm_le_levBound ht zero_le_one 3
    norm_num at hL
    linarith [(levBound_pos_le ht (by norm_num : (0 : ℝ) ≤ 1 / 5)).2]

private theorem no_tail_eight (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) : ¬ LabelTail U S 8 0 (5 / 42) := by
  intro htail
  obtain ⟨b, hb⟩ := eventually_targetLabel U 8
  have hb₀ : b ≠ 0 := by
    rintro rfl
    have h := one_le_of_labelTail_target hP hb htail
    norm_num at h
  -- The target label is four, since `4 ∣ n`.
  have hb₄ : b = 4 := by
    obtain ⟨n, hbn, m, rfl⟩ := (hb.and hclass).exists
    have hcases : ∀ x : ZMod 8, 4 * x ≠ 0 → 4 * x = 4 := by decide
    have hcast : ((4620 * m : ℕ) : ZMod 8) = 4 * ((1155 * m : ℕ) : ZMod 8) := by
      push_cast
      ring
    rw [← hbn, hcast] at hb₀ ⊢
    exact hcases _ hb₀
  subst hb₄
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 37 / 84) (by norm_num) 8
  have h := profile_le_of_orderEightConductor Shared.sumsetGrowth hP hL (by norm_num) hb
    (by norm_num) (by norm_num) (by norm_num) htail
  linarith

private theorem no_tail_nine (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) : ¬ LabelTail U S 9 0 (1 / 5) := by
  intro htail
  obtain ⟨b, hb⟩ := eventually_targetLabel U 9
  have hb₀ : b ≠ 0 := by
    rintro rfl
    have h := one_le_of_labelTail_target hP hb htail
    norm_num at h
  have hbcast : (b.cast : ZMod 3) = 0 := by
    obtain ⟨n, hbn, hdn⟩ := (hb.and hclass).exists
    rw [← hbn, ZMod.cast_natCast (by decide : 3 ∣ 9)]
    exact (ZMod.natCast_eq_zero_iff n 3).mpr ((by norm_num : 3 ∣ 4620).trans hdn)
  have hcases : ∀ b : ZMod 9, b ≠ 0 → (b.cast : ZMod 3) = 0 → b = 3 ∨ b = 6 := by
    decide +kernel
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 37 / 84) (by norm_num) 9
  have h := profile_le_of_orderNineConductor (B := 43 / 405) Shared.sumsetGrowth hP hL
    (by norm_num) (by norm_num) hb (hcases b hb₀ hbcast) (by norm_num) (by norm_num)
    (by norm_num) htail (by
      intro H k hkH
      have hH : H ≤ 3 := by omega
      have hk : k ≤ 3 := by omega
      interval_cases H <;> interval_cases k <;> first | omega | norm_num [orderNineWeightFloor])
  linarith

/-- The prefix rows of both short covers hold at equality on multiples of 4620. -/
theorem final_small_prefix (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ht : 0 < t) :
    P t ≤ T7.levPrefix (5 / 42) (19 / 84) 0 t := by
  have h₈ := no_tail_eight hP hclass hm
  have h₉ := no_tail_nine hP hclass hm
  have h₀ : T7.levBound t 0 = t := by simp [T7.levBound]
  unfold T7.levPrefix
  apply profile_le_of_levConductors (D := 12) Shared.levLimitingBlock hP ht
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (by rw [h₀]; norm_num))))
  intro d hd hd₁₂
  have hstep (C : ℝ) (hC : 0 ≤ C) (hle : T7.levBound t C / d ≤
      max (max (T7.levBound t 1) (t / 16)) (max (T7.levBound t (5 / 42) / 8)
        (max (T7.levBound t (19 / 84) / 9) (T7.levBound t 0 / 13))))
      (hex : (C = 1 ∧ ∀ᶠ n : ℕ in U, d ∣ n) ∨ ¬ LabelTail U S d 0 C) :
      ∃ (C' : ℝ) (k : ℕ), (k : ℝ) * t ≤ C' ∧ C' < ((k : ℝ) + 1) * t ∧
        (2 * t - C' / ((k : ℝ) + 1)) / ((k : ℝ) + 2) / (d : ℝ) ≤
          max (max (T7.levBound t 1) (t / 16)) (max (T7.levBound t (5 / 42) / 8)
            (max (T7.levBound t (19 / 84) / 9) (T7.levBound t 0 / 13))) ∧
        ((C' = 1 ∧ ∀ᶠ n : ℕ in U, d ∣ n) ∨ ¬ LabelTail U S d 0 C') :=
    ⟨C, ⌊C / t⌋₊, (T7.levBound_index ht hC).1, (T7.levBound_index ht hC).2, hle, hex⟩
  by_cases hdvd : d ∣ 4620
  · refine hstep 1 zero_le_one ?_ (Or.inl ⟨rfl, hclass.mono fun _ => hdvd.trans⟩)
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (div_le_self (T7.levBound_pos_le ht zero_le_one).1.le hd').trans
      (le_max_of_le_left (le_max_left _ _))
  · interval_cases d <;> norm_num at hdvd
    · exact hstep (5 / 42) (by norm_num)
        (le_max_of_le_right (le_max_of_le_left (le_of_eq (by norm_num)))) (Or.inr h₈)
    · refine hstep (1 / 5) (by norm_num) ?_ (Or.inr h₉)
      rw [h₀, Nat.cast_ofNat]
      exact (lev_nine_le ht).trans (max_le
        (le_max_of_le_left (le_max_left _ _))
        (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))

end Erdos361.Reciprocal
