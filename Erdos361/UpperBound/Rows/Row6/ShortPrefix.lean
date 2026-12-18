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

/-! # The Lev prefix of row 6

Under excess at `37/84` on multiples of `4620`, label zero has no tail from `5/42` modulo
eight (bound `23/224`) or from `19/84` modulo nine (with `τ = 3/28`). Every other difference
step through `12` divides `4620`, and the steps from `13` give `t/13`, so
`P(t) ≤ G(t) = max(L(t,1), t/16, L(t,5/42)/8, L(t,19/84)/9, t/13)`. -/

@[expose] public section

namespace Erdos361.Row6

/-- **The order-eight ceiling.** Under excess at `37/84` on multiples of `4620`, label zero has
no tail from `5/42` modulo eight. -/
theorem not_zeroTail_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) : ¬ LabelTail U S 8 0 (5 / 42) := by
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

/-- **The order-nine ceiling.** Under excess at `37/84` on multiples of `4620`, label zero has
no tail from `19/84` modulo nine. -/
theorem not_zeroTail_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) : ¬ LabelTail U S 9 0 (19 / 84) := by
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
  have h := profile_le_of_orderNineConductor (B := 3 / 28) Shared.sumsetGrowth hP hL
    (by norm_num) (by norm_num) hb (hcases b hb₀ hbcast) (by norm_num) (by norm_num)
    (by norm_num) htail (by
      intro H k hkH
      have hH : H ≤ 3 := by omega
      have hk : k ≤ 3 := by omega
      interval_cases H <;> interval_cases k <;> first | omega | norm_num [orderNineWeightFloor])
  linarith

/-- **The row 6 Lev prefix.** Under excess at `37/84` on multiples of `4620`, every `t > 0` has
`P(t) ≤ G(t)`. -/
theorem shortPrefix_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) {t : ℝ} (ht : 0 < t) :
    P t ≤ T7.levPrefix (5 / 42) (19 / 84) 0 t := by
  have h₈ := not_zeroTail_eight hP hclass hexcess
  have h₉ := not_zeroTail_nine hP hclass hexcess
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
    · exact hstep (19 / 84) (by norm_num)
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_of_eq (by norm_num)))))
        (Or.inr h₉)

end Erdos361.Row6
