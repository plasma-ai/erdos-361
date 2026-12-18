module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.Exact.FinalModElevenCap
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality on the order-eleven ramp through the first window range

The two window arrangements from Row 24 remain strict with the cell
ceiling lowered by `1/10000`. This gives the full zero class through
least scale `26/525` on the closed ramp.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared Row24 Filter

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Pair the `j + 1` windows in reverse and retain the prefix at the bottom. -/
private theorem windowCell_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (heq : P s = (5 * s - 1) / 11)
    (hNo : ¬ LabelTail U S 11 0 (1 - 2 * s)) {C a₀ : ℝ}
    (hcell : (C, a₀) ∈ capCells) (ha₀ : a₀ < a) (τ : ℝ) (j : ℕ) (hbot : (j : ℝ) * a ≤ τ)
    (hbud : 2 * (2 * τ - (j : ℝ) * a) ≤ 1 + a)
    (htot : 2 * τ - (j : ℝ) * a - 3 * a / 2 ≤ C - 1 / 10000) :
    P s ≤ max 0 (s - τ) + ((j : ℝ) + 1) * a / 4 + P (τ - ((j : ℝ) + 1) * a) := by
  have ha : 0 < a := by
    have : 0 < a₀ := by
      simp only [capCells, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hcell
      rcases hcell with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    linarith
  -- The shell between `τ` and `s`.
  have hshell : P s ≤ max 0 (s - τ) + P τ := by
    rcases le_total τ s with h | h
    · linarith [profile_sub_le hP.toIsProfile h, le_max_right 0 (s - τ)]
    · linarith [profile_monotone hP.toIsProfile h, le_max_left 0 (s - τ)]
  -- The tops of windows `i` and `j - i` sum to `2τ - ja`.
  have hpair (i : Fin (j + 1)) : windowMass P a (τ - (i : ℝ) * a) +
      windowMass P a (τ - ((Fin.rev i).val : ℝ) * a) ≤ a / 2 := by
    have hi : i.val + (Fin.rev i).val = j := by
      have hlt := i.isLt
      rw [Fin.val_rev]
      omega
    have hir : (i : ℝ) * a + ((Fin.rev i).val : ℝ) * a = (j : ℝ) * a := by
      rw [← add_mul]
      exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) * a) hi
    have hi₀ : 0 ≤ (i : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha.le
    have hr₀ : 0 ≤ ((Fin.rev i).val : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha.le
    exact final_eleven_cap hP h420 hs₀ hs₁ heq hNo hcell ha₀ _ _ (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpair i
  have hrev : (∑ i : Fin (j + 1), windowMass P a (τ - ((Fin.rev i).val : ℝ) * a)) =
      ∑ i : Fin (j + 1), windowMass P a (τ - (i : ℝ) * a) :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin (j + 1) => windowMass P a (τ - (i : ℝ) * a))
  rw [Finset.sum_add_distrib, hrev] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have htel := sum_windowMass_range P a τ (j + 1)
  rw [← Fin.sum_univ_eq_sum_range] at htel
  push_cast at hsum htel
  linarith

/-- On the closed ramp, equality forces a full zero class throughout
the smallest scales and both variable window arrangements. -/
theorem final_mod_eleven_windows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : a ≤ 26 / 525)
    (heq : P s = (5 * s - 1) / 11) :
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s := by
  rcases le_or_gt a (1 / 400) with ha₀ | ha₀
  · exact final_mod_eleven hP h420 hs₀ hs₁ ha₀ heq
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) 11
  refine ⟨μ, lam, hL, final_eleven_conductor hP hL hs₀ hs₁ heq ?_⟩
  by_contra hNo
  have ha : 0 < a := by linarith
  have hcell : ((23 / 50 : ℝ), (1 / 400 : ℝ)) ∈ capCells := by simp [capCells]
  -- The budget `H = min(4599/10000 + 3a/2, (1 + a)/2)` of the cell, on one of its branches.
  obtain ⟨H, hH₁, hH₂, hH⟩ : ∃ H : ℝ, H ≤ 4599 / 10000 + 3 * a / 2 ∧ H ≤ (1 + a) / 2 ∧
      (H = 4599 / 10000 + 3 * a / 2 ∨ H = (1 + a) / 2) := by
    rcases le_total (4599 / 10000 + 3 * a / 2) ((1 + a) / 2) with h | h
    · exact ⟨_, le_rfl, h, Or.inl rfl⟩
    · exact ⟨_, h, le_rfl, Or.inr rfl⟩
  have hHs : s + a < H := by rcases hH with hH | hH <;> linarith
  -- The number of windows, `j = ⌊(2s - H)/a⌋`.
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : ℕ, (j : ℝ) * a ≤ 2 * s - H ∧ 2 * s - H < ((j : ℝ) + 1) * a :=
    ⟨⌊(2 * s - H) / a⌋₊, (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (by linarith) ha.le)),
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)⟩
  -- Pairs at exactly the budget below `τ = (H + ja)/2 ≤ s`.
  have h₁ := windowCell_le hP h420 hs₀ hs₁ heq hNo hcell ha₀ ((H + j * a) / 2) j (by linarith)
    (by linarith) (by linarith)
  rw [max_eq_right (by linarith)] at h₁
  -- Pairs below `τ = s` with `j + 1` windows.
  have h₂ := windowCell_le hP h420 hs₀ hs₁ heq hNo hcell ha₀ s (j + 1) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  rw [sub_self, max_self, Nat.cast_succ] at h₂
  -- The prefix vanishes below `a`. Otherwise use both `t/16` and `t - a`.
  have hpre (t : ℝ) (ht : t ≤ 1 / 2 - s) : P t = 0 ∨ (P t ≤ t / 16 ∧ P t ≤ t - a) := by
    have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    rcases le_total t a with h | h
    · exact Or.inl (hzero t h)
    · refine Or.inr ⟨final_eleven_prefix hP h420 hs₀ hs₁ heq hNo (by linarith) ht, ?_⟩
      linarith [profile_sub_le hP.toIsProfile h, hzero a le_rfl]
  rcases hpre ((H + j * a) / 2 - ((j : ℝ) + 1) * a) (by linarith) with h₃ | ⟨h₃, h₃'⟩ <;>
    rcases hpre (s - ((j : ℝ) + 1 + 1) * a) (by linarith) with h₄ | ⟨h₄, h₄'⟩ <;>
    rcases hH with hH | hH <;> linarith

end Erdos361.Reciprocal
