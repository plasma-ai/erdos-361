module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Rows.Row24.Cap
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row24.Small
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24 on zone Z2: the window pieces

On the ramp `s ∈ [61/140, 4/9]` with target `ρ = (5s - 1)/11`, an
excess `ρ < P(s)` on multiples of 420 gives the gap-4 pair cap at the least scale (`capGap4`),
and these window bounds give `P(s) ≤ ρ` on zone Z2, `1/400 ≤ a ≤ 2/25`, outside the two seams
G7 and G6:

| Piece | Range of `a` | Bound | Window count |
| --- | --- | --- | --- |
| windows | `[1/400, 26/525]` | `windowCell_le` | variable |
| W8 | `[26/525, (4s - 1)/15]` | `s - 1/4 - 7a/4` | `K = 8` |
| E8 | `[(4s - 1)/15, ρ/2]` | `2a` | `K = 8` |
| W7 | `[ρ/2, (4s - 1)/13]` | `s - 1/4 - 3a/2` | `K = 7` |
| E7 | `[(4s - 1)/13, 4ρ/7]` | `7a/4` | `K = 7` |
| W6 | `[4(s - 1/4 - ρ)/5, (4s - 1)/11]` | `s - 1/4 - 5a/4` | `K = 6` |
| E6 | `[(4s - 1)/11, 2ρ/3]` | `3a/2` | `K = 6` |

The seams are G7 `= [4ρ/7, 4(s - 1/4 - ρ)/5]` and G6 `= [2ρ/3, 2/25]`. The ranges are written
with `ρ` expanded: `ρ/2 = (5s - 1)/22`, `4ρ/7 = (20s - 4)/77`,
`4(s - 1/4 - ρ)/5 = (24s - 7)/55` and `2ρ/3 = (10s - 2)/33`. W8 connects `26/525` to the start
of E8 at `(4s - 1)/15`, which exceeds `26/525` for `s > 61/140`.

**Windows below `26/525`.** For `τ ≥ ja`, the `j + 1` windows below `τ` pair in reverse at the
sum `2τ - ja`; within the budget `H = min(23/50 + 3a/2, (1 + a)/2)` of the cap cell
`(23/50, 1/400)`, each pair carries `a/2`, so `P(s) ≤ (s - τ)₊ + (j + 1)a/4 + P(τ - (j + 1)a)`
(`windowCell_le`). The prefix carries `P(t) ≤ t/16` for `t ≤ 1/2 - s` (`levPrefix_le`) and
`P(t) ≤ (t - a)₊`. Take `j = ⌊(2s - H)/a⌋`. The pairs at exactly the budget,
`τ = (H + ja)/2 ≤ s`, and the pairs at `τ = s` with `j + 1` windows give two bounds, affine in
`(a, s, ja)` on each side of the prefix kinks. Wherever `ja ≤ 2s - H ≤ (j + 1)a`, their
minimum is below `ρ` by at least `13/11620`, attained at `a = 27/581`, `s = 61/140`,
`2s - H - ja = 99/5810`. So `linarith` closes the whole rectangle with `ja` as one atom. -/

@[expose] public section

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- **The window identity with the truncated cap.** On multiples of 420, under excess at
`s ∈ [61/140, 4/9]`, at a scale `a ≥ a₀` of a cap cell `(C, a₀)`, the `j + 1` windows below a
top `τ ≥ ja` whose pairs have the sum `2τ - ja` within the cell's budget give
`P(s) ≤ (s - τ)₊ + (j + 1)a/4 + P(τ - (j + 1)a)`. -/
theorem windowCell_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (hB : (5 * s - 1) / 11 < P s) {C a₀ : ℝ}
    (hcell : (C, a₀) ∈ capCells) (ha₀ : a₀ ≤ a) (τ : ℝ) (j : ℕ) (hbot : (j : ℝ) * a ≤ τ)
    (hbud : 2 * (2 * τ - (j : ℝ) * a) ≤ 1 + a) (htot : 2 * τ - (j : ℝ) * a - 3 * a / 2 ≤ C) :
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
  -- Window `i` pairs with window `j - i`; the two tops sum to `2τ - ja`.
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
    exact capGap4 U S P a s C a₀ hP h420 hs₀ hs₁ hB hcell ha₀ _ _ (by linarith) (by linarith)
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

/-- **Zone Z2 below `26/525`.** On multiples of 420 with `s ∈ [61/140, 4/9]` and
`1/400 ≤ a ≤ 26/525`, the windows paired within the budget of the cap cell `(23/50, 1/400)` and
the Lev prefix give `P(s) ≤ (5s - 1)/11`. -/
theorem profile_le_windows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : 1 / 400 ≤ a) (ha₁ : a ≤ 26 / 525) :
    P s ≤ (5 * s - 1) / 11 := by
  by_contra! hB
  have ha : 0 < a := by linarith
  have hcell : ((23 / 50 : ℝ), (1 / 400 : ℝ)) ∈ capCells := by simp [capCells]
  -- The budget `H = min(23/50 + 3a/2, (1 + a)/2)` of the cell, on one of its branches.
  obtain ⟨H, hH₁, hH₂, hH⟩ : ∃ H : ℝ, H ≤ 23 / 50 + 3 * a / 2 ∧ H ≤ (1 + a) / 2 ∧
      (H = 23 / 50 + 3 * a / 2 ∨ H = (1 + a) / 2) := by
    rcases le_total (23 / 50 + 3 * a / 2) ((1 + a) / 2) with h | h
    · exact ⟨_, le_rfl, h, Or.inl rfl⟩
    · exact ⟨_, h, le_rfl, Or.inr rfl⟩
  have hHs : s + a < H := by rcases hH with hH | hH <;> linarith
  -- The number of windows, `j = ⌊(2s - H)/a⌋`.
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : ℕ, (j : ℝ) * a ≤ 2 * s - H ∧ 2 * s - H < ((j : ℝ) + 1) * a :=
    ⟨⌊(2 * s - H) / a⌋₊, (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (by linarith) ha.le)),
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)⟩
  -- Pairs at exactly the budget below `τ = (H + ja)/2 ≤ s`.
  have h₁ := windowCell_le hP h420 hs₀ hs₁ hB hcell ha₀ ((H + j * a) / 2) j (by linarith)
    (by linarith) (by linarith)
  rw [max_eq_right (by linarith)] at h₁
  -- Pairs below `τ = s` with `j + 1` windows.
  have h₂ := windowCell_le hP h420 hs₀ hs₁ hB hcell ha₀ s (j + 1) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  rw [sub_self, max_self, Nat.cast_succ] at h₂
  -- The prefix below the windows: zero below `a`, else at most `t/16` and `t - a`.
  have hpre (t : ℝ) (ht : t ≤ 1 / 2 - s) : P t = 0 ∨ (P t ≤ t / 16 ∧ P t ≤ t - a) := by
    have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    rcases le_total t a with h | h
    · exact Or.inl (hzero t h)
    · refine Or.inr ⟨levPrefix_le hP h420 hs₀ hs₁ hB (by linarith) ht, ?_⟩
      linarith [profile_sub_le hP.toIsProfile h, hzero a le_rfl]
  rcases hpre ((H + j * a) / 2 - ((j : ℝ) + 1) * a) (by linarith) with h₃ | ⟨h₃, h₃'⟩ <;>
    rcases hpre (s - ((j : ℝ) + 1 + 1) * a) (by linarith) with h₄ | ⟨h₄, h₄'⟩ <;>
    rcases hH with hH | hH <;> linarith

/-- **W8 (`K = 8`).** On multiples of 420, eight windows below `τ = (1 + 15a)/4` give
`P(s) ≤ s - 1/4 - 7a/4 ≤ ρ` on `26/525 ≤ a ≤ (4s - 1)/15`, with least margin `1/300` at
`(26/525, 4/9)`. -/
theorem profile_le_W8 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : 26 / 525 ≤ a)
    (ha₂ : a ≤ (4 * s - 1) / 15) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hB
  have hcap := windowPairCap hP h420 hs₀ hs₁ hB (by linarith)
  have h := (overlappingWindows hP (by linarith) hcap s 8 (by norm_num) (by linarith)
    (by linarith) ((min_le_right _ _).trans (by push_cast; linarith))).2.1
  rw [min_eq_right (by push_cast; linarith)] at h
  push_cast at h
  linarith

/-- **E8 (`K = 8`).** On multiples of 420, the eight windows ending at
`s` pair in reverse and give `P(s) ≤ 2a ≤ ρ` on `(4s - 1)/15 ≤ a ≤ ρ/2`. -/
theorem profile_le_E8 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : (4 * s - 1) / 15 ≤ a)
    (ha₂ : a ≤ (5 * s - 1) / 22) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hB
  have hcap := windowPairCap hP h420 hs₀ hs₁ hB (by linarith)
  have h := windowBound hP (by linarith) hcap s 8 (by linarith) (by push_cast; linarith)
    (by push_cast; linarith)
  push_cast at h
  linarith

/-- **W7 (`K = 7`).** On multiples of 420, seven windows below
`τ = (1 + 13a)/4` give `P(s) ≤ s - 1/4 - 3a/2 ≤ ρ` on `ρ/2 ≤ a ≤ (4s - 1)/13`, with equality
only at `(1/18, 4/9)`. -/
theorem profile_le_W7 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : (5 * s - 1) / 22 ≤ a)
    (ha₂ : a ≤ (4 * s - 1) / 13) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hB
  have hcap := windowPairCap hP h420 hs₀ hs₁ hB (by linarith)
  have h := (overlappingWindows hP (by linarith) hcap s 7 (by norm_num) (by linarith)
    (by linarith) ((min_le_right _ _).trans (by push_cast; linarith))).2.1
  rw [min_eq_right (by push_cast; linarith)] at h
  push_cast at h
  linarith

/-- **E7 (`K = 7`).** On multiples of 420, the seven windows ending at
`s` pair in reverse and give `P(s) ≤ 7a/4 ≤ ρ` on `(4s - 1)/13 ≤ a ≤ 4ρ/7`. -/
theorem profile_le_E7 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : (4 * s - 1) / 13 ≤ a)
    (ha₂ : a ≤ (20 * s - 4) / 77) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hB
  have hcap := windowPairCap hP h420 hs₀ hs₁ hB (by linarith)
  have h := windowBound hP (by linarith) hcap s 7 (by linarith) (by push_cast; linarith)
    (by push_cast; linarith)
  push_cast at h
  linarith

/-- **W6 (`K = 6`).** On multiples of 420, six windows below `τ = (1 + 11a)/4` give
`P(s) ≤ s - 1/4 - 5a/4 ≤ ρ` on `4(s - 1/4 - ρ)/5 ≤ a ≤ (4s - 1)/11`. -/
theorem profile_le_W6 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : (24 * s - 7) / 55 ≤ a)
    (ha₂ : a ≤ (4 * s - 1) / 11) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hB
  have hcap := windowPairCap hP h420 hs₀ hs₁ hB (by linarith)
  have h := (overlappingWindows hP (by linarith) hcap s 6 (by norm_num) (by linarith)
    (by linarith) ((min_le_right _ _).trans (by push_cast; linarith))).2.1
  rw [min_eq_right (by push_cast; linarith)] at h
  push_cast at h
  linarith

/-- **E6 (`K = 6`).** On multiples of 420, the six windows ending at `s`
pair in reverse and give `P(s) ≤ 3a/2 ≤ ρ` on `(4s - 1)/11 ≤ a ≤ 2ρ/3`. -/
theorem profile_le_E6 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : (4 * s - 1) / 11 ≤ a)
    (ha₂ : a ≤ (10 * s - 2) / 33) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hB
  have hcap := windowPairCap hP h420 hs₀ hs₁ hB (by linarith)
  have h := windowBound hP (by linarith) hcap s 6 (by linarith) (by push_cast; linarith)
    (by push_cast; linarith)
  push_cast at h
  linarith

/-- **Zone Z2 below G7.** On multiples of 420 with `s ∈ [61/140, 4/9]`, the windows, W8, E8, W7
and E7 give `P(s) ≤ (5s - 1)/11` on `1/400 ≤ a ≤ 4ρ/7`. -/
theorem profile_le_z2_belowG7 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : 1 / 400 ≤ a)
    (ha₂ : a ≤ (20 * s - 4) / 77) : P s ≤ (5 * s - 1) / 11 := by
  rcases le_total a (26 / 525) with h₁ | h₁
  · exact profile_le_windows hP h420 hs₀ hs₁ ha₁ h₁
  rcases le_total a ((4 * s - 1) / 15) with h₂ | h₂
  · exact profile_le_W8 hP h420 hs₀ hs₁ h₁ h₂
  rcases le_total a ((5 * s - 1) / 22) with h₃ | h₃
  · exact profile_le_E8 hP h420 hs₀ hs₁ h₂ h₃
  rcases le_total a ((4 * s - 1) / 13) with h₄ | h₄
  · exact profile_le_W7 hP h420 hs₀ hs₁ h₃ h₄
  · exact profile_le_E7 hP h420 hs₀ hs₁ h₄ ha₂

/-- **Zone Z2 between the seams.** On multiples of 420 with `s ∈ [61/140, 4/9]`, W6 and E6
give `P(s) ≤ (5s - 1)/11` on `4(s - 1/4 - ρ)/5 ≤ a ≤ 2ρ/3`. -/
theorem profile_le_z2_betweenSeams (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (ha₁ : (24 * s - 7) / 55 ≤ a) (ha₂ : a ≤ (10 * s - 2) / 33) : P s ≤ (5 * s - 1) / 11 := by
  rcases le_total a ((4 * s - 1) / 11) with h | h
  · exact profile_le_W6 hP h420 hs₀ hs₁ ha₁ h
  · exact profile_le_E6 hP h420 hs₀ hs₁ h ha₂

/-- **Zone Z2 from its seams.** On multiples of 420 with `s ∈ [61/140, 4/9]`, given the bound
on the seams G7 `= [4ρ/7, 4(s - 1/4 - ρ)/5]` and G6 `= [2ρ/3, 2/25]`, every `1/400 ≤ a ≤ 2/25`
has `P(s) ≤ (5s - 1)/11`. The chain `26/525 ≤ (4s - 1)/15 ≤ ρ/2 ≤ (4s - 1)/13 ≤ 4ρ/7 ≤ 4(s -
1/4 - ρ)/5 ≤ (4s - 1)/11 ≤ 2ρ/3 ≤ 2/25` holds on the ramp, so the pieces meet. -/
theorem profile_le_z2_of_seams (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (hG7 : (20 * s - 4) / 77 ≤ a → a ≤ (24 * s - 7) / 55 → P s ≤ (5 * s - 1) / 11)
    (hG6 : (10 * s - 2) / 33 ≤ a → a ≤ 2 / 25 → P s ≤ (5 * s - 1) / 11)
    (ha₁ : 1 / 400 ≤ a) (ha₂ : a ≤ 2 / 25) : P s ≤ (5 * s - 1) / 11 := by
  rcases le_total a ((20 * s - 4) / 77) with h₁ | h₁
  · exact profile_le_z2_belowG7 hP h420 hs₀ hs₁ ha₁ h₁
  rcases le_total a ((24 * s - 7) / 55) with h₂ | h₂
  · exact hG7 h₁ h₂
  rcases le_total a ((10 * s - 2) / 33) with h₃ | h₃
  · exact profile_le_z2_betweenSeams hP h420 hs₀ hs₁ h₂ h₃
  · exact hG6 h₃ ha₂

end Erdos361.Row24
