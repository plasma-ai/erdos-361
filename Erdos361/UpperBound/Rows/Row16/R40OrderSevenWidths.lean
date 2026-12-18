module

public import Erdos361.UpperBound.Rows.Row16.R40OrderSevenReflection
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Rows.Row17.SaturatedRows
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical order-seven ramps in the R40 strip -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row16

open Shared Row17

private abbrev tag (r : ZMod 7) (j : ℕ) : ZMod 7 := (j : ZMod 7) * r

private theorem tag_sum (r : ZMod 7) (hr : r ≠ 0) (μ : ZMod 7 → ℝ) :
    (∑ c, μ c) = μ 0 + μ (tag r 1) + μ (tag r 2) + μ (tag r 3) +
      μ (tag r 4) + μ (tag r 5) + μ (tag r 6) := by
  let : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  let E := (ZMod.finEquiv 7).toEquiv.trans (Equiv.mulRight₀ r hr)
  rw [← Equiv.sum_comp E μ]
  have heq (j : Fin 7) : E j = tag r j.val := by
    change (ZMod.finEquiv 7 j) * r = (j.val : ZMod 7) * r
    have hj : (ZMod.finEquiv 7 j).val = j.val := rfl
    rw [← hj, ZMod.natCast_zmod_val]
  simp only [heq]
  norm_num [Fin.sum_univ_succ]
  ring_nf

private theorem tag_pure {r : ZMod 7} {j k b : ℕ}
    (hword : (k : ZMod 7) * (j : ZMod 7) = b) : k • tag r j = tag r b := by
  rw [nsmul_eq_mul, ← mul_assoc, hword]

private theorem tag_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {μ lam : ZMod 7 → ℝ} {r : ZMod 7} {b j k q : ℕ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s 7 μ lam)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = tag r b) (hμ : 0 < μ (tag r j))
    (hC : 0 ≤ C) (htail : LabelTail U S 7 (tag r q) C)
    (hword : (q : ZMod 7) + (k : ZMod 7) * (j : ZMod 7) = b) :
    1 - C ≤ (k : ℝ) * lam (tag r j) := by
  apply labelLeastRow (k := k) hP hL hb hμ hC
  have heq : tag r b - k • tag r j = tag r q := by
    rw [nsmul_eq_mul, ← mul_assoc, ← sub_mul, ← hword, add_sub_cancel_right]
  rwa [heq]

private theorem tag_absent {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {μ lam : ZMod 7 → ℝ} {r : ZMod 7} {b j k q : ℕ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s 7 μ lam) (hs : 0 ≤ s)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = tag r b) (hC : 0 ≤ C)
    (htail : LabelTail U S 7 (tag r q) C) (hbudget : (k : ℝ) * s < 1 - C)
    (hword : (q : ZMod 7) + (k : ZMod 7) * (j : ZMod 7) = b) : μ (tag r j) = 0 := by
  apply le_antisymm _ (labelMass_nonneg hL _)
  by_contra! hpos
  have hcost := tag_cost hP hL hb hpos hC htail hword
  have hpack := labelPacking (by decide : 0 < 7) hP hs hL hpos
  have hmin : lam (tag r j) ≤ s := by linarith only [hpack.1, hpos]
  exact (hbudget.not_ge (hcost.trans (mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg _))))

private theorem tag_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s d : ℝ} {μ lam : ZMod 7 → ℝ} {c : ZMod 7}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s 7 μ lam) (hs : 0 ≤ s)
    (hds : d ≤ s) (hmin : 0 < μ c → d ≤ lam c) : μ c ≤ s - d := by
  by_cases hm : 0 < μ c
  · have hp := labelPacking (by decide : 0 < 7) hP hs hL hm
    linarith only [hp.1, hmin hm]
  · linarith only [le_of_not_gt hm, hds]

private theorem zero_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {μ lam : ZMod 7 → ℝ} (hP : StandingProfile U S P a)
    (hL : LabelProfile U S s 7 μ lam) (hs : 0 ≤ s) : μ 0 ≤ s := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  exact (labelMass_le_width (by decide : 0 < 7) hP hs hL 0).trans (max_le hs (by linarith))

/-- The missing low width that pays for the companion label's advance below `1/b`. -/
private structure CompanionHole (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (s : ℝ)
    (μ : ZMod 7 → ℝ) (r : ZMod 7) (b : ℕ) where
  N : ℝ
  nonneg : 0 ≤ N
  companion : μ (tag r 1) ≤ s - 1 / (b : ℝ) + N / b
  zero : μ 0 ≤ s - N / 2
  omitted : 0 < N → ∃ v : ℕ → ℤ, (∀ᶠ n in U, ¬ MemInt (S n) (v n) ∧ (7 : ℤ) ∣ v n) ∧
    Tendsto (fun n => (v n : ℝ) / n) U (𝓝 N)

private theorem companion_hole {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {μ lam : ZMod 7 → ℝ} {r : ZMod 7} {b : ℕ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s 7 μ lam) (hs : 1 / 4 ≤ s)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = tag r b) (hb₅ : 5 ≤ b)
    (hN : 0 < μ (tag r 1) → 1 - (b : ℝ) * lam (tag r 1) ≤ 1 / 4) :
    Nonempty (CompanionHole U S s μ r b) := by
  have hs₀ : 0 ≤ s := by linarith
  have hbR : (5 : ℝ) ≤ b := by exact_mod_cast hb₅
  have hbpos : (0 : ℝ) < b := by linarith
  have hzero := zero_width hP hL hs₀
  by_cases hpos : 0 < μ (tag r 1)
  · let w := 1 - (b : ℝ) * lam (tag r 1)
    let N := max 0 w
    have hw := hN hpos
    have hNnon : 0 ≤ N := le_max_left _ _
    have hp := labelPacking (by decide : 0 < 7) hP hs₀ hL hpos
    have hy : lam (tag r 1) = 1 / (b : ℝ) - w / b := by
      dsimp [w]
      field_simp
      ring
    have hNw : w / (b : ℝ) ≤ N / b := div_le_div_of_nonneg_right (le_max_right _ _) hbpos.le
    have hhit : b • tag r 1 = tag r b := tag_pure (by simp)
    have hμ := saturated_zero_reflection hP hL (by decide : 0 < 7) hs₀ hb hpos hhit
    have hZ : μ 0 ≤ s - N / 2 := by
      by_cases hwpos : 0 ≤ w
      · rw [show N = w from max_eq_right hwpos]
        change μ 0 ≤ max (w / 2) (s - w / 2) at hμ
        rwa [max_eq_right (by linarith only [hw, hs])] at hμ
      · rw [show N = 0 from max_eq_left (le_of_not_ge hwpos)]
        simpa using hzero
    refine ⟨⟨N, hNnon, by linarith only [hp.1, hy, hNw], hZ, ?_⟩⟩
    intro hn
    have hw' : 0 ≤ w := by
      by_contra! h
      have heq : N = 0 := max_eq_left h.le
      linarith only [hn, heq]
    rw [show N = w from max_eq_right hw']
    exact r40_pureOmitted hP hL hb hpos hhit
  · refine ⟨⟨0, le_rfl, ?_, by simpa using hzero, fun h => (lt_irrefl 0 h).elim⟩⟩
    have hbquarter : (1 : ℝ) / b ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [zero_div, add_zero]
    linarith only [le_of_not_gt hpos, hbquarter, hs]

private theorem add_high_label {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {μ lam : ZMod 7 → ℝ} {r : ZMod 7} {b j : ℕ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s 7 μ lam)
    (hs₀ : 1 / 4 ≤ s) (hs₁ : s ≤ 8 / 29)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = tag r b) (hb₅ : 5 ≤ b)
    (D : CompanionHole U S s μ r b) (hTwo : (2 : ZMod 7) * (j : ZMod 7) = b)
    (hy : 0 < μ (tag r j) → 1 / 4 ≤ lam (tag r j)) :
    μ 0 + μ (tag r 1) + μ (tag r j) ≤ 2 * s - 1 / (b : ℝ) := by
  have hs : 0 ≤ s := by linarith
  have hbR : (5 : ℝ) ≤ b := by exact_mod_cast hb₅
  have hratio : D.N / (b : ℝ) ≤ D.N / 4 :=
    div_le_div_of_nonneg_left D.nonneg (by norm_num) (by linarith)
  by_cases hp : 0 < μ (tag r j)
  · let w := s - lam (tag r j)
    let H := 1 - 2 * lam (tag r j)
    have hpw : μ (tag r j) ≤ w := by
      dsimp [w]; linarith only [(labelPacking (by decide : 0 < 7) hP hs hL hp).1]
    by_cases hlarge : 4 * w ≤ D.N
    · linarith only [D.zero, D.companion, hpw, hlarge, hratio]
    have hHs : s ≤ H := by dsimp [H, w] at *; linarith only [hs₁, hpw, hp]
    have hH2s : H ≤ 2 * s := by dsimp [H]; linarith only [hy hp, hs₀]
    have hHwidth : H / 2 + w ≤ s := by dsimp [H, w]; linarith only [hy hp]
    have hGap : D.N ≤ H - s := by
      dsimp [H, w] at *
      linarith only [le_of_not_ge hlarge, hs₁, hy hp]
    have hhit : 2 • tag r j = tag r b := tag_pure (by exact hTwo)
    have hZ : μ 0 ≤ H / 2 - D.N / 2 := by
      by_cases hN : 0 < D.N
      · obtain ⟨v, hv, hV⟩ := D.omitted hN
        obtain ⟨u, hu, hU⟩ := r40_pureOmitted hP hL hb hp hhit
        exact r40_zero_disjointCharges hP.le_atTop (by decide) hL D.nonneg hGap hH2s hv hu hV hU
      · have hN₀ : D.N = 0 := le_antisymm (le_of_not_gt hN) D.nonneg
        have hRef := saturated_zero_reflection hP hL (by decide : 0 < 7) hs hb hp hhit
        change μ 0 ≤ max (H / 2) (s - H / 2) at hRef
        rw [max_eq_left (by linarith only [hHs])] at hRef
        simpa [hN₀] using hRef
    linarith only [hZ, D.companion, hpw, hHwidth, hratio, D.nonneg]
  · linarith only [le_of_not_gt hp, D.zero, D.companion, hratio, D.nonneg]

/-- Doubling tails at one half imply the quadruple exception's upper bound on the R40 strip. -/
theorem r40_four_tailCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {r : ZMod 7} {b : ℕ} (hP : StandingProfile U S P a)
    (hlo : 31 / 120 ≤ s) (hhi : s ≤ 8 / 29) (hr : r ≠ 0) (hb : b = 5 ∨ b = 6)
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod 7) = (b : ZMod 7) * r)
    (htail : ∀ q : ℕ, q ≤ 2 → LabelTail U S 7 ((q : ZMod 7) * r) (1 / 2)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  have hs : 0 ≤ s := by linarith
  have hs₄ : 1 / 4 ≤ s := by linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs 7
  have hsum := (tag_sum r hr μ).symm.trans (sum_labelMass hP.toIsProfile hL)
  have hfalse {j q : ℕ} (hq : q ≤ 2) (hword : (q : ZMod 7) + (1 : ZMod 7) * (j : ZMod 7) = b) :
      μ (tag r j) = 0 :=
    tag_absent hP hL hs hres (by norm_num) (htail q hq) (by norm_num; linarith) hword
  have hlate {j q : ℕ} (hq : q ≤ 2) (hword : (q : ZMod 7) + (2 : ZMod 7) * (j : ZMod 7) = b)
      (hpos : 0 < μ (tag r j)) : 1 / 4 ≤ lam (tag r j) := by
    have hc := tag_cost hP hL hres hpos (by norm_num) (htail q hq) hword
    norm_num at hc
    linarith
  have hOne {k : ℕ} (hword : (2 : ZMod 7) + (k : ZMod 7) * (1 : ZMod 7) = b)
      (hpos : 0 < μ (tag r 1)) : 1 - (1 / 2 : ℝ) ≤ (k : ℝ) * lam (tag r 1) :=
    tag_cost hP hL hres hpos (by norm_num) (htail 2 le_rfl) hword
  rcases hb with rfl | rfl
  · obtain ⟨D⟩ := companion_hole hP hL hs₄ hres (by decide : 5 ≤ 5) (by
      intro hpos
      have hy := hOne (k := 3) (by decide +kernel) hpos
      norm_num at hy ⊢
      linarith)
    have hHigh := add_high_label hP hL hs₄ hhi hres (by decide : 5 ≤ 5) D (j := 6)
      (by decide +kernel) (hlate (q := 0) (by decide) (by decide +kernel))
    have h₂ := tag_width hP hL hs hs₄
      (hlate (j := 2) (q := 1) (by decide) (by decide +kernel))
    rw [hfalse (j := 3) (q := 2) (by decide) (by decide +kernel),
      hfalse (j := 4) (q := 1) (by decide) (by decide +kernel),
      hfalse (j := 5) (q := 0) (by decide) (by decide +kernel)] at hsum
    norm_num at hHigh hsum
    linarith only [hHigh, h₂, hsum, hhi]
  · have h₁ (hpos : 0 < μ (tag r 1)) : 1 / 8 ≤ lam (tag r 1) := by
      have hy := hOne (k := 4) (by decide +kernel) hpos
      norm_num at hy
      linarith
    have h₂ := hlate (j := 2) (q := 2) (by decide) (by decide +kernel)
    have h₃ := hlate (j := 3) (q := 0) (by decide) (by decide +kernel)
    rw [hfalse (j := 4) (q := 2) (by decide) (by decide +kernel),
      hfalse (j := 5) (q := 1) (by decide) (by decide +kernel),
      hfalse (j := 6) (q := 0) (by decide) (by decide +kernel)] at hsum
    norm_num at hsum
    by_cases hpos : 0 < μ (tag r 2)
    · have hy₂ := h₂ hpos
      have hp₂ := (labelPacking (by decide : 0 < 7) hP hs hL hpos).1
      have hRef := saturated_zero_reflection hP hL (by decide : 0 < 7) hs hres hpos
        (tag_pure (k := 3) (by decide +kernel : (3 : ZMod 7) * 2 = 6))
      norm_num only [Nat.cast_ofNat] at hRef
      rw [max_eq_right (by linarith only [hs₄, hy₂])] at hRef
      have hwidth₁ := tag_width hP hL hs (by linarith : 1 / 8 ≤ s) h₁
      have hwidth₃ := tag_width hP hL hs hs₄ h₃
      linarith only [hRef, hp₂, hpos, hwidth₁, hwidth₃, hsum, hhi]
    · obtain ⟨D⟩ := companion_hole hP hL hs₄ hres (by decide : 5 ≤ 6) (by
        intro hpos₁
        have hy := h₁ hpos₁
        norm_num
        linarith only [hy])
      have hHigh := add_high_label hP hL hs₄ hhi hres (by decide : 5 ≤ 6) D (j := 3)
        (by decide +kernel) h₃
      norm_num at hHigh
      linarith only [hHigh, le_of_not_gt hpos, hsum]

/-- Doubling tails by two fifths leave only the zero and companion labels for the fivefold case. -/
theorem r40_five_tailCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {r : ZMod 7} (hP : StandingProfile U S P a)
    (hlo : 31 / 120 ≤ s) (hhi : s ≤ 8 / 29) (hr : r ≠ 0)
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod 7) = (6 : ZMod 7) * r)
    (htail : ∀ q : ℕ, q ≤ 2 → LabelTail U S 7 ((q : ZMod 7) * r) (2 / 5)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  have hs : 0 ≤ s := by linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs 7
  have hsum := (tag_sum r hr μ).symm.trans (sum_labelMass hP.toIsProfile hL)
  have hnone {j k q : ℕ} (hq : q ≤ 2) (hk : k ≤ 2)
      (hword : (q : ZMod 7) + (k : ZMod 7) * (j : ZMod 7) = 6) : μ (tag r j) = 0 := by
    have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have h := mul_le_mul_of_nonneg_right hkR hs
    exact tag_absent hP hL hs hres (by norm_num) (htail q hq) (by linarith only [h, hhi]) hword
  rw [hnone (j := 2) (k := 2) (q := 2) (by decide) (by decide) (by decide +kernel),
    hnone (j := 3) (k := 2) (q := 0) (by decide) (by decide) (by decide +kernel),
    hnone (j := 4) (k := 1) (q := 2) (by decide) (by decide) (by decide +kernel),
    hnone (j := 5) (k := 1) (q := 1) (by decide) (by decide) (by decide +kernel),
    hnone (j := 6) (k := 1) (q := 0) (by decide) (by decide) (by decide +kernel)] at hsum
  obtain ⟨D⟩ := companion_hole hP hL (by linarith) hres (by decide : 5 ≤ 6) (by
    intro hp
    have hc := tag_cost (j := 1) (k := 4) hP hL hres hp (by norm_num) (htail 2 le_rfl) (by decide +kernel)
    norm_num at hc ⊢
    linarith only [hc])
  have hcomp := D.companion
  have hzero := D.zero
  norm_num at hcomp hsum
  linarith only [hcomp, hzero, hsum, D.nonneg]

end Erdos361.Row16
