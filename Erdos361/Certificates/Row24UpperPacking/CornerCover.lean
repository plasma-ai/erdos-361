module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.Certificates.Row24UpperPacking.CornerCapsSound
public import Erdos361.Certificates.Row24UpperPacking.Cells
import Erdos361.UpperBound.Rows.Row24.UpperPackingPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The common physical gates of the Row 24 corner cells -/

@[expose] public section

open Filter

namespace Erdos361.Row24

open Shared Certificates Certificates.Row24UpperPacking

/-- The same physical inequalities cover all corner cells, including both trim signs. -/
theorem profile_le_upperPacking_cornerCell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 737 / 1680 ≤ s) (hs₁ : s ≤ 221 / 500)
    (ha₀ : 247 / 2310 ≤ a) (ha₁ : a ≤ 27 / 250) (haβ : a ≤ (24 * s - 7) / 33)
    {c : Cell} (hcert : c.checkCornerCaps = true) (hbox : c.Contains a s)
    (htrim : if c.zeroTrim then 3 * s - 1 - 3 * a ≤ 0 else 0 ≤ 3 * s - 1 - 3 * a) :
    P s ≤ (5 * s - 1) / 11 := by
  have hW : 0 ≤ s - 4 * a := by linarith
  have hW₈ : (s - 4 * a) / 8 ≤ (5 * s - 1) / 11 - a := by linarith
  have hε : packingTrim s a ≤ 1 / 160 := max_le (by norm_num) (by linarith)
  have hε₀ : 0 ≤ packingTrim s a := le_max_left _ _
  have hg : 3 * a * (s - 4 * a) / 32 ≤ ((5 * s - 1) / 11 - a) * (a - (s - 4 * a)) := by
    have hcut : 4 * (s - 4 * a) ≤ a := by linarith
    have h₁ := mul_le_mul_of_nonneg_right hW₈ (show 0 ≤ a - (s - 4 * a) by linarith)
    have h₂ := mul_le_mul_of_nonneg_right hcut hW
    nlinarith only [h₁, h₂]
  have G : UpperPackingGates s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) := by
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, haβ, by linarith,
      by linarith, by linarith, hW₈, hg, ?_, ?_⟩
    · intro t ht
      rcases ht with rfl | rfl <;> apply le_max_of_le_left <;> linarith
    · intro t ht
      rcases ht with rfl | rfl <;> rw [max_eq_left (by linarith)] <;> linarith
  have hperiod (hex : (5 * s - 1) / 11 < P s) (y : ℕ → ℕ) (Y : ℝ)
      (hy : IsActualPeriod U S y Y) (hβ : (24 * s - 7) / 33 ≤ Y) (hYB : Y ≤ (5 * s - 1) / 11) :
      WindowPairCapUpTo P Y s :=
    upperPacking_periodCap hP (hclass.mono fun _ h => h.1) (by linarith) (by linarith)
      (by linarith) hex hy hβ hYB
  refine profile_le_upperPacking_ordinary hP hclass (by linarith) (by linarith) (by linarith)
    G (m := 9) (by decide) (by intro e b A T he; intros; exact he) (by linarith) (by linarith)
    ?_ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hperiod ?_
  · rcases le_total 0 (4 * s - 1 - 7 * a) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  · intro u b d f hu hb hd hf
    exact score_of_cornerCaps hcert hbox htrim hW (hW₈.trans hu.le) hu hb hd hf

theorem corner49_ok : (cells[49]!).checkCornerCaps = true := by
  decide +kernel

theorem corner53_ok : (cells[53]!).checkCornerCaps = true := by
  decide +kernel

theorem corner57_ok : (cells[57]!).checkCornerCaps = true := by
  decide +kernel

theorem corner61_ok : (cells[61]!).checkCornerCaps = true := by
  decide +kernel

theorem corner65_ok : (cells[65]!).checkCornerCaps = true := by
  decide +kernel

theorem corner69_ok : (cells[69]!).checkCornerCaps = true := by
  decide +kernel

theorem corner73_ok : (cells[73]!).checkCornerCaps = true := by
  decide +kernel

theorem corner76_ok : (cells[76]!).checkCornerCaps = true := by
  decide +kernel

theorem corner77_ok : (cells[77]!).checkCornerCaps = true := by
  decide +kernel

theorem corner80_ok : (cells[80]!).checkCornerCaps = true := by
  decide +kernel

theorem corner81_ok : (cells[81]!).checkCornerCaps = true := by
  decide +kernel

theorem corner84_ok : (cells[84]!).checkCornerCaps = true := by
  decide +kernel

theorem corner85_ok : (cells[85]!).checkCornerCaps = true := by
  decide +kernel

theorem corner88_ok : (cells[88]!).checkCornerCaps = true := by
  decide +kernel

theorem corner89_ok : (cells[89]!).checkCornerCaps = true := by
  decide +kernel

theorem corner92_ok : (cells[92]!).checkCornerCaps = true := by
  decide +kernel

theorem corner93_ok : (cells[93]!).checkCornerCaps = true := by
  decide +kernel

theorem corner96_ok : (cells[96]!).checkCornerCaps = true := by
  decide +kernel

theorem corner99_ok : (cells[99]!).checkCornerCaps = true := by
  decide +kernel

theorem corner102_ok : (cells[102]!).checkCornerCaps = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- The twenty trapezoids cover the closed corner K. -/
theorem profile_le_upperPacking_corner {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 737 / 1680 ≤ s) (hs₁ : s ≤ 221 / 500)
    (ha₀ : 247 / 2310 ≤ a) (ha₁ : a ≤ 27 / 250)
    (ha₂ : (14 * s - 5) / 11 ≤ a) (haβ : a ≤ (24 * s - 7) / 33) :
    P s ≤ (5 * s - 1) / 11 := by
  have cover {c : Cell} (hcert : c.checkCornerCaps = true)
      (hbox : c.Contains a s)
      (htrim : if c.zeroTrim then 3 * s - 1 - 3 * a ≤ 0 else 0 ≤ 3 * s - 1 - 3 * a) :=
    profile_le_upperPacking_cornerCell hP hclass hs₀ hs₁ ha₀ ha₁ haβ hcert hbox htrim
  by_cases h1 : s ≤ 61463 / 140000
  · apply cover corner49_ok
    · intro row hr
      norm_num [cells, Cell.trapezoidRows] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals
        norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
          Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
        linarith
    · norm_num [cells]
      linarith
  by_cases h2 : s ≤ 11533 / 26250
  · apply cover corner53_ok
    · intro row hr
      norm_num [cells, Cell.trapezoidRows] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals
        norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
          Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
        linarith
    · norm_num [cells]
      linarith
  by_cases h3 : s ≤ 26381 / 60000
  · apply cover corner57_ok
    · intro row hr
      norm_num [cells, Cell.trapezoidRows] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals
        norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
          Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
        linarith
    · norm_num [cells]
      linarith
  by_cases h4 : s ≤ 11 / 25
  · apply cover corner61_ok
    · intro row hr
      norm_num [cells, Cell.trapezoidRows] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals
        norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
          Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
        linarith
    · norm_num [cells]
      linarith
  by_cases h5 : s ≤ 30801 / 70000
  · apply cover corner65_ok
    · intro row hr
      norm_num [cells, Cell.trapezoidRows] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals
        norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
          Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
        linarith
    · norm_num [cells]
      linarith
  by_cases h6 : s ≤ 2641 / 6000
  · apply cover corner69_ok
    · intro row hr
      norm_num [cells, Cell.trapezoidRows] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals
        norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
          Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
        linarith
    · norm_num [cells]
      linarith
  by_cases h7 : s ≤ 339 / 770
  · apply cover corner73_ok
    · intro row hr
      norm_num [cells, Cell.trapezoidRows] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals
        norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
          Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
        linarith
    · norm_num [cells]
      linarith
  by_cases h8 : s ≤ 36989 / 84000
  · by_cases ht : a ≤ s - 1 / 3
    · apply cover corner76_ok
      · intro row hr
        norm_num [cells, Cell.trapezoidRows] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals
          norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
            Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
          linarith
      · norm_num [cells]
        linarith
    · apply cover corner77_ok
      · intro row hr
        norm_num [cells, Cell.trapezoidRows] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals
          norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
            Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
          linarith
      · norm_num [cells]
        linarith
  by_cases h9 : s ≤ 46271 / 105000
  · by_cases ht : a ≤ s - 1 / 3
    · apply cover corner80_ok
      · intro row hr
        norm_num [cells, Cell.trapezoidRows] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals
          norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
            Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
          linarith
      · norm_num [cells]
        linarith
    · apply cover corner81_ok
      · intro row hr
        norm_num [cells, Cell.trapezoidRows] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals
          norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
            Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
          linarith
      · norm_num [cells]
        linarith
  by_cases h10 : s ≤ 61741 / 140000
  · by_cases ht : a ≤ s - 1 / 3
    · apply cover corner84_ok
      · intro row hr
        norm_num [cells, Cell.trapezoidRows] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals
          norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
            Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
          linarith
      · norm_num [cells]
        linarith
    · apply cover corner85_ok
      · intro row hr
        norm_num [cells, Cell.trapezoidRows] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals
          norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
            Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
          linarith
      · norm_num [cells]
        linarith
  by_cases h11 : s ≤ 1297 / 2940
  · by_cases ht : a ≤ s - 1 / 3
    · apply cover corner88_ok
      · intro row hr
        norm_num [cells, Cell.trapezoidRows] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals
          norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
            Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
          linarith
      · norm_num [cells]
        linarith
    · apply cover corner89_ok
      · intro row hr
        norm_num [cells, Cell.trapezoidRows] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals
          norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
            Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
          linarith
      · norm_num [cells]
        linarith
  by_cases h12 : s ≤ 331 / 750
  · by_cases ht : a ≤ s - 1 / 3
    · apply cover corner92_ok
      · intro row hr
        norm_num [cells, Cell.trapezoidRows] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals
          norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
            Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
          linarith
      · norm_num [cells]
        linarith
    · apply cover corner93_ok
      · intro row hr
        norm_num [cells, Cell.trapezoidRows] at hr
        rcases hr with rfl | rfl | rfl | rfl
        all_goals
          norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
            Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
          linarith
      · norm_num [cells]
        linarith
  by_cases h13 : s ≤ 92681 / 210000
  · apply cover corner96_ok
    · intro row hr
      norm_num [cells, Cell.trapezoidRows] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals
        norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
          Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
        linarith
    · norm_num [cells]
      linarith
  by_cases h14 : s ≤ 185501 / 420000
  · apply cover corner99_ok
    · intro row hr
      norm_num [cells, Cell.trapezoidRows] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals
        norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
          Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
        linarith
    · norm_num [cells]
      linarith
  apply cover corner102_ok
  · intro row hr
    norm_num [cells, Cell.trapezoidRows] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals
      norm_num [Row24Signed.Form.val, packingPoint, Row24Signed.cutoff, Row24Signed.least,
        Row24Signed.Form.sub, Row24Signed.Form.add, Row24Signed.Form.smul, Row24Signed.Form.const]
      linarith
  · norm_num [cells]
    linarith

end Erdos361.Row24
