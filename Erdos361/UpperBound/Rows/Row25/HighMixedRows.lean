module

public import Erdos361.Certificates.Row25High.Mixed
public import Erdos361.UpperBound.Rows.Row25.HighPureRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Soundness of the checked mixed rows in High -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared
open Certificates.Row25High

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The checked cutoff and ratio ranges imply the lower cutoff for each window. -/
theorem high_slot_ge {c : Cell} (_hc : c.Contains s a) (ha : 0 ≤ a)
    (hsize : (c.size : ℝ) * a ≤ s) {i : ℕ} (hi : i < c.size) :
    a ≤ s - (i : ℝ) * a := by
  have hi' : (i : ℝ) + 1 ≤ c.size := by
    exact_mod_cast (show i + 1 ≤ c.size by omega)
  linarith [mul_le_mul_of_nonneg_right hi' ha]

/-- The budget checked for two positions holds at every point of the cell. -/
theorem high_pair_fits {c : Cell} {i j h k : ℕ} (hc : c.Contains s a)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi) (hcheck : pairFits c i j h k = true) :
    i < j ∧ j < c.size ∧ 0 < h ∧ 0 < k ∧
      (h : ℝ) * (s - (i : ℝ) * a) + (k : ℝ) * (s - (j : ℝ) * a) < 1 + a := by
  simp only [pairFits, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hij, hj, hh, hk⟩, hb⟩ := hcheck
  have hbudget := Cell.affine_lt hb hc hz₀ hz₁
  push_cast [Affine.val] at hbudget
  exact ⟨hij, hj, hh, hk, by nlinarith only [hbudget]⟩

private theorem HighMixedRanks.full_credit {e h k r b : ℕ}
    (R : HighMixedRanks e h k r b) (hh : 0 < h) (hk : 0 < k) :
    h * (r - 1) + k * (b - 1) + 2 +
      (if h % 2 = 0 ∧ k % 2 = 0 then high_fixedPoints e else 0) ≤ e := by
  split
  · obtain ⟨hEven, kEven⟩ := ‹h % 2 = 0 ∧ k % 2 = 0›
    have hh' : 2 * (h / 2) = h := by omega
    have hk' : 2 * (k / 2) = k := by omega
    have hHalf := R.half (by omega)
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, hh', hk', Nat.mul_one] at hHalf
    omega
  · simpa using R.full

/-- The integer rank bound checked for the shorter support. -/
theorem HighMixedRanks.short_le {e h k r b : ℕ} (R : HighMixedRanks e h k r b)
    (hh : 0 < h) (hk : 0 < k) : b ≤ shortRank h k e := by
  have hbr : b - 1 ≤ r - 1 := Nat.sub_le_sub_right R.rank_nested 1
  have hmono := Nat.mul_le_mul_left h hbr
  have hcard := R.full_credit hh hk
  have hfull := Nat.le_trans (Nat.add_le_add_right hmono
    (k * (b - 1) + 2 + (if h % 2 = 0 ∧ k % 2 = 0 then high_fixedPoints e else 0)))
    (by simpa only [Nat.add_assoc] using hcard)
  have hcredit : (h + k) * (b - 1) ≤
      e - 2 - (if h % 2 = 0 ∧ k % 2 = 0 then high_fixedPoints e else 0) := by
    rw [Nat.add_mul]
    omega
  have hfull' : b ≤
      1 + (e - 2 - (if h % 2 = 0 ∧ k % 2 = 0 then high_fixedPoints e else 0)) / (h + k) := by
    have hdiv : b - 1 ≤
        (e - 2 - (if h % 2 = 0 ∧ k % 2 = 0 then high_fixedPoints e else 0)) / (h + k) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < h + k)).mpr
      rwa [Nat.mul_comm]
    have hpos := R.rank_pos
    omega
  have hhalf : b ≤ if h / 2 + k / 2 = 0 then e else
      1 + ((e - high_fixedPoints e) / 2 - 1) / (h / 2 + k / 2) := by
    by_cases hzero : h / 2 + k / 2 = 0
    · rw [ite_eq_left hzero]
      have hmul := Nat.le_mul_of_pos_left (b - 1) (show 0 < h + k by omega)
      have hpos := R.rank_pos
      have hbudget := R.full
      omega
    · rw [ite_eq_right hzero]
      have hH : 0 < h / 2 + k / 2 := Nat.pos_of_ne_zero hzero
      have hcredit' := R.half hH
      have hm := Nat.mul_le_mul_left (h / 2) hbr
      have hinner : (h / 2 + k / 2) * (b - 1) + 1 ≤
          h / 2 * (r - 1) + k / 2 * (b - 1) + 1 := by
        rw [Nat.add_mul]
        omega
      have hdouble := Nat.mul_le_mul_left 2 hinner
      have hsmall : 2 * ((h / 2 + k / 2) * (b - 1) + 1) ≤ e - high_fixedPoints e := by omega
      have hsmall' : (h / 2 + k / 2) * (b - 1) + 1 ≤ (e - high_fixedPoints e) / 2 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        rwa [Nat.mul_comm _ 2]
      have hdiv : b - 1 ≤ ((e - high_fixedPoints e) / 2 - 1) / (h / 2 + k / 2) := by
        apply (Nat.le_div_iff_mul_le hH).mpr
        rw [Nat.mul_comm]
        omega
      have hpos := R.rank_pos
      omega
  by_cases hspecial : (e = 8 ∨ e = 9) ∧ 6 ≤ h + k
  · simpa [shortRank, hspecial] using (R.short hspecial.1 hspecial.2).le
  · simpa only [shortRank, high_fixedPoints, ite_eq_right hspecial] using le_min hfull' hhalf

/-- A bounded-pair branch caps the shorter window. The other branch
carries the full and half growing-order estimates of the same word. -/
theorem high_short_or_growing (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    {c : Cell} (hc : c.Contains s a) (ha : 0 < a) (hsize : (c.size : ℝ) * a ≤ s)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi)
    {i j h k : ℕ} {cap : ℚ} (hcheck : shortOK c i j h k cap = true) :
    let m := fun n : ℕ => windowMass P a (s - (n : ℝ) * a)
    m j ≤ (cap : ℝ) ∨ ((h : ℝ) * m i + (k : ℝ) * m j ≤ a ∧
      ((h / 2 : ℕ) : ℝ) * m i + ((k / 2 : ℕ) : ℝ) * m j ≤ a / 2) := by
  dsimp only
  simp only [shortOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hfit, htail⟩, hsmall⟩ := hcheck
  obtain ⟨hij, hj, hh, hk, hb⟩ := high_pair_fits hc hz₀ hz₁ hfit
  have hhost := high_slot_ge hc ha.le hsize hj
  have hnest : s - (j : ℝ) * a ≤ s - (i : ℝ) * a := by
    linarith [mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ j by exact_mod_cast hij.le) ha.le]
  rcases high_mixedWord hP h4620 ha hhost hnest hh hk hb with hlow | ⟨e, r, b, R, -, hpack, -⟩
  · exact Or.inr hlow
  left
  have hW := high_host_le hc hz₀ hz₁ j
  have hW₀ := (le_min ha.le (by linarith : 0 ≤ s - (j : ℝ) * a - a)).trans hW
  have heR : (0 : ℝ) < e := by exact_mod_cast R.order_pos
  have hpack' := hpack.trans (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg b))
  apply (mul_le_mul_iff_of_pos_right heR).mp
  rcases lt_or_ge e 128 with he | he
  · have heMem : e ∈ List.range' 1 127 := List.mem_range'_1.mpr ⟨R.order_pos, by omega⟩
    have htest := hsmall e heMem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at htest
    have hcap := Rat.cast_le (K := ℝ).mpr (htest.resolve_left R.order_omits)
    push_cast at hcap
    have hbr : (b : ℝ) ≤ shortRank h k e := by exact_mod_cast R.short_le hh hk
    linarith only [hpack', hcap, mul_le_mul_of_nonneg_right hbr hW₀]
  · have hp : (0 : ℝ) < (h : ℝ) + k := by positivity
    have hH : 2 ≤ (h : ℝ) + k := by exact_mod_cast (by omega : 2 ≤ h + k)
    have hmono := Nat.mul_le_mul_left h (Nat.sub_le_sub_right R.rank_nested 1)
    have hr := R.full
    have hmul : (h + k) * (b - 1) + (h + k) = (h + k) * b := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel R.rank_pos]
    have hrank : (h + k) * b + 2 ≤ e + (h + k) := by
      rw [Nat.add_mul] at hmul
      omega
    have hrankR : ((h : ℝ) + k) * b + 2 ≤ e + ((h : ℝ) + k) := by exact_mod_cast hrank
    have hlarge : (128 : ℝ) ≤ e := by exact_mod_cast he
    let f := (1 + 126 / ((h : ℝ) + k)) / 128
    have hf : (b : ℝ) ≤ e * f := by
      have hform : f * ((h : ℝ) + k) = (((h : ℝ) + k) + 126) / 128 := by
        dsimp [f]
        field_simp
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc, hform]
      have hx := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (h : ℝ) + k - 2 by linarith)
      nlinarith only [hrankR, hx]
    have hcap := Rat.cast_le (K := ℝ).mpr htail
    push_cast at hcap
    linarith only [hpack', mul_le_mul_of_nonneg_right hf hW₀,
      mul_le_mul_of_nonneg_left (show f * (c.hostBound j : ℝ) ≤ cap by exact hcap) heR.le]

/-- A checked four-plus-one row bounds the four top slots and one shorter slot. -/
theorem high_mixed41_row (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    {c : Cell} (hc : c.Contains s a) (ha : 0 < a) (hsize : (c.size : ℝ) * a ≤ s)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha' : 1 / 40 ≤ a) (hexcess : bound s < P s)
    {j : ℕ} {ratio cap : ℚ} (hcheck : mixed41OK c j ratio cap = true) :
    4 * windowMass P a s + windowMass P a (s - (j : ℝ) * a) ≤ (cap : ℝ) := by
  simp only [mixed41OK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hfit, hbase⟩, hratio⟩, hsmall⟩ := hcheck
  obtain ⟨-, hj, -, -, hbudget⟩ := high_pair_fits hc hz₀ hz₁ hfit
  have hbudget' : (4 : ℝ) * s + 1 * (s - (j : ℝ) * a) < 1 + a := by simpa using hbudget
  have hu := high_slot_ge hc ha.le hsize hj
  have hnest : s - (j : ℝ) * a ≤ s := sub_le_self _ (by positivity)
  have hA := high_scale_le hc hz₁.le
  have hA₀ := ha.le.trans hA
  have hratio₀ : 0 ≤ (ratio : ℝ) := by exact_mod_cast hbase.1
  have hratio₁ : (ratio : ℝ) ≤ 1 := by exact_mod_cast hbase.2.1
  have htail := Rat.cast_le (K := ℝ).mpr hbase.2.2
  push_cast at htail
  have hclip : min a (s - (j : ℝ) * a - a) ≤ (ratio : ℝ) * a := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hratio
    rcases hratio with rfl | hratio
    · simp
    · have hw := Cell.affine_le hratio hc hz₀ hz₁
      push_cast [Affine.val] at hw
      exact (min_le_right _ _).trans (by linarith only [hw])
  obtain hlow | ⟨e, r, b, R, htop, hshort, hfloor⟩ :=
    high_mixedWord hP h4620 ha hu hnest (h := 4) (k := 1) (by decide) (by decide)
      (by simpa using hbudget')
  · have hlow' := hlow.1
    push_cast at hlow'
    linarith only [hlow', hA, htail, mul_nonneg (show (0 : ℝ) ≤ 131 / 128 - 1 by norm_num) hA₀]
  have he₀ : 0 < (e : ℝ) := by exact_mod_cast R.order_pos
  have he₆₄ := hfloor hs hs' ha' hexcess (by decide)
  have hrb : 4 * r + b ≤ e + 3 := by
    have hr₁ := R.rank_nested
    have hb₁ := R.rank_pos
    have hfull := R.full
    omega
  have hhalf : 4 * r + (2 - e % 2) ≤ e + 2 := by
    have hh := R.half (by decide)
    have hr₀ := R.rank_nested
    have hb₀ := R.rank_pos
    unfold high_fixedPoints at hh
    omega
  have htop' := htop.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
  have hshort' := hshort.trans (mul_le_mul_of_nonneg_left hclip (Nat.cast_nonneg b))
  have hn : (4 : ℝ) * r + b * (ratio : ℝ) ≥ 0 := by positivity
  have hm := mul_le_mul_of_nonneg_left hA hn
  have hcost : ((4 : ℝ) * r + b * (ratio : ℝ)) * (c.scaleHi : ℝ) ≤ e * cap := by
    rcases lt_or_ge e 128 with he | he
    · have hemem : e ∈ List.range' 64 64 := List.mem_range'_1.mpr ⟨he₆₄, by omega⟩
      have hrmem : r ∈ List.range' 1 e := List.mem_range'_1.mpr
        ⟨R.rank_pos.trans R.rank_nested, by have := R.rank_pos; omega⟩
      have hloop := hsmall e hemem
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hloop
      have hrc := hloop.resolve_left R.order_omits r hrmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hrc
      have hrank : 4 * r + 1 ≤ e + 3 ∧ 4 * r + (2 - e % 2) ≤ e + 2 :=
        ⟨by have := R.rank_pos; omega, hhalf⟩
      have htest := hrc.resolve_left (fun hbad => hbad hrank)
      have hcap : ((4 : ℝ) * r + ((min r (e + 3 - 4 * r) : ℕ) : ℝ) * (ratio : ℝ)) *
          (c.scaleHi : ℝ) ≤ (e : ℝ) * (cap : ℝ) := by exact_mod_cast htest
      have hbr : (b : ℝ) ≤ (min r (e + 3 - 4 * r) : ℕ) := by
        exact_mod_cast le_min R.rank_nested (show b ≤ e + 3 - 4 * r by omega)
      have hmul := mul_le_mul_of_nonneg_right hbr hratio₀
      exact (mul_le_mul_of_nonneg_right (add_le_add (le_refl (4 * (r : ℝ))) hmul) hA₀).trans hcap
    · have heR : (128 : ℝ) ≤ e := by exact_mod_cast he
      have hrR : (4 : ℝ) * r + b ≤ e + 3 := by exact_mod_cast hrb
      have hmul := mul_le_mul_of_nonneg_left hratio₁ (Nat.cast_nonneg (α := ℝ) b)
      have hr₁ : (4 : ℝ) * r + b * (ratio : ℝ) ≤ e * (131 / 128) := by
        linarith only [heR, hrR, hmul]
      linarith only [mul_le_mul_of_nonneg_right hr₁ hA₀,
        mul_le_mul_of_nonneg_left htail he₀.le]
  apply (mul_le_mul_iff_of_pos_right he₀).mp
  linarith only [htop', hshort', hm, hcost]

end Erdos361.Row25
