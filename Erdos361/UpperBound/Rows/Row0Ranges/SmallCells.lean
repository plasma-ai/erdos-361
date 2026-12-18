module

public import Erdos361.Certificates.Row0SmallCells.Rows
public import Erdos361.UpperBound.Rows.Row0Ranges.Assembly
import Erdos361.Certificates.Row0SmallCells.Cover
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0Ranges.CellRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 0 for minima in `[1/250, 11/1000]`

One certificate covers the natural, middle and upper small-scale cells. Let `x` be the least
positive member, of scale `a`, and cut the prefix through `7/30` into the bins
`(7/30 - (i + 1) a, 7/30 - i a]`. A run of `p` bins from bin `i` is the window of the actual
period `p x` through `7/30 - i a`, so the bin masses satisfy the rows of the cell of `a`
(`smallCells_rowsHold`), and the certificate bounds their total `P(7/30)` by `1/30`
(`smallCells_scaled`). -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0Ranges

open Certificates.Row0SmallCells Shared
open Certificates.SmallScale (anchor benchmark height inclusion)

/-- A positive multiple of an actual period is an actual period. -/
private theorem actualPeriod_padded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x : ℕ → ℕ}
    {a : ℝ} (hx : IsActualPeriod U S x a) {p : ℕ} (hp : 0 < p) :
    IsActualPeriod U S (fun n => p * x n) (p * a) := by
  refine ⟨hx.mem.mono fun n hn => ?_, ?_, mul_pos (by exact_mod_cast hp) hx.pos⟩
  · simpa using (S n).nsmul_mem hn p
  · refine (hx.tendsto.const_mul (p : ℝ)).congr fun n => ?_
    push_cast
    ring

/-- A run of `p` bins from bin `i` is the window of the period `p a` through `7/30 - i a`. -/
private theorem sum_bins (P : ℝ → ℝ) (a : ℝ) (p i : ℕ) :
    ∑ z ∈ Finset.range p, windowMass P a (7 / 30 - ((i + z : ℕ) : ℝ) * a) =
      windowMass P (p * a) (7 / 30 - i * a) := by
  rw [windowMass, ← sum_windowMass_range P a (7 / 30 - i * a) p]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  push_cast
  ring

/-- **The rows of a cell from `1/250`.** Under strict excess on multiples of `60060`, with the
least positive member of scale `a ∈ [1/250, 7/30]` in a cell `[l, r]` with
`(⌈S/l⌉ - 2) r ≤ S`, the bin masses `m i = Z_a(7/30 - i a)` satisfy every admissible row of the
cell. -/
theorem smallCells_rowsHold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) (ha₀ : 1 / 250 ≤ a) (ha₁ : a ≤ 7 / 30) {l r : ℚ}
    (hl : 0 < l) (hla : (l : ℝ) ≤ a) (har : a ≤ r)
    (hbins : ((binCount l - 1 : ℕ) : ℚ) * r ≤ anchor) :
    RowsHold l r (fun i => windowMass P a (7 / 30 - i * a)) := by
  have ha : 0 < a := by linarith
  have hx : IsActualPeriod U S (fun n => leastPositive (S n)) a :=
    leastPositive_actualPeriod hP ha
  obtain ⟨hmono, hlip, hbnd⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile hx
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hbins' : ((binCount l - 1 : ℕ) : ℝ) * r ≤ 7 / 30 := by
    have := (Rat.cast_le (K := ℝ)).mpr hbins
    push_cast [anchor] at this
    exact this
  -- The tops of the bins are nonnegative and at most their values at `l`.
  have hheight (i : ℕ) (hi : i < binCount l) :
      0 ≤ 7 / 30 - (i : ℝ) * a ∧ 7 / 30 - (i : ℝ) * a ≤ (height l i : ℝ) := by
    have hi' : (i : ℝ) ≤ ((binCount l - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i ≤ binCount l - 1)
    have h₁ := mul_le_mul_of_nonneg_left har (Nat.cast_nonneg (α := ℝ) i)
    have h₂ := mul_le_mul_of_nonneg_right hi' hr0
    have h₃ := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg (α := ℝ) i)
    refine ⟨by linarith, ?_⟩
    simp only [height, anchor]
    push_cast
    linarith
  -- Every bin of the cell lies above `(i + 1) l < 7/30`.
  have hsite (i : ℕ) (hi : i < binCount l) : ((i : ℝ) + 1) * l < 7 / 30 := by
    have h₁ : i + 1 < ⌈anchor / l⌉₊ := by
      unfold binCount at hi
      omega
    have h₂ := Nat.lt_ceil.mp h₁
    rw [lt_div_iff₀ hl] at h₂
    have := (Rat.cast_lt (K := ℝ)).mpr h₂
    push_cast [anchor] at this
    exact this
  -- A bin holds at most its top less the least member.
  have hZ (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale z hz
  have hsub (t : ℝ) : windowMass P a t ≤ max 0 (t - a) := by
    rcases le_total t a with hta | hat
    · unfold windowMass
      rw [hZ t hta, hZ (t - a) (by linarith), sub_zero]
      exact le_max_left _ _
    · have h₁ := hlip a t hat
      have h₂ : windowMass P a a = 0 := by
        unfold windowMass
        rw [hZ a le_rfl, hZ (a - a) (by linarith), sub_zero]
      rw [h₂] at h₁
      exact le_max_of_le_right (by linarith)
  intro row hrow
  cases row with
  | site i =>
    simp only [Row.value, Row.bound, anchor]
    have h₁ := hsite i hrow
    have h₂ := mul_le_mul_of_nonneg_left hla (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
    push_cast
    refine le_min ((hbnd _).2.trans har) ((hsub _).trans (max_le (by linarith) ?_))
    linarith
  | mono i =>
    simp only [Row.value, Row.bound, Rat.cast_zero]
    refine sub_nonpos.mpr (hmono ?_)
    push_cast
    linarith
  | pure p i h lower =>
    obtain ⟨hp, hi, hh, hbud, hfloor⟩ := hrow
    obtain ⟨h0, hle⟩ := hheight i hi
    simp only [Row.value, Row.bound]
    rw [sum_bins]
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hfloor' : lower = 8 ∨ lower = 64 ∧ 7 / 30 - (i : ℝ) * a = 7 / 30 ∧ 4 ≤ h ∧
        (p : ℝ) * a ≤ 4 * a ∧ 1 / 250 ≤ a ∧ a ≤ 7 / 30 := by
      rcases hfloor with h8 | ⟨h64, hi0, hh4, hp4⟩
      · exact Or.inl h8
      · have hp4' : (p : ℝ) ≤ 4 := by exact_mod_cast hp4
        exact Or.inr ⟨h64, by simp [hi0], hh4,
          mul_le_mul_of_nonneg_right hp4' ha.le, ha₀, ha₁⟩
    have hw := wordRow_le_cap (k := 0) (I := 0) (t₂ := 0) (v := 0) (l := p * l) hP hdiv hexcess
      (actualPeriod_padded hx hp) (by omega) (by omega) h0 le_rfl (by simpa using h0)
      (by
        have hb : (h : ℝ) * height l i < 1 + p * l := by exact_mod_cast hbud
        have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) h)
        have := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg (α := ℝ) p)
        push_cast
        linarith) hle (by simp) (mul_pos (by exact_mod_cast hp) hl)
      (by push_cast; exact mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg _)) hfloor'
    have hcap := (Rat.cast_le (K := ℝ)).mpr
      (high_le_wordCap lower false (height l i) 0 (p * l) h 0 0)
    push_cast at hw hcap ⊢
    have hc0 : (0 : ℝ) ≤ wordCap lower false (height l i) 0 (p * l) h 0 0 := by
      have : (0 : ℝ) ≤ ((h : ℝ) + 0 - 2) / 144 := div_nonneg (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left har (by linarith : (0 : ℝ) ≤ p)) hc0
    rw [le_div_iff₀ (by linarith)]
    linarith
  | phys p i =>
    obtain ⟨hp, hi, hbud⟩ := hrow
    obtain ⟨h0, hle⟩ := hheight i hi
    simp only [Row.value, Row.bound]
    rw [sum_bins]
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hw := physRow_le (u := height l i) (l := p * l) (ŷ := p * r) hP hdiv hexcess
      (actualPeriod_padded hx hp) h0
      (by
        have hb : (8 : ℝ) * height l i < 1 + p * l := by exact_mod_cast hbud
        have := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg (α := ℝ) p)
        linarith) hle (mul_pos (by exact_mod_cast hp) hl)
      (by push_cast; exact mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg _))
      (by push_cast; exact mul_le_mul_of_nonneg_left har (Nat.cast_nonneg _))
    have hcap := (Rat.cast_le (K := ℝ)).mpr
      (high_le_wordCap 8 true (height l i) 0 (p * l) 8 0 0)
    push_cast at hw hcap ⊢
    refine hw.trans (max_le_max ?_ le_rfl)
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hc0 : (0 : ℝ) ≤ wordCap 8 true (height l i) 0 (p * l) 8 0 0 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left har (by linarith)) hc0
  | pair p i j h k lower =>
    obtain ⟨hp, hij, hj, hh, hk, hbud, hfloor⟩ := hrow
    obtain ⟨hi0, hile⟩ := hheight i (by omega)
    obtain ⟨hj0, hjle⟩ := hheight j hj
    simp only [Row.value, Row.bound]
    rw [sum_bins, sum_bins]
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    -- The short prefix nests `min(k, I)` times in the long one.
    have hnest : ((min k (inclusion l r i j) : ℕ) : ℝ) * (7 / 30 - j * a) ≤ 7 / 30 - i * a := by
      have hji : (7 / 30 : ℝ) - j * a ≤ 7 / 30 - i * a := by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij.le
        nlinarith
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hj0).trans ?_
      unfold inclusion
      rcases le_total ⌊(anchor - i * r) / height l j⌋₊ 1 with hF | hF
      · rw [max_eq_left hF, Nat.cast_one, one_mul]
        exact hji
      rw [max_eq_right hF]
      set F := ⌊(anchor - i * r) / height l j⌋₊ with hFdef
      have hq : (1 : ℚ) ≤ (anchor - i * r) / height l j := Nat.floor_pos.mp hF
      have hhj0 : (0 : ℚ) ≤ height l j := by exact_mod_cast hj0.trans hjle
      have hhj : 0 < height l j := lt_of_le_of_ne hhj0 fun h0 => by
        rw [← h0, div_zero] at hq
        norm_num at hq
      have hFq : (F : ℚ) * height l j ≤ anchor - i * r :=
        calc (F : ℚ) * height l j ≤ (anchor - i * r) / height l j * height l j :=
              mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) hhj.le
          _ = anchor - i * r := div_mul_cancel₀ _ hhj.ne'
      have hFqR := (Rat.cast_le (K := ℝ)).mpr hFq
      push_cast [anchor] at hFqR
      have := mul_le_mul_of_nonneg_left hjle (Nat.cast_nonneg (α := ℝ) F)
      have := mul_le_mul_of_nonneg_left har (Nat.cast_nonneg (α := ℝ) i)
      linarith
    have hfloor' : lower = 8 ∨ lower = 64 ∧ 7 / 30 - (i : ℝ) * a = 7 / 30 ∧ 4 ≤ h ∧
        (p : ℝ) * a ≤ 4 * a ∧ 1 / 250 ≤ a ∧ a ≤ 7 / 30 := by
      rcases hfloor with h8 | ⟨h64, hi0, hh4, hp4⟩
      · exact Or.inl h8
      · have hp4' : (p : ℝ) ≤ 4 := by exact_mod_cast hp4
        exact Or.inr ⟨h64, by simp [hi0], hh4,
          mul_le_mul_of_nonneg_right hp4' ha.le, ha₀, ha₁⟩
    have hw := wordRow_le_cap (l := p * l) hP hdiv hexcess (actualPeriod_padded hx hp) hh
      (by omega) hi0 hj0 hnest
      (by
        have hb : (h : ℝ) * height l i + k * height l j < 1 + p * l := by exact_mod_cast hbud
        have := mul_le_mul_of_nonneg_left hile (Nat.cast_nonneg (α := ℝ) h)
        have := mul_le_mul_of_nonneg_left hjle (Nat.cast_nonneg (α := ℝ) k)
        have := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg (α := ℝ) p)
        linarith) hile hjle (mul_pos (by exact_mod_cast hp) hl)
      (by push_cast; exact mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg _)) hfloor'
    have hcap := (Rat.cast_le (K := ℝ)).mpr
      (high_le_wordCap lower false (height l i) (height l j) (p * l) h k (inclusion l r i j))
    push_cast at hw hcap ⊢
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hc0 : (0 : ℝ) ≤
        wordCap lower false (height l i) (height l j) (p * l) h k (inclusion l r i j) := by
      have : (0 : ℝ) ≤ ((h : ℝ) + k - 2) / 144 := div_nonneg (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left har (by linarith : (0 : ℝ) ≤ p)) hc0
    linarith

/-- **Row 0 on `[1/250, 11/1000]`** covers the natural, middle and upper small-scale cells.
On multiples of `60060`, a submonoid omitting `n` whose least positive member has scale in
`[1/250, 11/1000]` has at most `(1/30 + o(1)) n` positive members through `7n/30`. -/
theorem smallCells_scaled : Range (1 / 250) (11 / 1000) := by
  classical
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hexcess => ?_
  have ha : 0 < a := by linarith
  obtain ⟨l, r, hl, hla, har, hbins, hcell⟩ := smallCells_cover haLo haHi
  have hrows := smallCells_rowsHold hP (hS.mono fun _ h => h.1) hexcess haLo (by linarith) hl
    hla har hbins
  obtain ⟨-, -, hbnd⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP ha)
  have hsum := hcell _ (fun i => (hbnd _).1) hrows
  -- The bins fill the prefix through `7/30` above the least member.
  have hN : (7 / 30 : ℝ) - (binCount l : ℝ) * a ≤ a := by
    have h₁ : anchor / l ≤ ((binCount l + 1 : ℕ) : ℚ) := by
      have hpos : 0 < ⌈anchor / l⌉₊ := Nat.ceil_pos.mpr (div_pos (by norm_num [anchor]) hl)
      unfold binCount
      rw [Nat.sub_add_cancel hpos]
      exact Nat.le_ceil _
    rw [div_le_iff₀ hl] at h₁
    have h₂ := (Rat.cast_le (K := ℝ)).mpr h₁
    push_cast [anchor] at h₂
    have := mul_le_mul_of_nonneg_left hla (by positivity : (0 : ℝ) ≤ (binCount l : ℝ) + 1)
    linarith
  beta_reduce at hsum
  rw [sum_windowMass_range, profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ hN,
    sub_zero] at hsum
  simp only [benchmark] at hsum
  push_cast at hsum
  linarith

end Erdos361.Row0Ranges
