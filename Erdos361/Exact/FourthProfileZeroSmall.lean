module

public import Erdos361.Exact.FourthProfileZeroData
import Erdos361.Exact.FourthProfileZeroSmallCover
import Erdos361.Exact.FourthProfileZeroSmallFees
import all Erdos361.UpperBound.Rows.Row0Ranges.CellRows
import all Erdos361.UpperBound.Rows.Row0Ranges.SmallCells
import all Erdos361.UpperBound.Rows.Row0Ranges.SmallRows
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0Ranges.Physical
import Erdos361.UpperBound.Rows.Row0Ranges.WordRanks
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Excluding small minima at seven thirtieths

Up to `1/250` a multiple of the least positive member puts its
scale in the padded cells. Above `1/250` a run of `p` bins uses
the period `p x`. When a word contains four copies of the full
prefix and `p ≤ 4`, its quotient order is at least 64 by the census.
The conductor exclusions pay the fees in both families.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0Ranges

open Shared
open Reciprocal (FourthZeroData)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

section Padded

open Certificates.SmallScale

private theorem padded_word (D : FourthZeroData U S P a)
    {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {h k I : ℕ} (hh : 1 ≤ h) (hhk : 2 ≤ h + k) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hnest : ((min k I : ℕ) : ℝ) * t₂ ≤ t₁) (hbudget : h * t₁ + k * t₂ < 1 + y) {u v l : ℚ}
    (hu : t₁ ≤ u) (hv : t₂ ≤ v) (hl : 0 < l) (hly : l ≤ y) :
    h * windowMass P y t₁ + k * windowMass P y t₂ ≤ y * allowed u v l h k I := by
  have hy : 0 < y := hY.pos
  refine wordRow_reduce D.hP D.hd hY hh hhk ht₁ ht₂ hnest hbudget ?_ fun e₀ horders hfacts => ?_
  · -- Large orders: at most `1 + (h + k - 2)/144` periods.
    have hcap : ((1 + ((h : ℚ) + k - 2) / 144 : ℚ) : ℝ) ≤ allowed u v l h k I :=
      (Rat.cast_le (K := ℝ)).mpr (high_le_allowed u v l h k I)
    push_cast at hcap
    exact mul_le_mul_of_nonneg_left hcap hy.le
  obtain ⟨n₀, -, -, hen₀, h60₀, -⟩ := hfacts.exists
  have hdvd : ¬ e₀ ∣ 60060 := fun hd => hen₀ (dvd_trans hd h60₀)
  -- The ranks at the fixed order, and the certificate's normalized rank there.
  obtain ⟨R, hR, hterm⟩ : ∃ R : ℕ, (∀ᶠ n in U, h * (rowResidues (S n) e₀ ⌊t₁ * n⌋₊).card +
      k * (rowResidues (S n) e₀ ⌊t₂ * n⌋₊).card ≤ R) ∧
      ((R : ℚ) - orderFee u v l h k e₀) / e₀ ≤ allowed u v l h k I := by
    by_cases hlit : h = 4 ∧ k = 4 ∧ e₀ ∈ literalOrders
    · obtain ⟨rfl, rfl, hlitE⟩ := hlit
      refine ⟨_, ?_, (literalTerm_eq u v l e₀).symm.le.trans
        (literalTerm_le_allowed hlitE (by simpa [period] using hdvd))⟩
      filter_upwards [hfacts] with n ⟨_, _, _, _, hkn, _⟩
      exact ranks_le_literalRank hkn
    · refine ⟨rankBound e₀ h k I, ?_,
        (orderTerm_eq u v l h k I e₀).symm.le.trans (orderTerm_le_allowed horders)⟩
      filter_upwards [hfacts] with n ⟨_, _, _, _, hkn, hnst, _⟩
      exact ranks_le_rankBound hh (Finset.card_pos.mpr ⟨0, zero_mem_rowResidues _ _ _⟩) hkn
        hnst hlit
  have hlim := fourth_fixed_order D.hP D.hno hY ht₁ ht₂ hu hv hl hly hfacts hR
  have hterm' := (Rat.cast_le (K := ℝ)).mpr hterm
  push_cast at hterm'
  exact hlim.trans (mul_le_mul_of_nonneg_left hterm' hy.le)

/-- **The rows of a small-scale cell**. At equality on multiples
of `60060`, the bin masses `m i = Z_y(7/30 - i y)` of an actual period `y` in a cell `[l, r]`
with `(⌈S/l⌉ - 1) r ≤ S` satisfy every admissible row of the cell. -/
private theorem padded_rows (D : FourthZeroData U S P a)
    {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {l r : ℚ} (hl : 0 < l) (hly : (l : ℝ) ≤ y) (hyr : y ≤ r)
    (hbins : ((binCount l - 1 : ℕ) : ℚ) * r ≤ anchor) :
    RowsHold l r (fun i => windowMass P y (7 / 30 - i * y)) := by
  have ha := D.ha
  obtain ⟨hmono, hlip, hbnd⟩ := windowMassBounds (U : Filter ℕ) S P Y y D.hP.toIsProfile hY
  have hy : 0 < y := hY.pos
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hbins' : ((binCount l - 1 : ℕ) : ℝ) * r ≤ 7 / 30 := by
    have := (Rat.cast_le (K := ℝ)).mpr hbins
    push_cast [anchor] at this
    exact this
  -- The heights inside the cell are nonnegative and at most their values at `l`.
  have hheight (i : ℕ) (hi : i < binCount l) :
      0 ≤ 7 / 30 - (i : ℝ) * y ∧ 7 / 30 - (i : ℝ) * y ≤ (height l i : ℝ) := by
    have hi' : (i : ℝ) ≤ ((binCount l - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i ≤ binCount l - 1)
    have h₁ := mul_le_mul_of_nonneg_left hyr (Nat.cast_nonneg (α := ℝ) i)
    have h₂ := mul_le_mul_of_nonneg_right hi' hr0
    have h₃ := mul_le_mul_of_nonneg_left hly (Nat.cast_nonneg (α := ℝ) i)
    refine ⟨by linarith, ?_⟩
    simp only [height, anchor]
    push_cast
    linarith
  -- A window holds at most its height.
  have hZ0 : windowMass P y 0 = 0 := by
    unfold windowMass
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale 0 ha,
      profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (0 - y) (by linarith), sub_zero]
  have hZle (t : ℝ) (ht : 0 ≤ t) : windowMass P y t ≤ t := by
    have := hlip 0 t ht
    rw [hZ0] at this
    linarith
  intro row hrow
  cases row with
  | site i =>
    obtain ⟨h0, hle⟩ := hheight i hrow
    simp only [Row.value, Row.bound]
    push_cast
    exact le_min ((hbnd _).2.trans hyr) ((hZle _ h0).trans hle)
  | mono i =>
    simp only [Row.value, Row.bound, Rat.cast_zero]
    refine sub_nonpos.mpr (hmono ?_)
    push_cast
    linarith
  | pure i h =>
    obtain ⟨hi, hh, hbud⟩ := hrow
    obtain ⟨h0, hle⟩ := hheight i hi
    simp only [Row.value, Row.bound]
    have hA := high_le_allowed (height l i) 0 l h 0 0
    simp only [Nat.cast_zero, add_zero] at hA
    rcases eq_or_lt_of_le hh with rfl | hh2
    · -- One slot: two slots of the same window take at most one period.
      have h2 := twoSlots (U : Filter ℕ) S P a Y y D.hP hY _ _ h0 h0
        (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hy.le])
      have hA' : (143 / 144 : ℝ) ≤ allowed (height l i) 0 l 1 0 0 := by
        have h' : (143 / 144 : ℚ) ≤ allowed (height l i) 0 l 1 0 0 := by
          norm_num at hA
          linarith
        have := (Rat.cast_le (K := ℝ)).mpr h'
        push_cast at this
        exact this
      have := mul_le_mul_of_nonneg_left hA' hr0
      push_cast
      linarith
    · have h2 : 2 ≤ h := hh2
      have hA0 : (0 : ℝ) ≤ allowed (height l i) 0 l h 0 0 := by
        have h2' : (2 : ℚ) ≤ h := by exact_mod_cast h2
        have : (0 : ℚ) ≤ allowed (height l i) 0 l h 0 0 := le_trans (by linarith) hA
        exact_mod_cast this
      have hw := padded_word (k := 0) (I := 0) (t₂ := 0) (v := 0) D hY hh
        (by omega) h0 le_rfl (by simpa using h0) (by
          have hb : (h : ℝ) * height l i < 1 + l := by exact_mod_cast hbud
          have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) h)
          push_cast
          linarith) hle (by simp) hl hly
      simp only [Nat.cast_zero, zero_mul, add_zero] at hw
      have := mul_le_mul_of_nonneg_right hyr hA0
      push_cast
      rw [le_div_iff₀ (by exact_mod_cast hh)]
      linarith
  | pair i j h k =>
    obtain ⟨hij, hj, hh, hk, hbud⟩ := hrow
    obtain ⟨hi0, hile⟩ := hheight i (by omega)
    obtain ⟨hj0, hjle⟩ := hheight j hj
    simp only [Row.value, Row.bound]
    -- The short prefix nests `min(k, I)` times in the long one.
    have hnest : ((min k (inclusion l r i j) : ℕ) : ℝ) * (7 / 30 - j * y) ≤ 7 / 30 - i * y := by
      have hji : (7 / 30 : ℝ) - j * y ≤ 7 / 30 - i * y := by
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
      have := mul_le_mul_of_nonneg_left hyr (Nat.cast_nonneg (α := ℝ) i)
      linarith
    have hbud' : (h : ℝ) * (7 / 30 - i * y) + k * (7 / 30 - j * y) < 1 + y := by
      have hb : (h : ℝ) * height l i + k * height l j < 1 + l := by exact_mod_cast hbud
      have := mul_le_mul_of_nonneg_left hile (Nat.cast_nonneg (α := ℝ) h)
      have := mul_le_mul_of_nonneg_left hjle (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have hw := padded_word D hY hh (by omega) hi0 hj0 hnest hbud' hile hjle hl hly
    have hA0 : (0 : ℝ) ≤ allowed (height l i) (height l j) l h k (inclusion l r i j) := by
      have hA := high_le_allowed (height l i) (height l j) l h k (inclusion l r i j)
      have hh' : (1 : ℚ) ≤ h := by exact_mod_cast hh
      have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
      have : (0 : ℚ) ≤ allowed (height l i) (height l j) l h k (inclusion l r i j) :=
        le_trans (by linarith) hA
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hyr hA0
    push_cast
    linarith

theorem fourth_padded (D : FourthZeroData U S P a) (haHi : a ≤ 1 / 250) : False := by
  classical
  have hP := D.hP
  have hS := D.hS
  have ha := D.ha
  have hU := hP.le_atTop
  set x : ℕ → ℕ := fun n => leastPositive (S n) with hx
  -- The padded period lies strictly above `n / 500` when `x` is smaller.
  set Y : ℕ → ℕ := fun n => if n ≤ 500 * x n then x n else (n / (500 * x n) + 1) * x n
    with hYdef
  have hYmem : ∀ᶠ n in U, Y n ∈ S n := by
    filter_upwards [hS] with n ⟨_, hx0⟩
    have hxS : x n ∈ S n := leastPositive_mem_of_pos hx0
    simp only [hYdef]
    split_ifs
    · exact hxS
    · simpa only [smul_eq_mul] using (S n).nsmul_mem hxS (n / (500 * x n) + 1)
  -- Its scale lies in `[1/500, max(x/n, 1/250)]`.
  have hYbounds : ∀ᶠ n in U, 1 / 500 ≤ (Y n : ℝ) / n ∧
      (Y n : ℝ) / n ≤ max ((x n : ℝ) / n) (1 / 250) := by
    filter_upwards [hS, hU (eventually_gt_atTop 0)] with n ⟨_, hx0⟩ hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    simp only [hYdef]
    split_ifs with hnx
    · have : (n : ℝ) ≤ 500 * x n := by exact_mod_cast hnx
      refine ⟨?_, le_max_left _ _⟩
      rw [le_div_iff₀ hn']
      linarith
    · set q := n / (500 * x n) with hq
      have hlo : n < 500 * x n * (q + 1) := by
        have := Nat.lt_mul_div_succ n (Nat.mul_pos (by norm_num : 0 < 500) hx0)
        rwa [← hq] at this
      have hhi : 500 * x n * q ≤ n := by
        have := Nat.mul_div_le n (500 * x n)
        rwa [← hq] at this
      have hlo' : (n : ℝ) < 500 * ((q + 1) * x n : ℕ) := by
        push_cast
        have : ((n : ℕ) : ℝ) < ((500 * x n * (q + 1) : ℕ) : ℝ) := by exact_mod_cast hlo
        push_cast at this
        linarith
      have hhi' : (500 : ℝ) * x n * q ≤ n := by exact_mod_cast hhi
      have hxn : (500 : ℝ) * x n < n := by exact_mod_cast (by omega : 500 * x n < n)
      refine ⟨?_, le_trans ?_ (le_max_right _ _)⟩
      · rw [le_div_iff₀ hn']
        linarith
      · rw [div_le_iff₀ hn']
        push_cast
        linarith
  have hscale : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hxle : ∀ᶠ n in U, (x n : ℝ) / n ≤ 1 / 250 + 1 :=
    (hscale.eventually (gt_mem_nhds (by linarith : a < 1 / 250 + 1))).mono fun _ h => h.le
  obtain ⟨y, hy₁, -, hYlim⟩ := boundedTendsto U (fun n => (Y n : ℝ) / n) (1 / 500) (1 / 250 + 1)
    (by
      filter_upwards [hYbounds, hxle] with n hn hxn
      exact ⟨hn.1, hn.2.trans (max_le hxn (by norm_num))⟩)
  have hy₂ : y ≤ 1 / 250 := by
    have := le_of_tendsto_of_tendsto hYlim (hscale.max tendsto_const_nhds)
      (hYbounds.mono fun _ h => h.2)
    rwa [max_eq_right haHi] at this
  have hY : IsActualPeriod U S Y y := ⟨hYmem, hYlim, by linarith⟩
  -- The cell of the certificate and its rows.
  obtain ⟨l, r, hl, -, hly, hyr, hbins, hcell⟩ := smallScale_strict_cover hy₁ hy₂
  have hrows := padded_rows D hY hl hly hyr hbins
  obtain ⟨-, -, hbnd⟩ := windowMassBounds (U : Filter ℕ) S P Y y hP.toIsProfile hY
  have hsum := hcell _ (fun i => (hbnd _).1) hrows
  -- The windows of the cell fill the prefix through `7/30`.
  have hN : (7 / 30 : ℝ) ≤ (binCount l : ℝ) * y := by
    have h₁ : anchor / l ≤ (binCount l : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ hl] at h₁
    have h₂ : (7 / 30 : ℝ) ≤ (binCount l : ℝ) * l := by
      have := (Rat.cast_le (K := ℝ)).mpr h₁
      push_cast [anchor] at this
      exact this
    nlinarith [mul_le_mul_of_nonneg_left hly (Nat.cast_nonneg (α := ℝ) (binCount l))]
  beta_reduce at hsum
  rw [sum_windowMass_range, profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    (7 / 30 - (binCount l : ℝ) * y) (by linarith), sub_zero] at hsum
  simp only [benchmark] at hsum
  push_cast at hsum
  linarith only [hsum, D.hm]

end Padded

section Grouped

open Certificates.Row0SmallCells
open Certificates.SmallScale (orders anchor benchmark height inclusion)

private theorem grouped_order (D : FourthZeroData U S P a)
    {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {h k I : ℕ} (hh : 1 ≤ h) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {u v l : ℚ}
    (hu : t₁ ≤ u) (hv : t₂ ≤ v) (hl : 0 < l) (hly : l ≤ y) {lower : ℕ} {skip : Bool}
    {e₀ : ℕ} (he₀ : e₀ ∈ orders) (hc : counted lower skip e₀ = true)
    (hfacts : ∀ᶠ n : ℕ in U, WordFacts (S n) n (Y n) e₀ h k I ⌊t₁ * n⌋₊ ⌊t₂ * n⌋₊) :
    h * windowMass P y t₁ + k * windowMass P y t₂ ≤ y * wordCap lower skip u v l h k I := by
  have hlim := fourth_fixed_order D.hP D.hno hY ht₁ ht₂ hu hv hl hly hfacts
    (hfacts.mono fun n hn => ranks_le_wordRank hh hn)
  have hterm := (Rat.cast_le (K := ℝ)).mpr
    ((wordTerm_eq u v l h k I e₀).symm.le.trans (wordTerm_le_wordCap he₀ hc))
  push_cast at hterm
  exact hlim.trans (mul_le_mul_of_nonneg_left hterm hY.pos.le)

private theorem grouped_floor (D : FourthZeroData U S P a)
    (ha₀ : 1 / 250 ≤ a) {Y : ℕ → ℕ}
    {y : ℝ} (hY : IsActualPeriod U S Y y) (hya : y ≤ 4 * a) {h k I : ℕ} (hh : 4 ≤ h)
    {t₂ : ℝ} {e₀ : ℕ}
    (hfacts : ∀ᶠ n : ℕ in U,
      WordFacts (S n) n (Y n) e₀ h k I ⌊(7 / 30 : ℝ) * n⌋₊ ⌊t₂ * n⌋₊) :
    64 ≤ e₀ := by
  have h64 := D.hfloorEv (e := fun _ => e₀) ha₀ hY hya (by
      filter_upwards [hfacts] with n ⟨he0, hey, _, _, _, _, hmiss, hap, _⟩
      rw [four_nsmul_add _ _ hh] at hmiss hap
      refine ⟨he0, hey, fun hmem => hmiss (Finset.mem_add.mpr ⟨_, hmem, 0, ?_, add_zero _⟩),
        Shared.Aperiodic.of_add hap⟩
      have hzero (C : Finset (ZMod e₀)) (hC : (0 : ZMod e₀) ∈ C) (m : ℕ) :
          (0 : ZMod e₀) ∈ m • C := by
        simpa using nsmul_mem_nsmul_of_le hC hC (Nat.zero_le m)
      exact Finset.mem_add.mpr ⟨0, hzero _ (zero_mem_rowResidues _ _ _) _, 0,
        hzero _ (zero_mem_rowResidues _ _ _) _, add_zero 0⟩)
  obtain ⟨n, hn⟩ := h64.exists
  exact hn

private theorem grouped_word (D : FourthZeroData U S P a)
    {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {h k I : ℕ} (hh : 1 ≤ h) (hhk : 2 ≤ h + k) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hnest : ((min k I : ℕ) : ℝ) * t₂ ≤ t₁) (hbudget : h * t₁ + k * t₂ < 1 + y) {u v l : ℚ}
    (hu : t₁ ≤ u) (hv : t₂ ≤ v) (hl : 0 < l) (hly : l ≤ y) {lower : ℕ}
    (hfloor : lower = 8 ∨
      lower = 64 ∧ t₁ = 7 / 30 ∧ 4 ≤ h ∧ y ≤ 4 * a ∧ 1 / 250 ≤ a) :
    h * windowMass P y t₁ + k * windowMass P y t₂ ≤ y * wordCap lower false u v l h k I := by
  refine wordRow_reduce D.hP D.hd hY hh hhk ht₁ ht₂ hnest hbudget ?_ fun e₀ he₀ hfacts => ?_
  · -- Large orders: at most `1 + (h + k - 2)/144` periods.
    have hcap := (Rat.cast_le (K := ℝ)).mpr (high_le_wordCap lower false u v l h k I)
    push_cast at hcap
    exact mul_le_mul_of_nonneg_left hcap hY.pos.le
  by_cases hc : lower ≤ e₀
  · exact grouped_order D hY hh ht₁ ht₂ hu hv hl hly he₀
      (by simp [counted, hc]) hfacts
  -- An order below `64` contradicts the strict census at four full slots.
  have he8 := le_of_mem_orders he₀
  rcases hfloor with rfl | ⟨rfl, rfl, hh4, hya, ha₀⟩
  · omega
  · have := grouped_floor D ha₀ hY hya hh4 hfacts
    omega

private theorem grouped_phys (D : FourthZeroData U S P a)
    {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y) {t : ℝ}
    (ht : 0 ≤ t) (hbudget : 8 * t < 1 + y) {u l ŷ : ℚ} (hu : t ≤ u) (hl : 0 < l) (hly : l ≤ y)
    (hyŷ : y ≤ ŷ) :
    windowMass P y t ≤ max (y * wordCap 8 true u 0 l 8 0 0 / 8)
      ((physOrders.foldl (fun R x => max R (physTerm u ŷ x.1 x.2)) 0 : ℚ) : ℝ) := by
  have hy := hY.pos
  set M := max (y * wordCap 8 true u 0 l 8 0 0 / 8)
    ((physOrders.foldl (fun R x => max R (physTerm u ŷ x.1 x.2)) 0 : ℚ) : ℝ) with hM
  have hcapM : y * wordCap 8 true u 0 l 8 0 0 ≤ 8 * M := by
    have := le_max_left (y * wordCap 8 true u 0 l 8 0 0 / 8)
      ((physOrders.foldl (fun R x => max R (physTerm u ŷ x.1 x.2)) 0 : ℚ) : ℝ)
    rw [← hM] at this
    linarith
  suffices h8 : (8 : ℕ) * windowMass P y t + (0 : ℕ) * windowMass P y 0 ≤ 8 * M by
    push_cast at h8
    linarith
  refine wordRow_reduce (I := 0) D.hP D.hd hY (by norm_num) (by norm_num) ht le_rfl
    (by simpa using ht) (by push_cast; linarith) ?_ fun e₀ he₀ hfacts => ?_
  · -- Large orders: at most `1 + 6/144` periods.
    have hcap := (Rat.cast_le (K := ℝ)).mpr (high_le_wordCap 8 true u 0 l 8 0 0)
    push_cast at hcap ⊢
    exact (mul_le_mul_of_nonneg_left hcap hy.le).trans hcapM
  by_cases hphys : e₀ ∈ physOrders.map Prod.fst
  · -- A physical order: use the physical bound.
    obtain ⟨ρ, hmem, hρ1, hrank, hforce⟩ := physOrder_data hphys
    obtain ⟨n₀, he0, -⟩ := hfacts.exists
    have hW := physOrder_le D.hP D.hd hY ht he0 (by norm_num : 2 ≤ 9)
      (hfacts.mono fun n hn => hn.2.1)
      (hfacts.mono fun n hn => hrank _ (by have := hn.2.2.2.2.1; omega)) hforce
    have hterm : windowMass P y t ≤ (physTerm u ŷ e₀ ρ : ℝ) := by
      refine hW.trans ?_
      rw [physTerm_cast]
      have hρ : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
      have he' : (0 : ℝ) < e₀ := by exact_mod_cast he0
      have hyŷ' : y ≤ (ŷ : ℝ) := hyŷ
      push_cast
      refine max_le_max (div_le_div_of_nonneg_right ?_ (by positivity))
        (div_le_div_of_nonneg_right ?_ he'.le)
      · exact mul_le_mul_of_nonneg_left hyŷ' (by linarith)
      · have := mul_le_mul_of_nonneg_left hyŷ' (by linarith : (0 : ℝ) ≤ ρ - 1)
        linarith
    have hfold := (Rat.cast_le (K := ℝ)).mpr
      ((le_foldl_max (fun x => physTerm u ŷ x.1 x.2) physOrders 0).2 _ hmem)
    have := le_max_right (y * wordCap 8 true u 0 l 8 0 0 / 8)
      ((physOrders.foldl (fun R x => max R (physTerm u ŷ x.1 x.2)) 0 : ℚ) : ℝ)
    rw [← hM] at this
    push_cast
    linarith
  · -- Another order: counted by the cap.
    have hc : counted 8 true e₀ = true := by
      have h8 := le_of_mem_orders he₀
      simp only [physOrders, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hphys
      simp [counted, physOrders, h8, hphys]
    have h := grouped_order (lower := 8) (skip := true) (v := 0) D hY
      (by norm_num) ht le_rfl hu (by simp) hl hly he₀ hc hfacts
    push_cast at h ⊢
    linarith

private theorem grouped_rows (D : FourthZeroData U S P a)
    (ha₀ : 1 / 250 ≤ a) {l r : ℚ}
    (hl : 0 < l) (hla : (l : ℝ) ≤ a) (har : a ≤ r)
    (hbins : ((binCount l - 1 : ℕ) : ℚ) * r ≤ anchor) :
    RowsHold l r (fun i => windowMass P a (7 / 30 - i * a)) := by
  have hP := D.hP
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
        (p : ℝ) * a ≤ 4 * a ∧ 1 / 250 ≤ a := by
      rcases hfloor with h8 | ⟨h64, hi0, hh4, hp4⟩
      · exact Or.inl h8
      · have hp4' : (p : ℝ) ≤ 4 := by exact_mod_cast hp4
        exact Or.inr ⟨h64, by simp [hi0], hh4,
          mul_le_mul_of_nonneg_right hp4' ha.le, ha₀⟩
    have hw := grouped_word (k := 0) (I := 0) (t₂ := 0) (v := 0) (l := p * l) D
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
    have hw := grouped_phys (u := height l i) (l := p * l) (ŷ := p * r) D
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
        (p : ℝ) * a ≤ 4 * a ∧ 1 / 250 ≤ a := by
      rcases hfloor with h8 | ⟨h64, hi0, hh4, hp4⟩
      · exact Or.inl h8
      · have hp4' : (p : ℝ) ≤ 4 := by exact_mod_cast hp4
        exact Or.inr ⟨h64, by simp [hi0], hh4,
          mul_le_mul_of_nonneg_right hp4' ha.le, ha₀⟩
    have hw := grouped_word (l := p * l) D (actualPeriod_padded hx hp) hh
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

theorem fourth_grouped (D : FourthZeroData U S P a)
    (haLo : 1 / 250 ≤ a) (haHi : a ≤ 11 / 1000) : False := by
  classical
  have hP := D.hP
  have ha : 0 < a := by linarith
  obtain ⟨l, r, hl, hla, har, hbins, hcell⟩ := smallCells_strict_cover haLo haHi
  have hrows := grouped_rows D haLo hl hla har hbins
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
  linarith only [hsum, D.hm]

end Grouped

end Erdos361.Row0Ranges

namespace Erdos361.Reciprocal

theorem fourth_profile_zero_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : FourthZeroData U S P a) (hu : a ≤ 11 / 1000) : False := by
  rcases le_total a (1 / 250) with ha | ha
  · exact Row0Ranges.fourth_padded D ha
  · exact Row0Ranges.fourth_grouped D ha hu

end Erdos361.Reciprocal
