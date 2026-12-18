module

public import Erdos361.Exact.FourthProfileThirteenBoundedData
import all Erdos361.UpperBound.Rows.Row25.Top
import Erdos361.UpperBound.Rows.Row25.TopQuotients
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Top window at the order-thirteen benchmark -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row25

set_option maxHeartbeats 1000000 in
/-- A window above the quarter cap produces a frozen top quotient.
The integral of its label counts falls strictly below the benchmark. -/
theorem fourth_thirteen_top {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : FourthThirteenData U S P a s)
    (hf : FourthThirteenFloor D) (hbounded : FourthThirteenBounded D)
    (ha : 1 / 40 ≤ a) : windowMass P a s ≤ a / 4 := by
  have hP := D.hP
  have h4620 := D.hS.mono fun _ h => h.1
  have hs := D.hl
  have hs' := D.hr
  have ha' := D.hu
  classical
  by_contra! hw
  have ha0 : 0 < a := by linarith
  have hs0 : 0 ≤ s := by linarith
  have has : a ≤ s := by linarith
  have hbound : P s = 3 / 13 * s - 1 / 52 := D.hm
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha0
  have hE : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop hs0).comp tendsto_natCast_atTop_atTop).mono_left
      hP.le_atTop
  have hR := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx (fun n => ⌊s * n⌋₊) s hE
  -- Above `a/4`, the window holds a fixed factor `1 + κ` more than a quarter of the scale.
  let κ := (4 * windowMass P a s - a) / (2 * a)
  have hκ : 0 < κ := div_pos (by linarith) (by linarith)
  have hκa : (1 + κ) * a < 4 * windowMass P a s := by
    have h : κ * (2 * a) = 4 * windowMass P a s - a := div_mul_cancel₀ _ (by linarith)
    linarith
  have hgap : ∀ᶠ n : ℕ in U, (1 + κ) * ((x n : ℝ) / n) <
      4 * (((rowResidues (S n) (x n) ⌊s * n⌋₊).card : ℝ) / n) := by
    have hlim := (hx.tendsto.const_mul (1 + κ)).sub (hR.const_mul 4)
    filter_upwards [hlim.eventually (gt_mem_nhds (show (1 + κ) * a - 4 * windowMass P a s < 0 by
      linarith))] with n hn
    linarith
  have hx₀ : ∀ᶠ n : ℕ in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha0)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hbudget : ∀ᶠ n : ℕ in U, 4 * ⌊s * n⌋₊ + 1 ≤ n + x n := by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0),
      hx.tendsto.eventually (lt_mem_nhds (show 4 * s - 1 < a by linarith))] with n hn hb
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstrict := (lt_div_iff₀ hn').mp hb
    have hfloor := Nat.floor_le (show 0 ≤ s * n by positivity)
    have h : 4 * ⌊s * n⌋₊ < n + x n := by
      exact_mod_cast (show 4 * (⌊s * n⌋₊ : ℝ) < n + x n by linarith)
    omega
  -- The fourfold top quotient has a bounded order, so it freezes along the ultrafilter.
  have hquot : ∀ᶠ n : ℕ in U, ∃ i : Fin (⌊1 / κ⌋₊ + 1), 0 < (i : ℕ) ∧ (i : ℕ) ∣ x n ∧
      Aperiodic ((rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊) +
        (rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊)) ∧
      (n : ZMod i) ∉ (rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊) +
        (rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊) ∧
      (i : ℕ) < 4 * (rowResidues (S n) i ⌊s * n⌋₊).card ∧
      4 * (rowResidues (S n) i ⌊s * n⌋₊).card ≤ i + 1 ∧
      ∀ z ∈ S n, 4 * ⌊s * n⌋₊ + z + 1 ≤ n + x n → (n : ZMod i) - z ∉
        (rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊) +
          (rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊) := by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0), h4620, hP.omits, hx.mem, hx₀, hbudget,
      hgap] with n hn hdn hmiss hxS hx0 hbud hg
    obtain ⟨e, he, hex, haper, hmiss', hcard, hz⟩ := fourfold_quotient hxS hx0 hmiss hbud
    let _ : NeZero e := ⟨he.ne'⟩
    have hrank := fourfold_rank (zero_mem_rowResidues (S n) e ⌊s * n⌋₊)
      (even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4620).trans hdn)) haper hmiss'
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hx' : (0 : ℝ) < x n := Nat.cast_pos.mpr hx0
    have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
    have hg' : (1 + κ) * (x n : ℝ) < 4 * (rowResidues (S n) (x n) ⌊s * n⌋₊).card := by
      have h := mul_lt_mul_of_pos_right hg hn'
      rwa [mul_assoc, mul_assoc, div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne'] at h
    have hcard' : ((rowResidues (S n) (x n) ⌊s * n⌋₊).card : ℝ) * e ≤
        (rowResidues (S n) e ⌊s * n⌋₊).card * x n := by exact_mod_cast hcard
    have hrank' : 4 * ((rowResidues (S n) e ⌊s * n⌋₊).card : ℝ) ≤ e + 1 := by
      exact_mod_cast hrank
    have h₁ := mul_lt_mul_of_pos_right hg' he'
    have hκxe : 0 < κ * x n * e := by positivity
    have hlow : (x n : ℝ) * e < x n * (4 * (rowResidues (S n) e ⌊s * n⌋₊).card) := by
      linarith
    have hhigh : (x n : ℝ) * (κ * e) < x n * 1 := by
      linarith [mul_le_mul_of_nonneg_right hrank' hx'.le]
    have hκe : (e : ℝ) < 1 / κ :=
      (lt_div_iff₀ hκ).mpr (by linarith [lt_of_mul_lt_mul_left hhigh hx'.le])
    refine ⟨⟨e, Nat.lt_succ_of_le (Nat.le_floor hκe.le)⟩, he, hex, haper, hmiss', ?_, hrank, hz⟩
    show e < 4 * (rowResidues (S n) e ⌊s * n⌋₊).card
    exact_mod_cast lt_of_mul_lt_mul_left hlow hx'.le
  obtain ⟨i, hi⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hquot
  generalize (i : ℕ) = c at hi
  obtain ⟨-, hc0, -⟩ := hi.exists
  let _ : NeZero c := ⟨hc0.ne'⟩
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc0
  -- A11 at the frozen order: `c ≥ 64`.
  have h64 : 64 ≤ c := by
    obtain ⟨-, hn⟩ := (hf ha hx (by linarith : a ≤ 4 * a) (e := fun _ => c)
      (hi.mono fun n h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1⟩)).exists
    exact hn
  obtain ⟨A, b, hAb⟩ := A11.exists_frozenLabels U S s c
  obtain ⟨n₀, ⟨⟨-, -, haperA, hmissA, hcA, hrankA, -⟩, hbn₀, hAn₀⟩, hdn₀⟩ :=
    ((hi.and hAb).and h4620).exists
  rw [hAn₀] at haperA hmissA hcA hrankA
  rw [hbn₀] at hmissA
  have hA0 : (0 : ZMod c) ∈ A := hAn₀ ▸ zero_mem_rowResidues (S n₀) c ⌊s * n₀⌋₊
  -- The labels at order `c` and the labels `B t` reached below `t`.
  obtain ⟨μ, lam, hμ⟩ := exists_labelProfile U hs0 c
  have hmemA (r : ZMod c) (hr : 0 < μ r) : r ∈ A := by
    obtain ⟨m, hm, -⟩ := hμ.least r hr
    obtain ⟨n, hmn, -, hAn⟩ := (hm.and hAb).exists
    obtain ⟨-, hmE, hmS, hmr⟩ := mem_labelMembers.mp hmn.1
    rw [← hAn, ← hmr]
    exact natCast_mem_rowResidues hmS hmE
  let B (t : ℝ) : Finset (ZMod c) := A.filter fun r => r = 0 ∨ (0 < μ r ∧ lam r < t)
  have hB0 (t : ℝ) : (0 : ZMod c) ∈ B t := Finset.mem_filter.mpr ⟨hA0, Or.inl rfl⟩
  have hBA (t : ℝ) : (B t).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hBmono {t u : ℝ} (htu : t ≤ u) : B t ⊆ B u := fun r hr => by
    obtain ⟨hrA, h⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrA, h.imp id fun h => ⟨h.1, h.2.trans_le htu⟩⟩
  -- The low bound below `H = 1 + a - 4s`.
  have hlow (t : ℝ) (ht : t ≤ 1 + a - 4 * s) : 32 * (B t).card ≤ c := by
    have hrow (r : ZMod c) (hr : r ∈ B t) : b - r ∉ (A + A) + (A + A) := by
      obtain ⟨-, hr⟩ := Finset.mem_filter.mp hr
      rcases hr with rfl | ⟨hμr, hlr⟩
      · rwa [sub_zero]
      obtain ⟨m, hm, hlim⟩ := hμ.least r hμr
      have hlim' : Tendsto (fun n : ℕ => (4 * (⌊s * n⌋₊ : ℝ) + m n - x n) / n) U
          (𝓝 (4 * s + lam r - a)) :=
        (((hE.const_mul 4).add hlim).sub hx.tendsto).congr fun n => by ring
      obtain ⟨n, ⟨⟨hnb, hmn⟩, ⟨-, -, -, -, -, -, hz⟩, hbn, hAn⟩, hn⟩ :=
        ((((hlim'.eventually (gt_mem_nhds (show 4 * s + lam r - a < 1 by linarith))).and
          hm).and (hi.and hAb)).and (hP.le_atTop (eventually_gt_atTop 0))).exists
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h₁ := (div_lt_one hn').mp hnb
      have h₂ : 4 * ⌊s * n⌋₊ + m n < n + x n := by
        exact_mod_cast (show (4 * ⌊s * n⌋₊ + m n : ℝ) < n + x n by linarith)
      obtain ⟨-, -, hmS, hmr⟩ := mem_labelMembers.mp hmn.1
      have h := hz (m n) hmS (by omega)
      rwa [hbn, hAn, hmr] at h
    have hmissB : b ∉ ((A + A) + (A + A)) + B t := by
      intro h
      obtain ⟨y, hy, r, hr, hyr⟩ := Finset.mem_add.mp h
      apply hrow r hr
      rwa [← hyr, add_sub_cancel_right]
    obtain ⟨d, hd0, hdc, haperd, hmissd, hcardd⟩ := low_quotient hA0 (hB0 t) hmissB hcA
    have hd64 : 64 ≤ d := by
      by_contra! hd63
      let _ : NeZero d := ⟨hd0.ne'⟩
      exact hbounded ha
        (by omega : d ≤ 63) hx (by linarith : a ≤ 4 * a) (hi.mono fun n h => hdc.trans h.2.1)
        (hAb.mono fun n h => ⟨by rw [← ZMod.cast_natCast hdc n, h.1],
          by rw [← image_cast_rowResidues hdc, h.2]⟩) haperd hmissd
    have h := Nat.mul_le_mul_left (B t).card hd64
    omega
  -- The pair cap on `t + u ≤ s`.
  have hpair (t u : ℝ) (htu : t ≤ u) (hts : t + u ≤ s) :
      19 * ((B t).card + (B u).card) ≤ 6 * c := by
    have hsub : B t + B u ⊆ A := by
      intro y hy
      obtain ⟨r, hr, r', hr', rfl⟩ := Finset.mem_add.mp hy
      obtain ⟨hrA, hr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr'A, hr'⟩ := Finset.mem_filter.mp hr'
      rcases hr with rfl | ⟨hμr, hlr⟩
      · rwa [zero_add]
      rcases hr' with rfl | ⟨hμr', hlr'⟩
      · rwa [add_zero]
      obtain ⟨m, hm, hlim⟩ := hμ.least r hμr
      obtain ⟨m', hm', hlim'⟩ := hμ.least r' hμr'
      obtain ⟨n, ⟨⟨⟨hsum, hmn⟩, hmn'⟩, -, hAn⟩, hn⟩ :=
        ((((((hlim.add hlim').eventually (gt_mem_nhds (show lam r + lam r' < s by linarith))).and
          hm).and hm').and hAb).and (hP.le_atTop (eventually_gt_atTop 0))).exists
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h₁ := (div_lt_iff₀ hn').mp (show ((m n : ℝ) + m' n) / n < s by rwa [add_div])
      have hle : m n + m' n ≤ ⌊s * n⌋₊ := Nat.le_floor (by push_cast; linarith)
      obtain ⟨-, -, hmS, hmr⟩ := mem_labelMembers.mp hmn.1
      obtain ⟨-, -, hmS', hmr'⟩ := mem_labelMembers.mp hmn'.1
      have h := natCast_mem_rowResidues (x := c) (add_mem hmS hmS') hle
      rwa [hAn, Nat.cast_add, hmr, hmr'] at h
    exact pair_cap hdn₀ (hB0 t) (hBmono htu) hsub (by rwa [hbn₀]) hcA
  -- The envelope with `L = 1/32`, `M = 65/256` and `C = 6/19`.
  have hint : P s ≤ ∫ t in a..s, ((B t).card : ℝ) / c := by
    have h : (c : ℝ) * P s ≤ ∫ t in a..s, ((B t).card : ℝ) :=
      mass_le_integral hP hs0 has hμ hmemA
    rw [intervalIntegral.integral_div, le_div_iff₀ hc']
    linarith
  have hρ : Monotone fun t => ((B t).card : ℝ) / c := fun t u htu =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hBmono htu))) hc'.le
  have hL (t : ℝ) (ht : t ≤ 1 + a - 4 * s) : ((B t).card : ℝ) / c ≤ 1 / 32 := by
    have h : (32 : ℝ) * (B t).card ≤ c := by exact_mod_cast hlow t ht
    rw [div_le_iff₀ hc']
    linarith
  have hM (t : ℝ) : ((B t).card : ℝ) / c ≤ 65 / 256 := by
    have h := hBA t
    have h' : (256 : ℝ) * (B t).card ≤ 65 * c := by exact_mod_cast (show 256 * (B t).card ≤
      65 * c by omega)
    rw [div_le_iff₀ hc']
    linarith
  have hC (t : ℝ) (ht : 1 + a - 4 * s ≤ t) (ht' : t ≤ s / 2) :
      ((B t).card : ℝ) / c + ((B (s - t)).card : ℝ) / c ≤ 6 / 19 := by
    have h : (19 : ℝ) * ((B t).card + (B (s - t)).card) ≤ 6 * c := by
      exact_mod_cast hpair t (s - t) (by linarith) (by linarith)
    rw [← add_div, div_le_iff₀ hc']
    linarith
  obtain ⟨h₁, h₂⟩ := integral_le_envelope hρ (by linarith : a ≤ 1 + a - 4 * s)
    (by linarith : 0 ≤ 1 + a - 4 * s) (by linarith : 1 + a - 4 * s ≤ s) hL hM hC
  rcases le_total (s / 2) (1 + a - 4 * s) with hH | hH
  · linarith
  · linarith [h₂ hH]

end Erdos361.Reciprocal
