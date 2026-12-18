module

public import Erdos361.Exact.FourthProfileThirteenBoundedData
public import Erdos361.UpperBound.Rows.Row25.HighWords
public import Erdos361.UpperBound.Rows.Row25.HighMixedRows
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.TopQuotients
import Erdos361.UpperBound.Rows.Row25.UpperRatioRows
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The mixed-word order floor for a profile attaining the order-thirteen bound -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

open Shared Row25

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- If four copies of the top window occur, the fourfold support remains
aperiodic and misses the target. The bounded-order exclusion then applies. -/
theorem fourth_thirteen_high_mixedWord
    (D : FourthThirteenData U S P a s) (hbound : FourthThirteenBounded D)
    (ha : 0 < a) {u : ℝ} (hu : a ≤ u) (hut : u ≤ s)
    {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hbudget : (h : ℝ) * s + (k : ℝ) * u < 1 + a) :
    ((h : ℝ) * windowMass P a s + (k : ℝ) * windowMass P a u ≤ a ∧
      ((h / 2 : ℕ) : ℝ) * windowMass P a s + ((k / 2 : ℕ) : ℝ) * windowMass P a u ≤ a / 2) ∨
    ∃ e r b : ℕ, HighMixedRanks e h k r b ∧
      windowMass P a s * e ≤ r * min a (s - a) ∧
      windowMass P a u * e ≤ b * min a (u - a) ∧
      (1 / 40 ≤ a → 4 ≤ h → 64 ≤ e) := by
  classical
  have hP := D.hP
  have h4620 := D.hS.mono fun _ hn => hn.1
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hmass (v : ℝ) : 0 ≤ windowMass P a v :=
    ((windowMassBounds U S P x a hP.toIsProfile hx).2.2 v).1
  rcases le_or_gt ((h : ℝ) * windowMass P a s + (k : ℝ) * windowMass P a u) a with hlow | hhigh
  · refine Or.inl ⟨hlow, ?_⟩
    have hh' : (2 : ℝ) * ((h / 2 : ℕ) : ℝ) ≤ h := by exact_mod_cast (by omega : 2 * (h / 2) ≤ h)
    have hk' : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
    nlinarith only [hlow, mul_le_mul_of_nonneg_right hh' (hmass s),
      mul_le_mul_of_nonneg_right hk' (hmass u)]
  let v : Fin (h + k) → ℝ := Fin.append (fun _ => s) (fun _ => u)
  let T (i : Fin (h + k)) (n : ℕ) := ⌊v i * n⌋₊
  have hv (i : Fin (h + k)) : 0 ≤ v i := by
    refine Fin.addCases (motive := fun j => 0 ≤ v j) (fun _ => ?_) (fun _ => ?_) i
    · simpa [v] using ha.le.trans (hu.trans hut)
    · simpa [v] using ha.le.trans hu
  have hT (i : Fin (h + k)) : Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (v i)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (hv i)))
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hb := high_floorBudget hP hx hone hv
    (by simpa [v, Fin.sum_univ_add, nsmul_eq_mul] using hbudget)
  have hn (i j : Fin (h + k)) (hij : v i ≤ v j) : ∀ᶠ n in U, T i n ≤ T j n :=
    Eventually.of_forall fun n => Nat.floor_le_floor (mul_le_mul_of_nonneg_right hij (Nat.cast_nonneg n))
  obtain ⟨e, q, C, he, hq0, hfix, h0, hmiss, haper, hr, hnest, -⟩ :=
    surplusWord hP (h4620.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn) hx
      (by omega) hT hb hn (by simpa [v, Fin.sum_univ_add, nsmul_eq_mul] using hhigh)
  let _ : NeZero e := ⟨by omega⟩
  let i : Fin (h + k) := Fin.castAdd k ⟨0, hh⟩
  let j : Fin (h + k) := Fin.natAdd h ⟨0, hk⟩
  let A := C i
  let B := C j
  have hvA (z : Fin h) : v (Fin.castAdd k z) = s := by simp only [v, Fin.append_left]
  have hvB (z : Fin k) : v (Fin.natAdd h z) = u := by simp only [v, Fin.append_right]
  have hi : v i = s := hvA ⟨0, hh⟩
  have hj : v j = u := hvB ⟨0, hk⟩
  have hCA (z : Fin h) : C (Fin.castAdd k z) = A := by
    exact Finset.Subset.antisymm (hnest _ _ (by rw [hvA, hi])) (hnest _ _ (by rw [hi, hvA]))
  have hCB (z : Fin k) : C (Fin.natAdd h z) = B := by
    exact Finset.Subset.antisymm (hnest _ _ (by rw [hvB, hj])) (hnest _ _ (by rw [hj, hvB]))
  have hC : C = Fin.append (fun _ => A) (fun _ => B) := by
    funext z
    refine Fin.addCases (motive := fun z => C z = Fin.append (fun _ : Fin h => A)
      (fun _ : Fin k => B) z) (fun z => ?_) (fun z => ?_) z
    · simpa using hCA z
    · simpa using hCB z
  have hsum : sumFinset C = h • A + k • B := by
    rw [hC, high_sumFinset_append, T2.constant_sumFinset, T2.constant_sumFinset]
  rw [hsum] at hmiss haper
  have hA : (0 : ZMod e) ∈ A := h0 i
  have hB : (0 : ZMod e) ∈ B := h0 j
  have hBA : B ⊆ A := hnest j i (by simpa only [hi, hj] using hut)
  have hBpos := Finset.card_pos.mpr ⟨0, hB⟩
  have hApos := Finset.card_pos.mpr ⟨0, hA⟩
  have hcard : ∑ z, (C z).card = h * A.card + k * B.card := by
    rw [hC]
    simp [Fin.sum_univ_add]
  rw [hcard] at hr
  have hAr : h * (A.card - 1) + h = h * A.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hApos]
  have hBr : k * (B.card - 1) + k = k * B.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hBpos]
  have hfixA := hfix.mono fun _ hn => And.intro hn.1 (hn.2.2 i)
  have hfixB := hfix.mono fun _ hn => And.intro hn.1 (hn.2.2 j)
  obtain ⟨n, hnD, -, hnq, -⟩ := (h4620.and hfix).exists
  have hnd : ¬ e ∣ 4620 := fun h => hq0 (hnq.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (h.trans hnD)))
  have hdiv : Nat.gcd 4620 e ∣ q.val := by
    rw [← hnq, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hnD)
  have hnEven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hnD)
  refine Or.inr ⟨e, A.card, B.card, ⟨by omega, hnd, hBpos, Finset.card_le_card hBA,
    by omega, high_halfRank hnEven hA hB haper (by rwa [hnq]),
    high_short_rank hq0 hdiv hB hBA hmiss⟩, ?_, ?_, ?_⟩
  · exact high_window_le_of_support hP ha.le ha.le (hu.trans hut)
      (by simpa only [hi] using hT i) hfixA
  · exact high_window_le_of_support hP ha.le ha.le hu (by simpa only [hj] using hT j) hfixB
  · intro ha' hh4
    by_contra! he'
    let F := (A + A) + (A + A)
    let G := (h - 4) • A + k • B
    have hword : h • A + k • B = F + G := by
      have hh' : 4 + (h - 4) = h := Nat.add_sub_of_le hh4
      have hfour : (4 : ℕ) • A = F := by
        rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, two_nsmul]
      calc h • A + k • B = (4 + (h - 4)) • A + k • B := by rw [hh']
        _ = F + G := by simp only [add_nsmul, hfour, G, add_assoc]
    have hG : (0 : ZMod e) ∈ G := by
      simpa only [G, nsmul_zero, add_zero] using Finset.add_mem_add
        (Finset.nsmul_mem_nsmul (n := h - 4) hA) (Finset.nsmul_mem_nsmul (n := k) hB)
    have hFourMiss : q ∉ F := fun hq =>
      hmiss (by simpa only [hword, add_zero] using Finset.add_mem_add hq hG)
    have hFourAper : Aperiodic F := Aperiodic.of_add (by rwa [← hword])
    have hlabels : ∀ᶠ n : ℕ in U, (n : ZMod e) = q ∧ rowResidues (S n) e ⌊s * n⌋₊ = A := by
      filter_upwards [hfix] with n hn
      refine ⟨hn.2.1, ?_⟩
      rw [← image_cast_rowResidues (S := S n) hn.1 ⌊s * n⌋₊]
      simpa only [T, hi] using hn.2.2 i
    exact hbound ha' (by omega) hx (by linarith)
      (hfix.mono fun _ hn => hn.1) hlabels hFourAper hFourMiss

open Certificates.Row25High

/-- A checked four-plus-one row bounds the four top slots and one shorter slot. -/
theorem fourth_thirteen_high_mixed41_row
    (D : FourthThirteenData U S P a s) (hbound : FourthThirteenBounded D)
    {c : Cell} (hc : c.Contains s a) (ha : 0 < a) (hsize : (c.size : ℝ) * a ≤ s)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi)
    (ha' : 1 / 40 ≤ a)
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
    fourth_thirteen_high_mixedWord D hbound ha hu hnest (h := 4) (k := 1) (by decide) (by decide)
      (by simpa using hbudget')
  · have hlow' := hlow.1
    push_cast at hlow'
    linarith only [hlow', hA, htail, mul_nonneg (show (0 : ℝ) ≤ 131 / 128 - 1 by norm_num) hA₀]
  have he₀ : 0 < (e : ℝ) := by exact_mod_cast R.order_pos
  have he₆₄ := hfloor ha' (by decide)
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

/-- The actual order floor gives the uniform cap for four top slots and a shorter slot. -/
private theorem fourth_thirteen_strict_mixed (D : FourthThirteenData U S P a s)
    (hbound : FourthThirteenBounded D) (ha : 1 / 40 ≤ a) {v : ℝ} (hav : a ≤ v) (hvs : v ≤ s)
    (hbudget : 4 * s + v < 1 + a) :
    4 * windowMass P a s + windowMass P a v ≤ 67 * a / 64 := by
  have ha₀ : 0 < a := by linarith
  rcases fourth_thirteen_high_mixedWord D hbound ha₀ hav hvs (h := 4) (k := 1) (by decide) (by decide)
    (by simpa using hbudget) with hg | ⟨e, r, b, R, h₀, h₁, hfloor⟩
  · have h := hg.1
    push_cast at h
    linarith only [h, ha₀]
  have he₆₄ := hfloor ha (by decide)
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr R.order_pos
  have heR₆₄ : (64 : ℝ) ≤ e := by exact_mod_cast he₆₄
  have h₀' := h₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg b))
  have hrank : 4 * (r : ℝ) + b ≤ e + 3 := by exact_mod_cast R.four_plus_one
  have he' : (e : ℝ) + 3 ≤ 67 * e / 64 := by linarith
  apply (mul_le_mul_iff_of_pos_right heR).mp
  nlinarith only [h₀', h₁', mul_le_mul_of_nonneg_right hrank ha₀.le,
    mul_le_mul_of_nonneg_right he' ha₀.le]

/-- The shorter window through `s - 2a` can be trimmed down to the budget for the five-slot
word. The four top slots retain their order floor, and restored sites cost their width. -/
theorem fourth_thirteen_trimmed_mixed (D : FourthThirteenData U S P a s)
    (hbound : FourthThirteenBounded D) (ha : 1 / 40 ≤ a) (hsa : 4 * a ≤ s) :
    4 * windowMass P a s + windowMass P a (s - 2 * a) ≤
      67 * a / 64 + max 0 (5 * s - 1 - 3 * a) := by
  have hs := D.hr
  let v := s - 2 * a
  let δ := max 0 (5 * s - 1 - 3 * a)
  have hδ : 0 ≤ δ := le_max_left _ _
  have hfit : 5 * s - 1 - 3 * a ≤ δ := le_max_right _ _
  have hv : a < v - δ := by
    have hh : δ < v - a := max_lt (by dsimp [v]; linarith) (by dsimp [v]; linarith)
    linarith only [hh]
  change 4 * windowMass P a s + windowMass P a v ≤ 67 * a / 64 + δ
  by_contra! hbad
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min (sub_pos.mpr hv) (sub_pos.mpr hbad))
  have hεv := hεlt.trans_le (min_le_left _ _)
  have hεbad := hεlt.trans_le (min_le_right _ _)
  have ht : a ≤ v - δ - ε := by linarith only [hεv]
  have hz : v - δ - ε ≤ v := by linarith only [hδ, hε]
  have hb := fourth_thirteen_strict_mixed D hbound ha ht
    (by dsimp [v] at hz; linarith only [hz, ha]) (by dsimp [v]; linarith only [hfit, hε])
  have hrestore := profile_sub_le D.hP.toIsProfile hz
  have hmon := profile_monotone D.hP.toIsProfile (show v - δ - ε - a ≤ v - a by linarith only [hz])
  unfold windowMass at hb hbad hεbad
  linarith only [hb, hrestore, hmon, hεbad, hδ, hε]

end Erdos361.Reciprocal
