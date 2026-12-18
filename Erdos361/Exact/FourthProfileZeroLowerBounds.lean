module

public import Erdos361.Exact.FourthProfileZeroData
public import Erdos361.UpperBound.Rows.Row0Ranges.G38Cell
import all Erdos361.UpperBound.Rows.Row0Ranges.G38Cell
import all Erdos361.UpperBound.Rows.Row0Ranges.G38Mixed
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Rows.Row0.MixedWindow
import Erdos361.UpperBound.Rows.Row25.HighWords
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounded quotient of the G38 mixed word at equality -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared Row0Ranges

/-- A surplus in the four-top one-short word gives its bounded quotient. -/
theorem fourth_zero_g38_bounds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D : FourthZeroData U S P a)
    (hlo : 2 / 45 ≤ a) (hhi : a ≤ 7 / 125) :
    4 * windowMass P a (7 / 30) + windowMass P a (7 / 30 - 3 * a) ≤ a ∨
    ∃ e r b : ℕ, G38MixedBounds a P e r b := by
  classical
  have hP := D.hP
  have hdiv := D.hd
  rcases le_or_gt (4 * windowMass P a (7 / 30) + windowMass P a (7 / 30 - 3 * a)) a with hl | hl
  · exact Or.inl hl
  right
  let s : ℝ := 7 / 30
  let t : ℝ := s - 3 * a
  have ha : 0 < a := by linarith
  have ht : a ≤ t := by dsimp [t, s]; linarith
  have hts : t ≤ s := by dsimp [t]; linarith
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  let v : Fin (4 + 1) → ℝ := Fin.append (fun _ : Fin 4 => s) (fun _ : Fin 1 => t)
  let T (i : Fin 5) (n : ℕ) := ⌊v i * n⌋₊
  have hv (i : Fin (4 + 1)) : 0 ≤ v i := by
    refine Fin.addCases (motive := fun j => 0 ≤ v j) (fun _ => ?_) (fun _ => ?_) i
    · simpa [v, s] using (by norm_num : (0 : ℝ) ≤ 7 / 30)
    · simpa [v] using ha.le.trans ht
  have hT (i : Fin 5) : Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (v i)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (hv i)))
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hb := Row25.high_floorBudget hP hx hone hv (by
    rw [Fin.sum_univ_add (a := 4) (b := 1)]
    simp [v, s, t, nsmul_eq_mul]
    linarith)
  have hn (i j : Fin 5) (hv' : v i ≤ v j) : ∀ᶠ n in U, T i n ≤ T j n :=
    Eventually.of_forall fun n => Nat.floor_le_floor (mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg n))
  obtain ⟨e, q, C, he, hq, hfix, h0, hm, hap, hr, hnest, -⟩ :=
    surplusWord hP (hdiv.mono fun _ h => (by decide : 420 ∣ 60060).trans h) hx
      (h := 4 + 1) (t := v) (T := T) (by decide) hT hb hn (by
        rw [Fin.sum_univ_add (a := 4) (b := 1)]
        simpa [v, t, s, nsmul_eq_mul] using hl)
  let _ : NeZero e := ⟨by omega⟩
  let i : Fin 5 := Fin.castAdd 1 (0 : Fin 4)
  let j : Fin 5 := Fin.natAdd 4 (0 : Fin 1)
  let A := C i
  let B := C j
  have hvA (z : Fin 4) : v (Fin.castAdd 1 z) = s := by simp only [v, Fin.append_left]
  have hvB (z : Fin 1) : v (Fin.natAdd 4 z) = t := by simp only [v, Fin.append_right]
  have hi : v i = s := hvA 0
  have hj : v j = t := hvB 0
  have hCA (z : Fin 4) : C (Fin.castAdd 1 z) = A := by
    exact Finset.Subset.antisymm (hnest _ _ (by rw [hvA, hi])) (hnest _ _ (by rw [hi, hvA]))
  have hCB (z : Fin 1) : C (Fin.natAdd 4 z) = B := by
    exact Finset.Subset.antisymm (hnest _ _ (by rw [hvB, hj])) (hnest _ _ (by rw [hj, hvB]))
  have hC : C = Fin.append (fun _ : Fin 4 => A) (fun _ : Fin 1 => B) := by
    funext z
    refine Fin.addCases (motive := fun z => C z = Fin.append (fun _ : Fin 4 => A)
      (fun _ : Fin 1 => B) z) (fun z => ?_) (fun z => ?_) z
    · simpa using hCA z
    · simpa using hCB z
  have hsum : sumFinset C = 4 • A + B := by
    rw [hC, Row25.high_sumFinset_append, T2.constant_sumFinset, T2.constant_sumFinset, one_nsmul]
  rw [hsum] at hm hap
  have hA : (0 : ZMod e) ∈ A := h0 i
  have hB : (0 : ZMod e) ∈ B := h0 j
  have hBA : B ⊆ A := hnest j i (by simpa only [hi, hj] using hts)
  have hfull : 4 * A.card + B.card ≤ e + 3 := by
    rw [hC, Fin.sum_univ_add (a := 4) (b := 1)] at hr
    simp at hr
    omega
  have hfixA : ∀ᶠ n in U, e ∣ x n ∧ rowResidues (S n) e ⌊s * n⌋₊ = A := by
    filter_upwards [hfix] with n h
    refine ⟨h.1, ?_⟩
    rw [← Row0.image_cast_rowResidues (S := S n) h.1]
    simpa only [T, hi] using h.2.2 i
  have hfixB : ∀ᶠ n in U, rowResidues (S n) e ⌊t * n⌋₊ = B := by
    filter_upwards [hfix] with n h
    rw [← Row0.image_cast_rowResidues (S := S n) h.1]
    simpa only [T, hj] using h.2.2 j
  have hfour : (4 : ℕ) • A = (A + A) + (A + A) := by
    rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, two_nsmul]
  have hr₄ : Aperiodic (4 • A) := Aperiodic.of_add hap
  have hm₄ : q ∉ 4 • A := fun h => hm (by simpa only [add_zero] using Finset.add_mem_add h hB)
  have he₆₄ : 64 ≤ e := by
    by_contra! hsmall
    apply D.hfloor (e := e) (A := A) (b := q) (by linarith) (by omega) hx (by linarith)
      (hfixA.mono fun _ h => h.1)
    · filter_upwards [hfixA, hfix] with n h hn
      exact ⟨hn.2.1, h.2⟩
    · rwa [← hfour]
    · rwa [← hfour]
  obtain ⟨n, hnD, hnA, hnB, hnq⟩ := (hdiv.and (hfixA.and (hfixB.and
    (hfix.mono fun _ hn => hn.2.1)))).exists
  have hnd : ¬ e ∣ 60060 := fun h => hq (hnq.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (h.trans hnD)))
  have hbsub : B + B ⊆ A := by
    rw [← hnA.2, ← hnB]
    intro z hz
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp hz
    simp only [rowResidues, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Nat.lt_succ_iff] at hb hc
    obtain ⟨b, ⟨hbN, hbS⟩, rfl⟩ := hb
    obtain ⟨c, ⟨hcN, hcS⟩, rfl⟩ := hc
    have hlen : 2 * t ≤ s := by dsimp [t, s]; linarith
    have hbc : b + c ≤ ⌊s * n⌋₊ := by
      apply Nat.le_floor
      have hf := Nat.floor_le (mul_nonneg (ha.le.trans ht) (Nat.cast_nonneg n))
      have hbR : (b : ℝ) ≤ (⌊t * n⌋₊ : ℕ) := by exact_mod_cast hbN
      have hcR : (c : ℝ) ≤ (⌊t * n⌋₊ : ℕ) := by exact_mod_cast hcN
      push_cast
      linarith only [hbR, hcR, hf,
        mul_le_mul_of_nonneg_right hlen (Nat.cast_nonneg n)]
    simpa only [Nat.cast_add] using natCast_mem_rowResidues (x := e) ((S n).add_mem hbS hcS) hbc
  have hsub : 9 • B ⊆ 4 • A + B := by
    rw [show (9 : ℕ) = 2 * 4 + 1 by decide, add_nsmul, mul_nsmul, one_nsmul, two_nsmul]
    exact Finset.add_subset_add (Finset.nsmul_subset_nsmul_left hbsub) (Finset.Subset.refl _)
  have hNine := nine_short_rank hB hnD (fun hz => hm (by simpa only [hnq] using hsub hz))
  have hhalf := Row25.high_halfRank (h := 4) (k := 1)
    (even_iff_two_dvd.mpr ((by decide : 2 ∣ 60060).trans hnD)) hA hB
    (by simpa only [one_nsmul] using hap) (by simpa only [hnq, one_nsmul] using hm) (by decide)
  have htop := Row25.high_window_le_of_support hP ha.le ha.le (ht.trans hts)
    (by simpa only [hi] using hT i) (hfix.mono fun _ h => ⟨h.1, h.2.2 i⟩)
  have hwin := Row25.high_window_le_of_support hP ha.le ha.le ht
    (by simpa only [hj] using hT j) (hfix.mono fun _ h => ⟨h.1, h.2.2 j⟩)
  have hlabel : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T j n → (z : ZMod e) ∈ B := by
    filter_upwards [hfixB] with n hn z hzS hz
    rw [← hn]
    exact natCast_mem_rowResidues hzS (by simpa only [T, hj] using hz)
  have hpf (u : ℝ) (hu : a ≤ u) (hut : u ≤ t) : P u * e ≤ B.card * (u - a) := by
    have hl := Row3.window_layer hP (hT j) hlabel ha.le hu (by simpa only [hj] using hut)
    rwa [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl, sub_zero] at hl
  refine ⟨e, A.card, B.card, he₆₄, hnd, Finset.card_pos.mpr ⟨0, hB⟩, Finset.card_le_card hBA,
    hfull, ?_, hNine, ?_, ?_, ?_, ?_⟩
  · simp [Row25.high_fixedPoints] at hhalf
    have := Finset.card_pos.mpr ⟨0, hA⟩
    omega
  · exact htop.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg A.card))
  · simpa [t, s, show 7 / 30 - 3 * a - a = 7 / 30 - 4 * a by ring] using hwin
  · simpa [t, s, show 7 / 30 - 3 * a - a = 7 / 30 - 4 * a by ring] using hpf t ht le_rfl
  · rcases le_total (7 / 30 - 4 * a) a with h | h
    · rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
    · have ht' : 7 / 30 - 4 * a ≤ t := by dsimp [t, s]; linarith
      have hh := hpf _ h ht'
      rw [max_eq_right (by linarith)]
      linarith

open Row0Ranges.G38Cell

/-- The upper endpoint pays for a strictly larger top-window mass.
This saves in both the finite rank hull and the continuous estimate. -/
theorem fourth_zero_g38_fixed {c : G38Cell} {P : ℝ → ℝ} {a : ℝ} {e r b : ℕ}
    (hl : (c.lo : ℝ) ≤ a) (hu : a < (c.hi : ℝ)) (ha : 0 ≤ a)
    (hlo : c.hi ≤ 7 / 125) (hlu : c.lo ≤ c.hi)
    (H : G38MixedBounds a P e r b) (hcont : c.continuousOK) (hfin : c.finiteOK)
    (htop : windowMass P a (7 / 30) ≤ a / 4) (hshort : P (7 / 30 - 3 * a) ≤ (c.short : ℝ)) :
    (c.pair : ℝ) + windowMass P a (7 / 30) + P (7 / 30 - 3 * a) < 1 / 30 := by
  let m := min ((c.hi : ℝ) / 4) ((r : ℝ) * c.hi / e)
  let p := P (7 / 30 - 3 * a)
  have hu₀ := ha.trans hu.le
  have he₀ : 0 < e := by have := H.floor; omega
  have he : (0 : ℝ) < e := Nat.cast_pos.mpr he₀
  have hW : 0 < (c.width : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (hlu.trans hlo)
    push_cast [width] at h ⊢
    linarith
  have hW' : 7 / 30 - 4 * a ≤ (c.width : ℝ) := by push_cast [width]; linarith
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr (show 1 ≤ r from H.positive.trans H.nested)
  have hgain : windowMass P a (7 / 30) < m :=
    lt_min (by linarith) ((lt_div_iff₀ he).mpr
      (H.top.trans_lt (mul_lt_mul_of_pos_left hu hr₀)))
  suffices h : (c.pair : ℝ) + m + p ≤ 1 / 30 by
    change (c.pair : ℝ) + windowMass P a (7 / 30) + p < 1 / 30
    linarith only [hgain, h]
  have hm : m ≤ (r : ℝ) * c.hi / e := min_le_right _ _
  have hp : p * e ≤ b * (c.width : ℝ) :=
    H.prefix.trans (mul_le_mul_of_nonneg_left hW' (Nat.cast_nonneg b))
  have hm' : m ≤ (c.hi : ℝ) / 4 := min_le_left _ _
  have hp' : p ≤ (c.short : ℝ) := hshort
  by_cases hs : e < 256
  · have hr : r ≤ topRank e b := by
      have h₁ := H.full
      have h₂ := H.half
      unfold topRank
      omega
    have hb₆₄ : b < 64 := by have := H.full; have := H.nested; omega
    obtain ⟨R, hmem, hR⟩ := List.any_eq_true.mp (rankHull_covers ⟨e, hs⟩ H.floor H.omits
      ⟨b, hb₆₄⟩ (short_le H.short he₀) (H.nested.trans hr))
    have hRank : min (1 / 4 : ℚ) ((topRank e b : ℚ) / e) ≤ R.1 ∧ (b : ℚ) / e ≤ R.2 :=
      of_decide_eq_true hR
    have h₁ := (Rat.cast_le (K := ℝ)).mpr hRank.1
    have h₂ := (Rat.cast_le (K := ℝ)).mpr hRank.2
    have hf : c.pair + R.1 * c.hi + min c.short (R.2 * c.width) ≤ 1 / 30 :=
      of_decide_eq_true (List.all_eq_true.mp hfin R hmem)
    have hh := (Rat.cast_le (K := ℝ)).mpr hf
    push_cast at hh h₁ h₂
    have hmc : m ≤ min (1 / 4 : ℝ) ((topRank e b : ℝ) / e) * c.hi := by
      rw [min_mul_of_nonneg _ _ hu₀]
      apply le_min (by linarith only [hm'])
      rw [div_mul_eq_mul_div]
      exact hm.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hu₀) he.le)
    have hpc : p ≤ ((b : ℝ) / e) * c.width := by rw [div_mul_eq_mul_div]; exact (le_div_iff₀ he).mpr hp
    exact (add_le_add (add_le_add le_rfl (hmc.trans (mul_le_mul_of_nonneg_right h₁ hu₀)))
      (le_min hp' (hpc.trans (mul_le_mul_of_nonneg_right h₂ hW.le)))).trans hh
  have he₂ : (256 : ℝ) ≤ e := by exact_mod_cast (show 256 ≤ e by omega)
  have hrank : (4 : ℝ) * r + b ≤ e + 3 := by exact_mod_cast H.full
  have hbound : 4 * m + ((b : ℝ) / e) * c.hi ≤ (259 / 256 : ℝ) * c.hi := by
    have hratio : (4 * (r : ℝ) + b) / e ≤ 259 / 256 := (div_le_iff₀ he).mpr (by linarith)
    calc 4 * m + ((b : ℝ) / e) * c.hi ≤ 4 * ((r : ℝ) * c.hi / e) + ((b : ℝ) / e) * c.hi := by linarith
         _ = ((4 * (r : ℝ) + b) / e) * c.hi := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hratio hu₀
  have hpW : p ≤ ((b : ℝ) / e) * c.width := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ he).mpr hp
  rcases hcont with ⟨hside, h⟩ | ⟨hside, h⟩ | h
  · have hh := (Rat.cast_le (K := ℝ)).mpr h
    have hside' := (Rat.cast_le (K := ℝ)).mpr hside
    push_cast at hh hside'
    have hweight : 0 ≤ 1 - (c.hi : ℝ) / (4 * c.width) := by
      have := (div_le_one (by positivity : 0 < 4 * (c.width : ℝ))).mpr hside'
      linarith
    have hpay := mul_le_mul_of_nonneg_left hpW (div_nonneg hu₀ (by positivity : 0 ≤ 4 * (c.width : ℝ)))
    have hid : ((c.hi : ℝ) / (4 * c.width)) * (((b : ℝ) / e) * c.width) =
        ((b : ℝ) / e) * c.hi / 4 := by field_simp [hW.ne']
    rw [hid] at hpay
    nlinarith only [hh, hbound, hpay, mul_le_mul_of_nonneg_left hp' hweight]
  · have hh := (Rat.cast_le (K := ℝ)).mpr h
    have hside' := (Rat.cast_le (K := ℝ)).mpr hside
    push_cast at hh hside'
    rcases le_or_gt ((b : ℝ) / e) (3 / 256) with hz | hz
    · linarith only [hh, hm', hpW, mul_le_mul_of_nonneg_right hz hW.le]
    · nlinarith only [hh, hbound, hpW, mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hside')]
  · have hh := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hh
    linarith only [hh, hm', hp']

end Erdos361.Reciprocal
