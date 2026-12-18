module

public import Erdos361.Exact.FourthProfileZeroData
public import Erdos361.UpperBound.Rows.Row25.HighDonors
import Erdos361.UpperBound.Anchors.A15.HighDonor
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0.PureWindow
import all Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorWords
import Erdos361.UpperBound.Rows.Row25.TopQuotients
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Parity, clipped packing and donor exclusions at the fourth join -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared Row25 Row0Ranges A15

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t w : ℝ}

private theorem parity_of_straddle (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60060 ∣ n) {ρ : ZMod 2} (Y : HighDonor U S P a t w 2 1 ρ)
    {i : ℕ} (hi : 2 ≤ i) (hl : high_levLower a w (P t) 2 1 i < 1)
    (hu : 1 < high_levUpper a w (P t) 2 1 i) : ρ = 1 := by
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) ρ with rfl | h
  · obtain ⟨n, hn, hno, hfill⟩ := (hd.and (hP.omits.and (Y.fill i hi 1 1 hl hu))).exists
    have hz : (n : ZMod 2) = i * (0 : ZMod 2) := by
      rw [mul_zero]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr ((by decide : 2 ∣ 60060).trans hn)
    exact (hno (mem_of_mem_nsmul (fun z h => (mem_prefixMembers.mp h).2)
      (hfill n hz (by simp) (by simp)))).elim
  · exact h

/-- A reflected site used with multiplicity j must miss the filled donor interval. -/
private theorem reflected_hole (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60060 ∣ n) (Y : HighDonor U S P a t w 2 1 1)
    {i j v : ℕ} {c b : ℝ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hmod : (0 : ZMod 2) - (j : ZMod 2) * v = i * (1 : ZMod 2))
    (hb : (j : ℝ) * b ≤ 1) (hl : high_levLower a w (P t) 2 1 i ≤ 1 - j * b)
    (hu : 1 - j * c ≤ high_levUpper a w (P t) 2 1 i) : ReceiverHole U S 2 v c b := by
  intro ε hε
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hjε := mul_pos hj' hε
  have hfill := Y.fill i hi (1 - j * (b - ε)) (1 - j * (c + ε))
    (by linarith only [hl, hjε]) (by linarith only [hu, hjε])
  filter_upwards [hd, hP.omits, hfill] with n hn hno hfn z hz hv hlo hhi
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hhi' := mul_le_mul_of_nonneg_left hhi hj'.le
  have hlo' := mul_le_mul_of_nonneg_left hlo hj'.le
  have hzn : j * z ≤ n := by
    have h : (j : ℝ) * z ≤ n := by
      linarith only [hhi', mul_le_mul_of_nonneg_right
        (show (j : ℝ) * (b - ε) ≤ 1 by linarith only [hb, hjε]) hn₀]
    exact_mod_cast h
  have hmem : n - j * z ∈ S n := by
    apply mem_of_mem_nsmul (X := prefixMembers (S n) ⌊t * n⌋₊) (h := i)
      (fun _ hz => (mem_prefixMembers.mp hz).2)
    apply hfn
    · rw [Nat.cast_sub hzn, Nat.cast_mul, hv, (ZMod.natCast_eq_zero_iff _ _).mpr
        ((by decide : 2 ∣ 60060).trans hn), hmod]
    · rw [Nat.cast_sub hzn, Nat.cast_mul]
      linarith only [hhi']
    · rw [Nat.cast_sub hzn, Nat.cast_mul]
      linarith only [hlo']
  have hjz : j * z ∈ S n := by simpa [nsmul_eq_mul] using (S n).nsmul_mem hz j
  exact hno (by simpa only [Nat.sub_add_cancel hzn] using (S n).add_mem hmem hjz)

/-- At the middle tie, the odd class vanishes and the even class can use only
the last 17/5 of the 13 units of its window, in units of 1/180. -/
private theorem fourth_zero_middle_parity (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60060 ∣ n) {ρ : ZMod 2} (Y : HighDonor U S P a t w 2 1 ρ)
    (ha : a = 13 / 180) (hw : w = 2 / 180) (hp : P t = 1 / 180)
    (hm : windowMass P a (7 / 30 - a) = 2 / 180) : False := by
  have hr := parity_of_straddle hP hd Y (i := 13) (by decide)
    (by norm_num [high_levLower]; linarith) (by norm_num [high_levUpper]; linarith)
  subst ρ
  have hodd : ReceiverHole U S 2 1 (16 / 180) (29 / 180) :=
    reflected_hole hP hd Y (i := 11) (j := 1) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num [high_levLower]; linarith) (by norm_num [high_levUpper]; linarith)
  have hl : ReceiverHole U S 2 0 (16 / 180) (24 / 180) :=
    reflected_hole hP hd Y (i := 12) (j := 1) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num [high_levLower]; linarith) (by norm_num [high_levUpper]; linarith)
  have hm' : ReceiverHole U S 2 0 (24 / 180) (128 / 900) :=
    reflected_hole hP hd Y (i := 4) (j := 5) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num [high_levLower]; linarith) (by norm_num [high_levUpper]; linarith)
  have h₁ := receiverHole_strip hP (by decide : 0 < 2) (by norm_num : (16 : ℝ) / 180 ≤ 24 / 180)
    [] (by
      intro v hv _
      interval_cases v
      · exact hl
      · exact hodd.shrink le_rfl (by norm_num))
  have h₂ := receiverHole_strip hP (by decide : 0 < 2) (by norm_num : (24 : ℝ) / 180 ≤ 128 / 900)
    [] (by
      intro v hv _
      interval_cases v
      · exact hm'
      · exact hodd.shrink (by norm_num) (by norm_num))
  have h₃ := receiverHole_strip hP (by decide : 0 < 2) (by norm_num : (128 : ℝ) / 900 ≤ 29 / 180)
    [0] (by
      intro v hv h
      have : v = 1 := by simp at h; omega
      subst v
      exact hodd.shrink (by norm_num) le_rfl)
  rw [windowMass, show 7 / 30 - a = 29 / 180 by linarith,
    show 29 / 180 - a = 16 / 180 by linarith] at hm
  norm_num at hm h₁ h₂ h₃
  linarith only [h₁, h₂, h₃, hm]

/-- Above one twelfth, the six-copy reflection removes the bottom of the top
window. The seven-copy reflection removes its remaining odd sites. -/
private theorem fourth_zero_top_parity (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60060 ∣ n) {ρ : ZMod 2} (Y : HighDonor U S P a (7 / 30 - a) w 2 1 ρ)
    (ha : 1 / 12 < a) (hu : a < 1 / 10) (hp : (2 / 15 - a) / 3 ≤ P (7 / 30 - a))
    (hm : P (7 / 30) = 1 / 30) : False := by
  have hpack := Y.packing
  have hspan := Y.span_le
  norm_num at hpack
  have hr := parity_of_straddle hP hd Y (i := 9) (by decide)
    (by norm_num [high_levLower]; linarith) (by norm_num [high_levUpper]; linarith)
  subst ρ
  have h₁₀ := Y.omits hP (hd.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn)
    (q := 1) (H := 10) (by decide) (by decide) (by decide) (Or.inl (by decide))
  norm_num [high_levLower, high_levUpper] at h₁₀
  have hwidth : 1 ≤ 10 * a + 2 * w - 4 * P (7 / 30 - a) := by rcases h₁₀ with h | h <;> linarith
  let b := 4 / 15 - a + 2 * P (7 / 30 - a)
  have hl : 7 / 30 - a ≤ b := by dsimp [b]; linarith
  have hhole (v : ℕ) : ReceiverHole U S 2 v (7 / 30 - a) b := by
    refine reflected_hole hP hd Y (i := 6) (j := 2) (by decide) (by decide) ?_ ?_ ?_ ?_
    · exact (by decide : ∀ x : ZMod 2, 0 - ((2 : ℕ) : ZMod 2) * x =
        ((6 : ℕ) : ZMod 2) * 1) v
    · norm_num [b]; linarith
    · norm_num [high_levLower, b]; linarith
    · norm_num [high_levUpper]; linarith
  rcases le_total b (7 / 30) with hb | hb
  · have hodd : ReceiverHole U S 2 1 b (7 / 30) :=
      reflected_hole hP hd Y (i := 7) (j := 1) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num [high_levLower]; linarith)
        (by norm_num [high_levUpper, b]; linarith)
    have h₁ := receiverHole_strip hP (by decide : 0 < 2) hl [] (fun v _ _ => hhole v)
    have h₂ := receiverHole_strip hP (by decide : 0 < 2) hb [0] (by
      intro v hv h
      have : v = 1 := by simp at h; omega
      subst v
      exact hodd)
    norm_num [b] at h₁ h₂
    linarith
  · have h₁ := receiverHole_strip hP (by decide : 0 < 2)
      (show 7 / 30 - a ≤ 7 / 30 by linarith) [] (fun v _ _ => (hhole v).shrink le_rfl hb)
    norm_num at h₁
    linarith

set_option maxHeartbeats 800000 in
/-- A fixed quotient pays for the clipped width of the short slot. Below one third
of a period this charges three copies. Above one quarter it bounds both masses together. -/
theorem fourth_zero_clipped_mixed (D : FourthZeroData U S P a) {u : ℝ}
    (ha₀ : 1 / 16 ≤ a) (hu : a ≤ u) (hut : u ≤ 7 / 30) (hbudget : 4 * (7 / 30) + u < 1 + a) :
    4 * windowMass P a (7 / 30) + windowMass P a u ≤ a ∨
    (3 * (u - a) ≤ a → 4 * windowMass P a (7 / 30) + 3 * windowMass P a u ≤ 67 * a / 64) ∧
    (a / 4 ≤ u - a → windowMass P a (7 / 30) + windowMass P a u ≤ 67 * u / 320) := by
  classical
  refine or_iff_not_imp_left.mpr fun h => ?_
  have ha : 0 < a := by linarith
  have hx := leastPositive_actualPeriod D.hP ha
  let v : Fin (4 + 1) → ℝ := Fin.append (fun _ : Fin 4 => 7 / 30) (fun _ : Fin 1 => u)
  let T (i : Fin (4 + 1)) (n : ℕ) := ⌊v i * n⌋₊
  have hv (i : Fin (4 + 1)) : 0 ≤ v i := by
    refine Fin.addCases (motive := fun j => 0 ≤ v j) (fun _ => ?_) (fun _ => ?_) i
    · norm_num [v]
    · simpa [v] using ha.le.trans hu
  have hT (i : Fin (4 + 1)) : Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (v i)) :=
    tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (hv i)))
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) D.hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hb := high_floorBudget D.hP hx hone hv
    (by
      rw [Fin.sum_univ_add (a := 4) (b := 1)]
      simpa [v, nsmul_eq_mul] using hbudget)
  have hn (i j : Fin (4 + 1)) (hij : v i ≤ v j) : ∀ᶠ n in U, T i n ≤ T j n :=
    Eventually.of_forall fun n => Nat.floor_le_floor (mul_le_mul_of_nonneg_right hij (Nat.cast_nonneg n))
  obtain ⟨e, q, C, he, -, hfix, h0, hmiss, haper, hr, hnest, -⟩ :=
    surplusWord D.hP (D.hd.mono fun _ hn => (by decide : 420 ∣ 60060).trans hn) hx
      (h := 4 + 1) (t := v) (T := T) (by decide) hT hb hn (by
        rw [Fin.sum_univ_add (a := 4) (b := 1)]
        simpa [v, nsmul_eq_mul] using lt_of_not_ge h)
  let _ : NeZero e := ⟨by omega⟩
  let i : Fin (4 + 1) := Fin.castAdd 1 (0 : Fin 4)
  let j : Fin (4 + 1) := Fin.natAdd 4 (0 : Fin 1)
  let A := C i
  let B := C j
  have hvA (z : Fin 4) : v (Fin.castAdd 1 z) = 7 / 30 := by simp only [v, Fin.append_left]
  have hvB (z : Fin 1) : v (Fin.natAdd 4 z) = u := by simp only [v, Fin.append_right]
  have hi : v i = 7 / 30 := hvA 0
  have hj : v j = u := hvB 0
  have hC : C = Fin.append (fun _ : Fin 4 => A) (fun _ : Fin 1 => B) := by
    funext z
    refine Fin.addCases (motive := fun z => C z = Fin.append (fun _ : Fin 4 => A)
      (fun _ : Fin 1 => B) z) (fun z => ?_) (fun z => ?_) z
    · rw [Fin.append_left]
      exact Finset.Subset.antisymm (hnest _ _ (by rw [hvA, hi])) (hnest _ _ (by rw [hi, hvA]))
    · rw [Fin.append_right]
      exact Finset.Subset.antisymm (hnest _ _ (by rw [hvB, hj])) (hnest _ _ (by rw [hj, hvB]))
  have hsum : sumFinset C = (A + A) + (A + A) + B := by
    rw [hC, high_sumFinset_append, T2.constant_sumFinset, T2.constant_sumFinset, one_nsmul]
    rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, two_nsmul]
  rw [hsum] at hmiss haper
  have hB : (0 : ZMod e) ∈ B := h0 j
  have hBA : B ⊆ A := hnest j i (by simpa only [hi, hj] using hut)
  have h64 : 64 ≤ e := by
    by_contra! hsmall
    have hlabels : ∀ᶠ n : ℕ in U, (n : ZMod e) = q ∧ rowResidues (S n) e ⌊(7 / 30 : ℝ) * n⌋₊ = A := by
      filter_upwards [hfix] with n hn
      refine ⟨hn.2.1, ?_⟩
      rw [← image_cast_rowResidues (S := S n) hn.1 ⌊(7 / 30 : ℝ) * n⌋₊]
      simpa only [T, hi] using hn.2.2 i
    exact D.hfloor (by linarith) (by omega) hx (by linarith) (hfix.mono fun _ hn => hn.1)
      hlabels (Aperiodic.of_add haper) (fun hq => hmiss (by simpa using Finset.add_mem_add hq hB))
  have hcard : ∑ z, (C z).card = 4 * A.card + B.card := by
    rw [hC, Fin.sum_univ_add (a := 4) (b := 1)]
    simp
  rw [hcard] at hr
  have hfixA := hfix.mono fun _ hn => And.intro hn.1 (hn.2.2 i)
  have hfixB := hfix.mono fun _ hn => And.intro hn.1 (hn.2.2 j)
  have hM := (high_window_le_of_support D.hP ha.le ha.le (hu.trans hut)
    (by simpa only [hi] using hT i) hfixA).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
  have hp := (high_window_le_of_support D.hP ha.le ha.le hu
    (by simpa only [hj] using hT j) hfixB).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
  have hR : (4 : ℝ) * A.card + B.card ≤ e + 3 := by
    exact_mod_cast (show 4 * A.card + B.card ≤ e + 3 by omega)
  have heR : (64 : ℝ) ≤ e := by exact_mod_cast h64
  have he₀ : (0 : ℝ) < e := by linarith only [heR]
  have hfac : (4 : ℝ) * A.card + B.card ≤ 67 * e / 64 := by linarith only [hR, heR]
  constructor
  · intro hthird
    apply le_of_mul_le_mul_right _ he₀
    nlinarith only [hM, hp, mul_le_mul_of_nonneg_left hthird (Nat.cast_nonneg B.card),
      mul_le_mul_of_nonneg_right hfac ha.le]
  · intro hquarter
    have hBA' : (B.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hBA
    apply le_of_mul_le_mul_right _ he₀
    nlinarith only [hM, hp, mul_le_mul_of_nonneg_right hfac (ha.le.trans hu),
      mul_nonneg (sub_nonneg.mpr hBA') (sub_nonneg.mpr hquarter)]

/-- The sevenfold rank inequality has a single exception after excluding order nine. -/
private theorem seven_ranks {e r : ℕ} (hd : ¬ e ∣ 60060) (hr : 1 ≤ r)
    (hrank : 7 * (r - 1) + 2 ≤ e) (hn : e = 9 → r ≤ 1) :
    17 * r ≤ 3 * e ∨ e = 16 ∧ r = 3 := by
  by_cases he : 23 ≤ e
  · omega
  interval_cases e <;> norm_num at hd <;> omega

/-- At order sixteen, absence of the zero tail charges half a period. Four copies
on each side then force a cost incompatible with a large short window. -/
theorem fourth_zero_seven_slots (D : FourthZeroData U S P a) (hl : 19 / 240 ≤ a)
    (hu : a ≤ 1 / 12) (hp : 1 / 30 - a / 4 ≤ windowMass P a (7 / 30 - a)) : False := by
  have hno : ¬ LabelTail U S 16 0 (2 * (7 / 30 - a) - a) := by
    intro htail
    apply D.hno (e := 16) (c := 7 / 30) (by decide +kernel)
    intro ε hε
    norm_num
    filter_upwards [htail ε hε] with n hn z hz hzn
    exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hzn)
  obtain ⟨e, r, H⟩ := Row0.exists_pure_window_bounds D.hP D.hd (by linarith)
    (h := 7) (t := 7 / 30 - a) (ray := fun e => e = 16) (by linarith) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by rintro e _ rfl _; exact hno)
  rcases seven_ranks H.order_omits H.rank_pos H.rank_le
    (fun he => H.rank_nine he (by decide)) with hr | ⟨rfl, rfl⟩
  · have hpack := H.packing.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg r))
    have hR : (17 : ℝ) * r ≤ 3 * e := by exact_mod_cast hr
    have hlt := mul_lt_mul_of_pos_left
      (show 3 * (7 / 30 - a - a) < 17 * windowMass P a (7 / 30 - a) by linarith)
      (Nat.cast_pos.mpr H.order_pos : (0 : ℝ) < e)
    nlinarith only [hlt, hpack, mul_le_mul_of_nonneg_right hR
      (show 0 ≤ 7 / 30 - a - a by linarith)]
  · have hcost := H.forced_zero rfl 4 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by norm_num; linarith)
    norm_num at hcost
    linarith

set_option maxHeartbeats 800000 in
theorem fourth_zero_large_two_windows (D : FourthZeroData U S P a) (ha : 1 / 12 < a) : False := by
  have hu := D.hu
  have hm := D.hm
  have hw : windowMass P a (7 / 30 - a) = P (7 / 30 - a) := by
    rw [windowMass, Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
      (7 / 30 - a - a) (by linarith), sub_zero]
  have hp : (2 / 15 - a) / 3 ≤ P (7 / 30 - a) := by
    rcases fourth_zero_clipped_mixed D (u := 7 / 30 - a) (by linarith) (by linarith)
      (by linarith) (by linarith) with h | ⟨-, h⟩
    · rw [hw, windowMass] at h
      linarith
    · specialize h (by linarith)
      rw [hw, windowMass] at h
      linarith
  rcases high_donor D.hP (by linarith) (show a ≤ 7 / 30 - a by linarith) le_rfl with
    h | ⟨w, d, k, ρ, hp₀, -, Y⟩
  · linarith
  have hpack := Y.packing
  have hspan := Y.span_le
  have hd := Y.step_pos
  have hk := Y.parameter_pos
  have hdk : d * k ≤ 3 := by
    by_contra! hn
    have h : (4 : ℝ) ≤ d * k := by exact_mod_cast hn
    linarith only [hp, hspan, hpack, mul_le_mul_of_nonneg_right h hp₀.le, ha]
  have hd' := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk' := (Nat.le_mul_of_pos_left k hd).trans hdk
  have hdiv := D.hd.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn
  rcases eq_or_ne d 2 with rfl | h₂
  · have : k = 1 := by omega
    subst k
    exact fourth_zero_top_parity D.hP D.hd Y ha hu hp hm
  have h₉ := Y.omits D.hP hdiv (q := 1) (H := 9) (by decide)
    (by interval_cases d <;> decide) (by omega)
    (Or.inl (by interval_cases d <;> first | decide | contradiction))
  rcases eq_or_ne (d * k) 1 with h | h
  · have hd₁ : d = 1 := by have := Nat.le_mul_of_pos_right d hk; omega
    subst d
    have : k = 1 := by omega
    subst k
    have h₁₀ := Y.omits D.hP hdiv (q := 1) (H := 10) (by decide) (by decide)
      (by decide) (Or.inl (by decide))
    norm_num [high_levLower, high_levUpper] at h₉ h₁₀ hpack
    rcases h₉ with h₉ | h₉ <;> rcases h₁₀ with h₁₀ | h₁₀ <;> linarith
  interval_cases d <;> interval_cases k <;> first | omega |
    (norm_num [high_levLower, high_levUpper] at h₉ hpack
     rcases h₉ with h₉ | h₉ <;> linarith only [hp, hspan, hpack, h₉, ha, hu])

theorem fourth_zero_bottom_window (D : FourthZeroData U S P a) (ha : 1 / 16 ≤ a) :
    windowMass P a (7 / 30 - 2 * a) = P (7 / 30 - 2 * a) := by
  rw [windowMass, Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    (7 / 30 - 2 * a - a) (by linarith), sub_zero]

theorem fourth_zero_three_windows (D : FourthZeroData U S P a) :
    windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) + P (7 / 30 - 2 * a) = 1 / 30 := by
  unfold windowMass
  rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring, D.hm]
  ring

set_option maxHeartbeats 800000 in
/-- For parameters at most three, the three word inequalities force the
minimum up to the equality cell. Only the step-two donor reaches the tie. -/
theorem fourth_zero_small_parameter (D : FourthZeroData U S P a) (ha : 1 / 16 ≤ a) (hu : a ≤ 7 / 90)
    {d k : ℕ} {ρ : ZMod d} (Y : HighDonor U S P a (7 / 30 - 2 * a) w d k ρ)
    (hp : 0 < P (7 / 30 - 2 * a)) (hd : d ∣ 4620) (hk : k ≤ 3) : False := by
  have word := fixedMiddle_donor_pair D.hP D.hd ha (by linarith) Y hp hd hk
  have hsum := fourth_zero_three_windows D
  have hw := fourth_zero_bottom_window D ha
  have hmid : 19 / 270 < a := by
    by_contra! hmid
    rcases le_or_gt a (1 / 15) with h₀ | h₀
    · have h₁ := word 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
      have h₂ := word 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
      have h₃ := word 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
      norm_num at h₁ h₂ h₃
      linarith only [hsum, hw, h₁, h₂, h₃, h₀]
    · have h₁ := word 0 1 1 5 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
      have h₂ := word 0 2 2 6 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
      have h₃ := word 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
      norm_num at h₁ h₂ h₃
      linarith only [hsum, hw, h₁, h₂, h₃, hmid]
  obtain ⟨h₁, h₂, h₃⟩ := fixedMiddle_three_words D.hP D.hd hmid (by linarith) Y hp hd hk
  rw [hw] at h₃
  have hlo : 13 / 180 ≤ a := by linarith only [hsum, h₁, h₂, h₃]
  have hbot : 1 / 30 - 5 * a / 13 ≤ P (7 / 30 - 2 * a) := by linarith only [hsum, h₁, h₂]
  have hspan := Y.span_le
  have hpack := Y.packing
  have hd₀ := Y.step_pos
  have hk₀ := Y.parameter_pos
  have hdiv := D.hd.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn
  have hdk : d * k ≤ 3 := by
    by_contra! hn
    have h : (4 : ℝ) ≤ d * k := by exact_mod_cast hn
    linarith only [hbot, hspan, hpack, hlo, mul_le_mul_of_nonneg_right h hp.le]
  have hd₃ := (Nat.le_mul_of_pos_right d hk₀).trans hdk
  rcases eq_or_ne d 1 with rfl | hd₁
  · rcases le_or_gt k 2 with hk₂ | hk₂
    · have h := Y.omits D.hP hdiv (q := 1) (H := 13) (by decide) (by decide) (by omega)
        (Or.inl (by decide))
      interval_cases k <;> norm_num [high_levLower, high_levUpper] at hpack h <;>
        rcases h with h | h <;> linarith only [hbot, hspan, hpack, hlo, h]
    have : k = 3 := by omega
    subst k
    have h := Y.omits D.hP hdiv (q := 1) (H := 12) (by decide) (by decide) (by decide)
      (Or.inl (by decide))
    norm_num [high_levLower, high_levUpper] at hpack h
    rcases h with h | h <;> linarith only [hbot, hspan, hpack, hlo, h]
  have hk₁ : k = 1 := by
    by_contra! hn
    have := Nat.mul_le_mul (show 2 ≤ d by omega) (show 2 ≤ k by omega)
    omega
  subst k
  have h := Y.omits D.hP hdiv (q := 1) (H := 12) (by decide)
    (by simpa using hd) (by decide) (Or.inl (by interval_cases d <;> decide))
  rcases eq_or_ne d 2 with rfl | hd₂
  · norm_num [high_levLower, high_levUpper] at hpack h
    rcases h with h | h
    · linarith only [hbot, hspan, hpack, hlo, h, hu]
    have ht : a = 13 / 180 := by linarith only [hbot, hpack, hlo, h]
    have hmass : P (7 / 30 - 2 * a) = 1 / 180 := by linarith only [hbot, hpack, ht, h]
    exact fourth_zero_middle_parity D.hP D.hd Y ht
      (by linarith only [ht, hpack, hmass, h]) hmass
      (by linarith only [h₁, h₂, h₃, hsum, ht, hmass])
  have : d = 3 := by omega
  subst d
  norm_num [high_levLower, high_levUpper] at hpack h
  rcases h with h | h <;> linarith only [hbot, hspan, hpack, hlo, h]

end Erdos361.Reciprocal
