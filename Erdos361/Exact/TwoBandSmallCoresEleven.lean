module

public import Erdos361.UpperBound.Rows.Row20.SmallTripledEleven
import all Erdos361.UpperBound.Rows.Row20.ShortTripledEleven
import all Erdos361.Exact.ElevenSideLeftSmallCore
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict order-eleven bounds on the two plateaus

At the anchor the first core has two symmetric charges. In the second
core the two early labels charge the same receiver. For smaller minima
the loss in label zero gives strictness at the left endpoint.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open A15 Row20 Shared

theorem two_band_first_eleven_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {b : ZMod 11} (hb : b ≠ 0)
    (hn : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htail : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n (firstElevenCore b)) :
    P anchor < benchmark := by
  let T (n : ℕ) := ⌊anchor * n⌋₊
  have hS : 0 ≤ anchor := by norm_num [anchor]
  have hcov : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ T n → z ∈ S n →
      (z : ZMod 11) ∈ firstElevenCore b := by
    filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz0 hzT hzS
    exact core_covers_prefix hom ht
      (by rw [hbn]; exact fun r => (orderElevenCore_complement b r hb).1)
      (mem_labelMembers.mpr ⟨⟨hz0, hzT⟩, hzS, rfl⟩)
  have hfloors := firstCoreWords b
  have hfloor (r : ZMod 11) (k : ℕ) (hr : b - (k : ZMod 11) * r ∈ firstElevenCore b) :
      ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) (T n) 11 r, 13 * n ≤ 20 * (k * z) := by
    filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz
    obtain ⟨-, hzS, hzr⟩ := mem_labelMembers.mp hz
    exact core_complement_floor hom ht hzS (by rwa [hbn, hzr])
  obtain ⟨μ₀, h₀⟩ := exists_label_mass (U := U) (S := S) (0 : ZMod 11)
  obtain ⟨μ₃, h₃⟩ := exists_label_mass (U := U) (S := S) (3 * b)
  obtain ⟨μ₅, h₅⟩ := exists_label_mass (U := U) (S := S) (5 * b)
  obtain ⟨μ₈, h₈⟩ := exists_label_mass (U := U) (S := S) (8 * b)
  have hzcap := packedLabelMass (f := fun _ => 0) (L := 0) hP.le_atTop
    (by simpa only [Nat.cast_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0))) h₀
    (Eventually.of_forall fun _ => ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩)
  have hpack5 := packedLabelMass (r := 5 * b) hP.le_atTop
    (tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le
      (by norm_num : (0 : ℝ) ≤ 13 / 60)))) h₅ (by
    filter_upwards [hfloor (5 * b) 3 hfloors.2.1] with n hf
    refine ⟨Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by norm_num [anchor]) (Nat.cast_nonneg n)), ?_⟩
    intro z hz
    apply Nat.floor_le_of_le
    have h : (13 : ℝ) * n ≤ 20 * (3 * z) := by exact_mod_cast hf z hz
    linarith)
  have hcap3 := T6.labelWidth_le_radius (by decide : 0 < 11) (by decide : 2 ≤ 4) (3 * b)
    (X := fun n => labelMembers (S n) (T n) 11 (3 * b))
    (ρ := anchor - 1 / 4) (by norm_num [anchor]) (θ := fun _ => 0) hP.le_atTop hP.omits
    (hn.mono fun _ h => by rw [h]; exact hfloors.2.2.2.1) (by
      filter_upwards [hfloor (3 * b) 3 hfloors.1] with n hf z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hhi : (z : ℝ) ≤ anchor * n :=
        (show (z : ℝ) ≤ T n by exact_mod_cast hzT).trans
          (Nat.floor_le (mul_nonneg hS (Nat.cast_nonneg n)))
      have hlo : (13 : ℝ) * n ≤ 20 * (3 * z) := by exact_mod_cast hf z hz
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> norm_num [anchor] at * <;>
        linarith [Nat.cast_nonneg (α := ℝ) n])
    (by simp) h₃
  have hcap8 := T6.labelWidth_le_radius (by decide : 0 < 11) (by decide : 2 ≤ 7) (8 * b)
    (X := fun n => labelMembers (S n) (T n) 11 (8 * b))
    (ρ := anchor - 1 / 7) (by norm_num [anchor]) (θ := fun _ => 0) hP.le_atTop hP.omits
    (hn.mono fun _ h => by rw [h]; exact hfloors.2.2.2.2) (by
      filter_upwards [hfloor (8 * b) 5 hfloors.2.2.1] with n hf z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hhi : (z : ℝ) ≤ anchor * n :=
        (show (z : ℝ) ≤ T n by exact_mod_cast hzT).trans
          (Nat.floor_le (mul_nonneg hS (Nat.cast_nonneg n)))
      have hlo : (13 : ℝ) * n ≤ 20 * (5 * z) := by exact_mod_cast hf z hz
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> norm_num [anchor] at * <;>
        linarith [Nat.cast_nonneg (α := ℝ) n])
    (by simp) h₈
  have htotal := labelMass_sum hP h₀ h₃ h₅ h₈ hcov
  norm_num [anchor, benchmark] at hzcap hpack5 hcap3 hcap8 htotal ⊢
  linarith

private theorem two_band_second_eleven_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (ha : shortStart ≤ a) (haU : a ≤ highStart)
    {b : ZMod 11} (hb : b ≠ 0) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (hperiod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 11) = 0)
    (htail : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n (secondElevenCore b)) :
    P anchor < benchmark := by
  let T (n : ℕ) := ⌊anchor * n⌋₊
  let L (n : ℕ) := ⌊(1 / 10 : ℝ) * n⌋₊
  let Y (n : ℕ) := ⌊(59 / 200 : ℝ) * n⌋₊
  have hS : 0 ≤ anchor := by norm_num [anchor]
  have ha₀ : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha
  have ha' : a < 21 / 500 := haU.trans_lt (by norm_num [highStart])
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 anchor) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hS))
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 (1 / 10)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hY : Tendsto (fun n => (Y n : ℝ) / n) U (𝓝 (59 / 200)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  obtain ⟨μ₀, h₀⟩ := exists_label_mass (U := U) (S := S) (0 : ZMod 11)
  obtain ⟨μ₈, h₈⟩ := exists_label_mass (U := U) (S := S) (8 * b)
  obtain ⟨μ₉, h₉⟩ := exists_label_mass (U := U) (S := S) (9 * b)
  obtain ⟨μ₁₀, h₁₀⟩ := exists_label_mass (U := U) (S := S) (10 * b)
  have hcov : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ T n → z ∈ S n →
      (z : ZMod 11) ∈ secondElevenCore b := by
    filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz0 hzT hzS
    exact core_covers_prefix hom ht
      (by rw [hbn]; exact fun r => (orderElevenCore_complement b r hb).2)
      (mem_labelMembers.mpr ⟨⟨hz0, hzT⟩, hzS, rfl⟩)
  have hp := hP.scale.eventually (Ioo_mem_nhds ha₀ ha')
  have hbelow : a - anchor < 0 := by norm_num [anchor] at *; linarith
  have hyT := (hP.scale.sub hT).eventually (Iic_mem_nhds hbelow)
  have hzcap := packedLabelMass hP.le_atTop hP.scale h₀ (by
    filter_upwards [hyT, hP.le_atTop (eventually_gt_atTop 0)] with n hyt hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hle : leastPositive (S n) ≤ T n := by
      exact_mod_cast ((div_le_div_iff_of_pos_right hn').mp (sub_nonpos.mp (Set.mem_Iic.mp hyt)))
    exact ⟨hle, fun z hz =>
      Nat.sInf_le ⟨(mem_labelMembers.mp hz).1.1, (mem_labelMembers.mp hz).2.1⟩⟩)
  have hfloors := secondCoreWords b
  have hcap9 := T6.labelWidth_le_radius (by decide : 0 < 11) (by decide : 2 ≤ 5) (9 * b)
    (X := fun n => labelMembers (S n) (T n) 11 (9 * b))
    (ρ := anchor - 1 / 5) (by norm_num [anchor]) (θ := fun _ => 0) hP.le_atTop hP.omits
    (hn.mono fun _ h => by rw [h]; exact hfloors.2.2.2.1) (by
      filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hhi : (z : ℝ) ≤ anchor * n :=
        (show (z : ℝ) ≤ T n by exact_mod_cast hzT).trans
          (Nat.floor_le (mul_nonneg hS (Nat.cast_nonneg n)))
      have hlo := core_complement_floor (k := 4) hom ht hzS (by rw [hbn, hzr]; exact hfloors.2.1)
      have hlo' : (13 : ℝ) * n ≤ 20 * (4 * z) := by exact_mod_cast hlo
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> norm_num [anchor] at * <;>
        linarith [Nat.cast_nonneg (α := ℝ) n])
    (by simp) h₉
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (55 : ℝ)).mono_left hP.le_atTop
  have hcap := le_of_tendsto_of_tendsto ((h₈.add h₁₀).const_mul 11)
    ((((hT.const_mul 2).sub hL).sub hY).add hε) (by
      filter_upwards [hP.omits, hP.le_atTop (eventually_ge_atTop 10000), hn, hp, hperiod, htail]
        with n hom hn0 hbn hp' hpr ht
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hp₀' : (0 : ℝ) < leastPositive (S n) := by
        simpa only [zero_mul] using (lt_div_iff₀ hn').mp (Set.mem_Ioo.mp hp').1
      have hp₀ : 0 < leastPositive (S n) := by exact_mod_cast hp₀'
      have hpU := (div_le_iff₀ hn').mp (Set.mem_Ioo.mp hp').2.le
      have hrecv := secondEleven_receivers hom hn0 hbn hp₀ (Row2.leastPositive_mem hp₀) hpr hpU ht
      change (11 : ℤ) * (((labelMembers (S n) (T n) 11 (8 * b)).card : ℤ) +
        (labelMembers (S n) (T n) 11 (10 * b)).card) ≤ 2 * (T n : ℤ) - L n - Y n + 55 at hrecv
      have hcast : (11 : ℝ) * (((labelMembers (S n) (T n) 11 (8 * b)).card : ℝ) +
          (labelMembers (S n) (T n) 11 (10 * b)).card) ≤ 2 * (T n : ℝ) - L n - Y n + 55 := by
        exact_mod_cast hrecv
      simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right hcast hn'.le)
  have htotal := labelMass_sum hP h₀ h₈ h₉ h₁₀ hcov
  norm_num [anchor, benchmark, shortStart] at ha hzcap hcap9 hcap htotal ⊢
  linarith

/-- A full order-eleven tail at each of the first two powers of a saturated
tripled core excludes equality at the geometric join. -/
theorem two_band_order_eleven_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (ha : shortStart ≤ a) (haU : a ≤ highStart)
    {b : ZMod 11} {D : Finset (ZMod 11)} (hzero : 0 ∈ D) (hcard : D.card = 4)
    (hmiss : b ∉ D + D + D)
    (hn : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (hperiod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 11) = 0)
    (htail : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n D) :
    P anchor < benchmark := by
  have hb : b ≠ 0 := by
    rintro rfl
    have hpair : (0 : ZMod 11) ∈ D + D := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, hpair, 0, hzero, zero_add _⟩)
  rcases orderElevenCore_shape D hb hzero hcard hmiss with hD | hD
  · rw [hD] at htail
    exact two_band_first_eleven_lt hP hb hn htail
  · rw [hD] at htail
    exact two_band_second_eleven_lt hP ha haU hb hn hperiod htail

/-- At the left endpoint the second core loses a positive amount
in the zero label. -/
theorem two_band_small_eleven_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (haU : a < 1 / 30)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    {b : ZMod 11} (hb : b ≠ 0) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (hperiod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 11) = 0)
    (htail : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n (secondElevenCore b)) :
    P left < ramp left := by
  have h := second_core_deficit hP le_rfl (by norm_num [left, right]) haU hmin hb hn hperiod htail
  linarith

/-- An order-eleven quotient requires a nonzero target. This puts
the small-minimum comparison at the left endpoint. -/
theorem two_band_small_core_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c B : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (haU : a < 1 / 30) (hc : c < 1 / 40) (hmin : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hB : B = left ∨ ∀ᶠ n in U, 11 ∣ n)
    (hex : benchmark ≤ P B) (hexA : benchmark ≤ P anchor)
    {D : Finset (ZMod 11)} {b : ZMod 11} (hcard : D.card = 4) (hzero : 0 ∈ D)
    (hmiss : b ∉ D + D + D)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b ∧ 11 ∣ leastPositive (S n))
    (htails : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => D),
      ProfileTail U S (1 : ZMod 11) r (k * ((1 + c) / 3))) : False := by
  have hb₀ : b ≠ 0 := by
    rintro rfl
    have hpair : (0 : ZMod 11) ∈ D + D := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, hpair, 0, hzero, zero_add _⟩)
  have hn := hb.mono fun _ h => h.1
  have hleft : B = left := hB.resolve_right (by
    intro hd
    obtain ⟨n, hbn, hdn⟩ := (hn.and hd).exists
    exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hdn)))
  have hfull := elevenTails_of_profile hc htails
  rcases orderElevenCore_shape D hb₀ hzero hcard hmiss with hD | hD
  · rw [hD] at hfull
    exact hexA.not_gt (two_band_first_eleven_lt hP hb₀ hn hfull)
  · rw [hD] at hfull
    have hperiod := hb.mono fun _ h => (ZMod.natCast_eq_zero_iff _ _).mpr h.2
    rw [hleft, show benchmark = ramp left by norm_num [benchmark, ramp, left]] at hex
    exact hex.not_gt (two_band_small_eleven_lt hP ha haU hmin hb₀ hn hperiod hfull)

end Erdos361.Reciprocal
