module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledEleven
public import Erdos361.UpperBound.Anchors.A15.TripledWidths

import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The order-eleven cores at small minimum scales

The first core is excluded at the geometric join, as on the ramp. The second core is
compared at the actual cutoff `s` of the ramp. Its zero class has width `s - a`, class `9b`
is centered at `1/5`, and classes `8b` and `10b` reflect into the late class `10b` above
`1/10`. These widths total at most `11 * ramp s`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20

open A15 Shared

/-- The normalized count in one residue class below a cutoff has a limit along an
ultrafilter. -/
theorem exists_label_mass_at {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {d : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (r : ZMod d) :
    ∃ μ : ℝ, Tendsto (fun n => ((labelMembers (S n) ⌊c * n⌋₊ d r).card : ℝ) / n) U (𝓝 μ) := by
  classical
  have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ),
      0 ≤ ((labelMembers (S n) ⌊c * n⌋₊ d r).card : ℝ) / n ∧
        ((labelMembers (S n) ⌊c * n⌋₊ d r).card : ℝ) / n ≤ c := by
    filter_upwards with n
    refine ⟨by positivity, ?_⟩
    let T := ⌊c * n⌋₊
    have hsub : labelMembers (S n) T d r ⊆ (Finset.Icc 1 T).filter (· ∈ S n) := by
      intro z hz
      have hm := mem_labelMembers.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm.1, hm.2.1⟩
    have hcount : (labelMembers (S n) T d r).card ≤ T :=
      (Finset.card_le_card hsub).trans (semigroupPrefixCard_le_self (S n) T)
    by_cases hn : n = 0
    · simp [hn, hc]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      apply (div_le_iff₀ hn').mpr
      exact (show ((labelMembers (S n) ⌊c * n⌋₊ d r).card : ℝ) ≤ ⌊c * n⌋₊ by
        exact_mod_cast hcount).trans (Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg n)))
  obtain ⟨μ, -, -, hμ⟩ := boundedTendsto U _ 0 c hbound
  exact ⟨μ, hμ⟩

/-- Progression packing for a single residue class through a cutoff. -/
theorem packedLabelMass_at {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {d : ℕ} {c : ℝ}
    (hc : 0 ≤ c) {r : ZMod d} {f : ℕ → ℕ} {L μ : ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hf : Tendsto (fun n => (f n : ℝ) / n) U (𝓝 L))
    (hμ : Tendsto (fun n => ((labelMembers (S n) ⌊c * n⌋₊ d r).card : ℝ) / n) U (𝓝 μ))
    (hL : ∀ᶠ n : ℕ in U, f n ≤ ⌊c * n⌋₊ ∧ ∀ z ∈ labelMembers (S n) ⌊c * n⌋₊ d r, f n ≤ z) :
    (d : ℝ) * μ ≤ c - L := by
  have hT : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) U (𝓝 c) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le hc))
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left hU
  have h := le_of_tendsto_of_tendsto (hμ.const_mul (d : ℝ)) ((hT.sub hf).add hε) (by
    filter_upwards [hL] with n hn
    have hpack := mul_card_le_of_modEq (F := labelMembers (S n) ⌊c * n⌋₊ d r)
      (A := f n) (B := (⌊c * n⌋₊ : ℕ)) (e := d)
      (fun z hz => ⟨by exact_mod_cast hn.2 z hz, by exact_mod_cast (mem_labelMembers.mp hz).1.2⟩)
      (fun z hz w hw => (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hw).2.2.symm))
    have hnonneg : (0 : ℤ) ≤ ((⌊c * n⌋₊ : ℕ) : ℤ) - f n + d := by omega
    rw [max_eq_right hnonneg] at hpack
    have hcard : (d : ℝ) * (labelMembers (S n) ⌊c * n⌋₊ d r).card ≤ (⌊c * n⌋₊ : ℝ) - f n + d := by
      exact_mod_cast hpack
    simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right hcard (Nat.cast_nonneg n))
  linarith

/-- A covering by four labels bounds the profile at a cutoff by their total mass. -/
theorem labelMass_sum_at {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} {d : ℕ} (hP : StandingProfile U S P a) {r₁ r₂ r₃ : ZMod d} {μ₀ μ₁ μ₂ μ₃ : ℝ}
    (h0 : Tendsto (fun n => ((labelMembers (S n) ⌊c * n⌋₊ d 0).card : ℝ) / n) U (𝓝 μ₀))
    (h1 : Tendsto (fun n => ((labelMembers (S n) ⌊c * n⌋₊ d r₁).card : ℝ) / n) U (𝓝 μ₁))
    (h2 : Tendsto (fun n => ((labelMembers (S n) ⌊c * n⌋₊ d r₂).card : ℝ) / n) U (𝓝 μ₂))
    (h3 : Tendsto (fun n => ((labelMembers (S n) ⌊c * n⌋₊ d r₃).card : ℝ) / n) U (𝓝 μ₃))
    (hcover : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ ⌊c * n⌋₊ → z ∈ S n →
      (z : ZMod d) ∈ ({0, r₁, r₂, r₃} : Finset (ZMod d))) : P c ≤ μ₀ + μ₁ + μ₂ + μ₃ := by
  classical
  refine le_of_tendsto_of_tendsto (hP.tendsto c) (((h0.add h1).add h2).add h3) ?_
  filter_upwards [hcover] with n hn
  let T := ⌊c * n⌋₊
  let X₀ := labelMembers (S n) T d 0
  let X₁ := labelMembers (S n) T d r₁
  let X₂ := labelMembers (S n) T d r₂
  let X₃ := labelMembers (S n) T d r₃
  have hsub : (Finset.Icc 1 T).filter (· ∈ S n) ⊆ X₀ ∪ X₁ ∪ X₂ ∪ X₃ := by
    intro z hz
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzL, hzU⟩ := Finset.mem_Icc.mp hzI
    have hr := hn z hzL hzU hzS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr | hr
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (mem_labelMembers.mpr ⟨⟨hzL, hzU⟩, hzS, hr⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (mem_labelMembers.mpr ⟨⟨hzL, hzU⟩, hzS, hr⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_labelMembers.mpr ⟨⟨hzL, hzU⟩, hzS, hr⟩))
    · exact Finset.mem_union_right _ (mem_labelMembers.mpr ⟨⟨hzL, hzU⟩, hzS, hr⟩)
  have hcount : semigroupPrefixCard (S n) T ≤ X₀.card + X₁.card + X₂.card + X₃.card := by
    change ((Finset.Icc 1 T).filter (· ∈ S n)).card ≤ _
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hc : (semigroupPrefixCard (S n) T : ℝ) ≤ (X₀.card : ℝ) + X₁.card + X₂.card + X₃.card := by
    exact_mod_cast hcount
  simpa only [prefixDensity, add_div] using div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)

/-- Below the cutoff `c ≤ 3/10`, every element of the semigroup lies in a class of the core. -/
private theorem core_covers_prefix_at {S : AddSubmonoid ℕ} {n : ℕ} {D : Finset (ZMod 11)} {c : ℝ}
    (hc₀ : 0 ≤ c) (hc : c ≤ 3 / 10) (hn : n ∉ S) (hT : ShortElevenTails S n D)
    (hD : ∀ r : ZMod 11, ((n : ZMod 11) - r ∉ D + D) ↔ r ∈ D)
    {x : ℕ} (hx : x ∈ labelMembers S ⌊c * n⌋₊ 11 (x : ZMod 11)) : (x : ZMod 11) ∈ D := by
  obtain ⟨⟨-, hxT⟩, hxS, -⟩ := mem_labelMembers.mp hx
  have hx₁ : 10 * x ≤ 3 * n := by
    have hcap : (x : ℝ) ≤ c * n :=
      (show (x : ℝ) ≤ ⌊c * n⌋₊ by exact_mod_cast hxT).trans (Nat.floor_le (mul_nonneg hc₀ (Nat.cast_nonneg n)))
    have hcn : c * n ≤ 3 / 10 * n := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)
    exact_mod_cast (show (10 : ℝ) * x ≤ 3 * n by linarith)
  have hxn : x ≤ n := by omega
  apply (hD _).mp
  intro hbad
  have hres : ((n - x : ℕ) : ZMod 11) ∈ D + D := by rwa [Nat.cast_sub hxn]
  have hmem := hT.two (n - x) (by omega) hres
  exact hn (by simpa [Nat.add_sub_of_le hxn] using S.add_mem hxS hmem)

/-- The charges of the second core bound its late classes by the counting window through the
cutoff `c`, up to a fixed error. -/
private theorem secondEleven_receivers_at {S : AddSubmonoid ℕ} {n p : ℕ} {b : ZMod 11} {c : ℝ}
    (hl : left ≤ c) (hr : c ≤ right) (hom : n ∉ S) (hn : 10000 ≤ n) (hbn : (n : ZMod 11) = b)
    (hp : 0 < p) (hpS : p ∈ S) (hpR : (p : ZMod 11) = 0) (hpU : (p : ℝ) ≤ n / 30)
    (htail : ShortElevenTails S n (secondElevenCore b)) :
    (11 : ℤ) * (((labelMembers S ⌊c * n⌋₊ 11 (8 * b)).card : ℤ) +
      (labelMembers S ⌊c * n⌋₊ 11 (10 * b)).card) ≤ (⌊c * n⌋₊ : ℤ) - ⌊(1 / 10 : ℝ) * n⌋₊ + 26 := by
  classical
  let T := ⌊c * n⌋₊
  let L := ⌊(1 / 10 : ℝ) * n⌋₊
  change (11 : ℤ) * (((labelMembers S T 11 (8 * b)).card : ℤ) + (labelMembers S T 11 (10 * b)).card) ≤
    (T : ℤ) - L + 26
  let A := labelMembers S T 11 (8 * b)
  let B := labelMembers S L 11 (10 * b)
  let F := labelMembers S T 11 (10 * b)
  let R := F.filter (fun z => L ≤ z)
  norm_num [left] at hl
  norm_num [right] at hr
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hTlo : c * n < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hThi : (T : ℝ) ≤ c * n := Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  have hLhi : (L : ℝ) ≤ 1 / 10 * n := Nat.floor_le (by positivity)
  have hcn : c * n ≤ 3 / 10 * n := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n)
  have hcn' : 83 / 280 * n ≤ c * n := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n)
  have hLT : L ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hA (x : ℕ) (hx : x ∈ A) : x ∈ S ∧ (x : ZMod 11) = 8 * b := (mem_labelMembers.mp hx).2
  have hB (x : ℕ) (hx : x ∈ B) : x ∈ S ∧ (x : ZMod 11) = 10 * b := (mem_labelMembers.mp hx).2
  have hR (z : ℕ) (hz : z ∈ R) : z ∈ S ∧ L ≤ z ∧ z ≤ T ∧ (z : ZMod 11) = 10 * b := by
    obtain ⟨hzF, hzL⟩ := Finset.mem_filter.mp hz
    have hz' := mem_labelMembers.mp hzF
    exact ⟨hz'.2.1, hzL, hz'.1.2, hz'.2.2⟩
  have hwords := secondCoreWords b
  have hAcharge := shifted_reflection_charge hom hLT hp hpS hpR (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
    (show (3 : ZMod 11) * (8 * b) + 10 * b = n by rw [hbn]; exact hwords.2.2.2.2.1)
    hA hR (by
      intro z hz
      have hz' : (z : ℝ) ≤ T := by exact_mod_cast (mem_labelMembers.mp hz).1.2
      exact_mod_cast (show (3 : ℝ) * z + L ≤ n by linarith)) (by
      intro x hx z hz
      have hz' : (z : ℝ) ≤ T := by exact_mod_cast (mem_labelMembers.mp hz).1.2
      have hx' := core_complement_floor (k := 3) hom htail (hA x hx).1 (by rw [hbn, (hA x hx).2]; exact hwords.1)
      have hx'' : (13 : ℝ) * n ≤ 20 * (3 * x) := by exact_mod_cast hx'
      exact_mod_cast (show (2 : ℝ) * z + p + L ≤ 2 * x + T by
        linarith only [hz', hx'', hThi, hcn, hLhi, hpU]))
  have hBcharge := shifted_reflection_charge hom hLT hp hpS hpR (by decide : 1 ≤ 5) (by decide : 5 ≤ 9)
    (show (9 : ZMod 11) * (10 * b) + 10 * b = n by rw [hbn]; exact hwords.2.2.2.2.2)
    hB hR (by
      intro z hz
      have hz' : (z : ℝ) ≤ L := by exact_mod_cast (mem_labelMembers.mp hz).1.2
      exact_mod_cast (show (9 : ℝ) * z + L ≤ n by linarith)) (by
      intro x hx z hz
      have hz' : (z : ℝ) ≤ L := by exact_mod_cast (mem_labelMembers.mp hz).1.2
      have hx' := core_complement_floor (k := 9) hom htail (hB x hx).1 (by rw [hbn, (hB x hx).2]; exact hwords.2.2.1)
      have hx'' : (13 : ℝ) * n ≤ 20 * (9 * x) := by exact_mod_cast hx'
      exact_mod_cast (show (5 : ℝ) * z + p + L ≤ 5 * x + T by
        linarith only [hz', hx'', hLhi, hTlo, hcn', hn', hpU]))
  have hRpack := mul_card_le_of_modEq (F := R) (A := L) (B := T) (e := 11)
    (fun z hz => ⟨by exact_mod_cast (hR z hz).2.1, by exact_mod_cast (hR z hz).2.2.1⟩)
    (fun z hz w hw => (ZMod.natCast_eq_natCast_iff _ _ _).mp ((hR z hz).2.2.2.trans (hR w hw).2.2.2.symm))
  rw [max_eq_right (by omega)] at hRpack
  have hF : F.card ≤ B.card + R.card := by
    refine (Finset.card_le_card (show F ⊆ B ∪ R from ?_)).trans (Finset.card_union_le _ _)
    intro z hz
    by_cases hzL : L ≤ z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hzL⟩)
    · obtain ⟨⟨hz₀, -⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      exact Finset.mem_union_left _ (mem_labelMembers.mpr ⟨⟨hz₀, by omega⟩, hzS, hzr⟩)
  change (11 : ℤ) * ((A.card : ℤ) + F.card) ≤ _
  have hF' : (F.card : ℤ) ≤ (B.card : ℤ) + R.card := by exact_mod_cast hF
  norm_num at hAcharge hBcharge hRpack
  linarith only [hF', hAcharge, hBcharge, hRpack]

/-- At minimum scales below `1/30`, the second order-eleven core satisfies the ramp at
every cutoff of the ramp. -/
theorem smallSecondEleven_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hl : left ≤ s) (hr : s ≤ right) (haU : a < 1 / 30)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    {b : ZMod 11} (hb : b ≠ 0) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (hperiod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 11) = 0)
    (htail : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n (secondElevenCore b)) : P s ≤ ramp s := by
  let T (n : ℕ) := ⌊s * n⌋₊
  let L (n : ℕ) := ⌊(1 / 10 : ℝ) * n⌋₊
  have hl' : (83 / 280 : ℝ) ≤ s := by simpa [left] using hl
  have hr' : s ≤ 3 / 10 := by simpa [right] using hr
  have hs : 0 ≤ s := by linarith
  have ha₀ : 0 ≤ a := le_of_tendsto_of_tendsto tendsto_const_nhds hP.scale
    (.of_forall fun _ => by positivity)
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 (1 / 10)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  obtain ⟨μ₀, h₀⟩ := exists_label_mass_at (U := U) (S := S) hs (0 : ZMod 11)
  obtain ⟨μ₈, h₈⟩ := exists_label_mass_at (U := U) (S := S) hs (8 * b)
  obtain ⟨μ₉, h₉⟩ := exists_label_mass_at (U := U) (S := S) hs (9 * b)
  obtain ⟨μ₁₀, h₁₀⟩ := exists_label_mass_at (U := U) (S := S) hs (10 * b)
  have hcov : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ T n → z ∈ S n →
      (z : ZMod 11) ∈ secondElevenCore b := by
    filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz0 hzT hzS
    exact core_covers_prefix_at hs hr' hom ht
      (by rw [hbn]; exact fun r => (orderElevenCore_complement b r hb).2)
      (mem_labelMembers.mpr ⟨⟨hz0, hzT⟩, hzS, rfl⟩)
  have hp := hP.scale.eventually (Iio_mem_nhds haU)
  have hbelow : a - s < 0 := by linarith
  have hyT := (hP.scale.sub hT).eventually (Iic_mem_nhds hbelow)
  have hzcap := packedLabelMass_at hs hP.le_atTop hP.scale h₀ (by
    filter_upwards [hyT, hP.le_atTop (eventually_gt_atTop 0)] with n hyt hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hle : leastPositive (S n) ≤ T n := by
      exact_mod_cast ((div_le_div_iff_of_pos_right hn').mp (sub_nonpos.mp (Set.mem_Iic.mp hyt)))
    exact ⟨hle, fun z hz => Nat.sInf_le ⟨(mem_labelMembers.mp hz).1.1, (mem_labelMembers.mp hz).2.1⟩⟩)
  have hfloors := secondCoreWords b
  have hcap9 := T6.labelWidth_le_radius (by decide : 0 < 11) (by decide : 2 ≤ 5) (9 * b)
    (X := fun n => labelMembers (S n) (T n) 11 (9 * b))
    (ρ := s - 1 / 5) (by linarith) (θ := fun _ => 0) hP.le_atTop hP.omits
    (hn.mono fun _ h => by rw [h]; exact hfloors.2.2.2.1) (by
      filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hhi : (z : ℝ) ≤ s * n :=
        (show (z : ℝ) ≤ T n by exact_mod_cast hzT).trans (Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n)))
      have hlo := core_complement_floor (k := 4) hom ht hzS (by rw [hbn, hzr]; exact hfloors.2.1)
      have hlo' : (13 : ℝ) * n ≤ 20 * (4 * z) := by exact_mod_cast hlo
      have hsn : (83 / 280 : ℝ) * n ≤ s * n := mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg n)
      refine ⟨hzS, hzr, ?_, ?_⟩
      · norm_num
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · norm_num
        linarith)
    (by simp) h₉
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (26 : ℝ)).mono_left hP.le_atTop
  have hcap := le_of_tendsto_of_tendsto ((h₈.add h₁₀).const_mul 11) ((hT.sub hL).add hε) (by
    filter_upwards [hP.omits, hP.le_atTop (eventually_ge_atTop 10000), hn, hp, hperiod, htail, hmin]
      with n hom hn0 hbn hp' hpr ht hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpU : (leastPositive (S n) : ℝ) ≤ n / 30 := by
      have h := (div_lt_iff₀ hn').mp (Set.mem_Iio.mp hp')
      linarith
    have hrecv := secondEleven_receivers_at hl hr hom hn0 hbn hpos (Row2.leastPositive_mem hpos) hpr hpU ht
    have hcast : (11 : ℝ) * (((labelMembers (S n) (T n) 11 (8 * b)).card : ℝ) +
        (labelMembers (S n) (T n) 11 (10 * b)).card) ≤ (T n : ℝ) - L n + 26 := by
      exact_mod_cast hrecv
    simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right hcast hn'.le)
  have htotal := labelMass_sum_at hP h₀ h₈ h₉ h₁₀ hcov
  unfold ramp
  norm_num at hzcap hcap9 hcap htotal ⊢
  linarith

/-- Full order-eleven tails at the small heights give the whole tails used by the
geometric comparisons. -/
theorem elevenTails_of_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {D : Finset (ZMod 11)}
    {c : ℝ} (hc : c < 1 / 40)
    (htails : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => D),
      ProfileTail U S (1 : ZMod 11) r (k * ((1 + c) / 3))) :
    ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n D := by
  have hOne : sumFinset (fun _ : Fin 1 => D) = D := by
    change (0 : Finset (ZMod 11)) + D = D
    simp
  have hTwo : sumFinset (fun _ : Fin 2 => D) = D + D := by
    change (0 : Finset (ZMod 11)) + D + D = D + D
    simp
  have hfull (k : ℕ) (hk : 0 < k) (R : Finset (ZMod 11)) (hR : sumFinset (fun _ : Fin k => D) = R)
      {K : ℝ} (hK : (k : ℝ) * ((1 + c) / 3) < K) :
      ∀ᶠ n : ℕ in U, ∀ r ∈ R, ∀ z : ℕ, (z : ZMod 11) = r → K * n ≤ z → z ∈ S n := by
    refine R.eventually_all.mpr fun r hr => ?_
    have ht := htails k hk r (hR ▸ hr) _ (sub_pos.mpr hK)
    filter_upwards [ht] with n hn z hz hK'
    exact hn z (by rw [one_mul, hz]) (by rwa [add_sub_cancel])
  have h1 := hfull 1 (by decide) D hOne (K := 7 / 20) (by norm_num; linarith)
  have h2 := hfull 2 (by decide) (D + D) hTwo (K := 7 / 10) (by norm_num; linarith)
  filter_upwards [h1, h2] with n hn1 hn2
  refine ⟨fun z hz hr => hn1 _ hr z rfl ?_, fun z hz hr => hn2 _ hr z rfl ?_⟩
  · have h : (7 : ℝ) * n ≤ 20 * z := by exact_mod_cast hz
    linarith only [h]
  · have h : (7 : ℝ) * n ≤ 10 * z := by exact_mod_cast hz
    linarith only [h]

/-- At minimum scales below `1/40`, an order-eleven core with full tails at the small heights
contradicts excess at the join or at a cutoff of the ramp. -/
theorem smallEleven_core_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c s : ℝ} (hP : StandingProfile U S P a) (hl : left ≤ s) (hr : s ≤ right) (haU : a < 1 / 30)
    (hc : c < 1 / 40) (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (hex : ramp s < P s) (hexA : benchmark < P anchor)
    {D : Finset (ZMod 11)} {b : ZMod 11} (hcard : D.card = 4) (hzero : 0 ∈ D) (hmiss : b ∉ D + D + D)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b ∧ 11 ∣ leastPositive (S n))
    (htails : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => D),
      ProfileTail U S (1 : ZMod 11) r (k * ((1 + c) / 3))) : False := by
  have hb₀ : b ≠ 0 := by
    rintro rfl
    have hpair : (0 : ZMod 11) ∈ D + D := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, hpair, 0, hzero, zero_add _⟩)
  have hfull := elevenTails_of_profile hc htails
  have hn := hb.mono fun _ h => h.1
  rcases orderElevenCore_shape D hb₀ hzero hcard hmiss with hD | hD
  · rw [hD] at hfull
    exact hexA.not_ge (firstEleven_profile_le hP hb₀ hn hfull)
  · rw [hD] at hfull
    have hperiod := hb.mono fun _ h => (ZMod.natCast_eq_zero_iff _ _).mpr h.2
    exact hex.not_ge (smallSecondEleven_profile_le hP hl hr haU hmin hb₀ hn hperiod hfull)

end Erdos361.Row20
