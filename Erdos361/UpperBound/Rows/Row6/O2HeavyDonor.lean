module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Rows.Row6.O2DonorFloor
public import Erdos361.UpperBound.Rows.Row6.O1Purity
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The eight rows for heavier donors on O2

The interval translation at the donor top, the translate of the donor by the least member, the
pair cap and two trimmed triples give the eight-row bound. The bound excludes
Lev product at least `5` through `5/48` and product at least `2` above it, when the donor step is
below `8` and the consecutive triple gives the donor floor. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The donor top gives the limiting purity cutoff by approaching it from above. -/
theorem o2_trimmed_triple_at_donor (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 0 < a) {b : ℝ} (hab : a < b) (hb : b < 1)
    (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c) {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    windowMass P Y u + windowMass P Y v + windowMass P Y w ≤
      Y + max 0 (max (u + v + w - 1 - Y) (u + v + w - 1 - 2 * Y + b)) := by
  by_contra! h
  let K := max (u + v + w - 1 - Y) (u + v + w - 1 - 2 * Y + b)
  set δ := windowMass P Y u + windowMass P Y v + windowMass P Y w -
    (Y + max 0 K) with hδ
  change Y + max 0 K < windowMass P Y u + windowMass P Y v + windowMass P Y w at h
  have hδ₀ : 0 < δ := by linarith
  set ε := min ((1 - b) / 2) (δ / 2) with hε
  have hε₀ : 0 < ε := lt_min (by linarith) (by linarith)
  have hε₁ : ε ≤ (1 - b) / 2 := min_le_left _ _
  have hε₂ : ε ≤ δ / 2 := min_le_right _ _
  have hpur := o1_purity_pure hP h420 hy ha (c := b + ε) (by linarith) (by linarith)
    (hstep _ (by linarith)) hu hv hw
  have hle : max 0 (max (u + v + w - 1 - Y) (u + v + w - 1 - 2 * Y + (b + ε))) ≤
      max 0 K + ε := by
    have h₁ : u + v + w - 1 - Y ≤ K := le_max_left _ _
    have h₂ : u + v + w - 1 - 2 * Y + b ≤ K := le_max_right _ _
    apply max_le (by linarith only [le_max_left 0 K, hε₀])
    apply max_le <;> linarith only [h₁, h₂, le_max_right 0 K, hε₀]
  linarith

/-- A triple at a period at least as large as the donor top pays only for the
cutoffs exceeding its budget. -/
theorem o2_trimmed_triple_above_donor (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 0 < a) {b : ℝ} (hab : a < b) (hb : b < 1)
    (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c) {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y)
    (hbY : b ≤ Y) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    windowMass P Y u + windowMass P Y v + windowMass P Y w ≤ Y + max 0 (u + v + w - 1 - Y) := by
  have h := o2_trimmed_triple_at_donor hP h420 ha hab hb hstep hy hu hv hw
  have hcap : u + v + w - 1 - 2 * Y + b ≤ u + v + w - 1 - Y := by
    linarith only [hbY]
  rwa [max_eq_left hcap] at h

/-- The eight KR5 inequalities give the affine bound with one positive part. The lower
scale ensures that twice the least member is at least as large as the donor top. -/
theorem o2_kr5_donor_bound (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 37 / 420 ≤ a) (_ha₂ : a ≤ 16 / 147) {b : ℝ} (hab : a < b) (hb : b ≤ 37 / 84 - 3 * a)
    {y : ℕ → ℕ} (hy : IsActualPeriod U S y b) (hPb : P b = P (37 / 84 - 3 * a))
    (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c) (hcap : WindowPairCap P a) :
    P (37 / 84) ≤ 37 / 168 - 13 * a / 12 - (b - a) / 6 +
      max 0 (3 * (37 / 84) - 3 * a - (b - a) - 1) / 6 := by
  have ha : 0 < a := by linarith
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hx := leastPositive_actualPeriod hP ha
  have hx2 := Certificates.Cert8A.actualPeriod_mul hP ha (show 1 ≤ (2 : ℕ) by norm_num)
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have hsite := profile_sub_le hP.toIsProfile (show 3 * a ≤ 37 / 84 - b by linarith)
  have htranslation := growthLimit hP.toIsProfile hy (h := 1) le_rfl 1
    (bot := a) (top := 37 / 84 - 2 * a - b) ha.le (by linarith)
  have hgrowth := growthLimit hP.toIsProfile hx (h := 1) le_rfl 1 ha.le hab.le
  norm_num at htranslation hgrowth
  have hpair := hcap (3 * a) (37 / 84 - 2 * a) (by linarith) (by linarith) (by linarith)
  have htriple₁ := o2_trimmed_triple_above_donor hP h420 ha hab (by linarith) hstep hy le_rfl
    (u := a + b) (v := 37 / 84) (w := 37 / 84) (by linarith) (by norm_num) (by norm_num)
  have htriple₂ := o2_trimmed_triple_above_donor hP h420 ha hab (by linarith) hstep hx2
    (by push_cast; linarith) (u := 37 / 84 - b) (v := 37 / 84) (w := 37 / 84)
    (by linarith) (by norm_num) (by norm_num)
  norm_num at htriple₂
  rw [max_eq_left (by linarith)] at htriple₁
  simp only [windowMass] at hpair htriple₁ htriple₂
  rw [show 3 * a - a = 2 * a by ring,
    show (37 / 84 : ℝ) - 2 * a - a = 37 / 84 - 3 * a by ring] at hpair
  rw [show a + b - b = a by ring, add_zero] at htriple₁
  rw [show (37 / 84 : ℝ) - b - 2 * a = 37 / 84 - 2 * a - b by ring,
    show (37 / 84 : ℝ) - b + 37 / 84 + 37 / 84 - 1 - 2 * a =
      3 * (37 / 84) - 3 * a - (b - a) - 1 by ring] at htriple₂
  rw [show a + a = 2 * a by ring, add_comm b a, hPb, hzero] at hgrowth
  linarith

/-- The KR5 bound on the middle and upper O2 bands. -/
theorem o2_heavy_donor_bound (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 16 / 147) {b : ℝ} (hab : a < b) (hb : b ≤ 37 / 84 - 3 * a)
    {y : ℕ → ℕ} (hy : IsActualPeriod U S y b) (hPb : P b = P (37 / 84 - 3 * a))
    (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c) (hcap : WindowPairCap P a) :
    P (37 / 84) ≤ 37 / 168 - 13 * a / 12 - (b - a) / 6 +
      max 0 (3 * (37 / 84) - 3 * a - (b - a) - 1) / 6 :=
  o2_kr5_donor_bound hP hclass (by linarith) ha₂ hab hb hy hPb hstep hcap

/-- The eight-row bound excludes higher Lev products where the consecutive triple gives the floor. -/
theorem profile_le_o2_of_heavy_small_step (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 16 / 147)
    (hfloor : 3 / 28 < P (37 / 84) → P (37 / 84) ≤ P (37 / 84 - 3 * a) + a)
    {b : ℝ} (hab : a < b) (hb : b ≤ 37 / 84 - 3 * a) {y : ℕ → ℕ} (hy : IsActualPeriod U S y b)
    (hPb : P b = P (37 / 84 - 3 * a)) (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c)
    (hcap : WindowPairCap P a)
    (hwidth : (5 / 48 ≤ a ∧ 2 * P b ≤ b - a) ∨ (a ≤ 5 / 48 ∧ 5 * P b ≤ b - a)) :
    P (37 / 84) ≤ 3 / 28 := by
  have h := o2_heavy_donor_bound hP hclass ha₁ ha₂ hab hb hy hPb hstep hcap
  by_contra! hexcess
  have hf := hfloor hexcess
  rw [← hPb] at hf
  rcases hwidth with ⟨ha, hwd⟩ | ⟨ha, hwd⟩ <;>
    rcases le_or_gt (3 * (37 / 84) - 3 * a - (b - a) - 1) 0 with hhinge | hhinge
  all_goals first
    | (rw [max_eq_left hhinge] at h; linarith)
    | (rw [max_eq_right hhinge.le] at h; linarith)

/-- The actual top and the donor differences supply the KR5 purity and width conditions. -/
theorem profile_le_o2_of_heavy_donor_top (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 16 / 147)
    (hfloor : 3 / 28 < P (37 / 84) → P (37 / 84) ≤ P (37 / 84 - 3 * a) + a)
    {b : ℝ} (hab : a < b) (hb : b ≤ 37 / 84 - 3 * a) {y : ℕ → ℕ}
    (hyLimit : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b)) (hPb : P b = P (37 / 84 - 3 * a))
    {d k : ℕ} (hd : 1 ≤ d) (hd' : d < 8) (hcap : WindowPairCap P a)
    (hdata : ∀ᶠ n in U,
      y n ∈ prefixMembers (S n) ⌊(37 / 84 - 3 * a) * n⌋₊ ∧
      prefixMembers (S n) ⌊(37 / 84 - 3 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊(37 / 84 - 3 * a) * n⌋₊) (leastPositive (S n)) = d)
    (hwidth : (d : ℝ) * k * P b ≤ b - a)
    (hprod : (5 / 48 ≤ a ∧ 2 ≤ d * k) ∨ (a ≤ 5 / 48 ∧ 5 ≤ d * k)) : P (37 / 84) ≤ 3 / 28 := by
  have hy : IsActualPeriod U S y b :=
    ⟨hdata.mono (fun _ h => (mem_prefixMembers.mp h.1).2), hyLimit, by linarith⟩
  refine profile_le_o2_of_heavy_small_step hP hclass ha₁ ha₂ hfloor hab hb hy hPb ?_ hcap ?_
  · exact smallStep_above_prefixTop hP hyLimit hd hd' (hdata.mono fun _ h => h.2)
  · have hp := profile_nonneg hP.toIsProfile b
    rcases hprod with ⟨ha, hk⟩ | ⟨ha, hk⟩
    · have hk' : (2 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast hk
      exact Or.inl ⟨ha, (mul_le_mul_of_nonneg_right hk' hp).trans hwidth⟩
    · have hk' : (5 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast hk
      exact Or.inr ⟨ha, (mul_le_mul_of_nonneg_right hk' hp).trans hwidth⟩

/-- The KR5 rows for a step-one donor of Lev parameter two. Ordinary twofold growth suffices
when its ninth block ends before the target and its tenth block starts after it. -/
theorem profile_le_o2_of_two_blocks (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 16 / 147)
    {b : ℝ} (hab : a < b) (hb : b ≤ 37 / 84 - 3 * a) {y : ℕ → ℕ} (hy : IsActualPeriod U S y b)
    (hPb : P b = P (37 / 84 - 3 * a)) (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c)
    (hcap : WindowPairCap P a) (hfloor : 3 / 28 - a ≤ P (37 / 84 - 3 * a))
    (hspan₁ : 2 * P (37 / 84 - 3 * a) ≤ b - a) (hspan₂ : b - a ≤ 3 * P (37 / 84 - 3 * a))
    (h₉ : 9 * a + 5 * (b - a) + 6 * P (37 / 84 - 3 * a) ≤ 1)
    (_h₁₀ : 1 ≤ 10 * a + 4 * (b - a) - 6 * P (37 / 84 - 3 * a)) : P (37 / 84) ≤ 3 / 28 := by
  set s : ℝ := 37 / 84 with hs
  set w := b - a with hw
  set p := P (s - 3 * a) with hp
  have ha : 0 < a := by linarith
  have hw₀ : 0 ≤ w := by linarith
  have hw₁ : w ≤ s - 4 * a := by linarith
  have hp₀ : 0 ≤ p := profile_nonneg hP.toIsProfile _
  change P b = p at hPb
  change 3 / 28 - a ≤ p at hfloor
  change 2 * p ≤ w at hspan₁
  change w ≤ 3 * p at hspan₂
  change 9 * a + 5 * w + 6 * p ≤ 1 at h₉
  change 1 ≤ 10 * a + 4 * w - 6 * p at _h₁₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hx := leastPositive_actualPeriod hP ha
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have hsite (u v : ℝ) : P v - P u ≤ max 0 (v - u) := by
    rcases le_or_gt u v with h | h
    · exact (profile_sub_le hP.toIsProfile h).trans (le_max_right _ _)
    · have hmono := profile_monotone hP.toIsProfile h.le
      linarith [le_max_left 0 (v - u)]
  have hdon₁ : P (a + 2 * w) ≤ p + max 0 (4 * a + 2 * w - s) := by
    have h := hsite (s - 3 * a) (a + 2 * w)
    rw [show a + 2 * w - (s - 3 * a) = 4 * a + 2 * w - s by ring, ← hp] at h
    linarith
  have hdon₂ : P (s - 3 * a - w) ≤ p := profile_monotone hP.toIsProfile (by linarith)
  have hsite₁ : P (a + 2 * w) ≤ P (s - 3 * a + w) := profile_monotone hP.toIsProfile (by linarith)
  have hsite₂ : P (s - 2 * a - w) ≤ P (s - 2 * a) := profile_monotone hP.toIsProfile (by linarith)
  have hsite₃ := hsite (4 * a + 2 * w) s
  rw [show s - (4 * a + 2 * w) = s - 4 * a - 2 * w by ring] at hsite₃
  have hshift₁ := growthLimit hP.toIsProfile hy (h := 1) le_rfl 1
    (bot := 2 * a) (top := s - 2 * a - w) (by linarith) (by linarith)
  have hshift₂ := growthLimit hP.toIsProfile hx (h := 1) le_rfl 2
    (bot := s - 3 * a) (top := s - 3 * a + w) (by linarith) (by linarith)
  have hgrow := growthLimit hP.toIsProfile hx (h := 2) (by norm_num) 0 (top := b) ha.le hab.le
  norm_num at hshift₁ hshift₂ hgrow
  rw [show s - 2 * a - w + b = s - a by linarith, show 2 * a + b = 3 * a + w by linarith] at hshift₁
  rw [show s - 3 * a + w + 2 * a = s - a + w by ring,
    show s - 3 * a + 2 * a = s - a by ring, ← hp] at hshift₂
  rw [hPb, hzero, sub_zero, show 2 * b = 2 * a + 2 * w by linarith] at hgrow
  obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile hx
  have hpair (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ (1 + a) / 2) :
      windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2) := by
    rcases le_or_gt (u + v) ((1 + a) / 2) with h | h
    · have h' := hcap u v hu hv (by linarith)
      linarith [le_max_left 0 (u + v - (1 + a) / 2)]
    · have h' := hcap ((1 + a) / 2 - v) v (by linarith) hv (by linarith)
      have htrim := hLip ((1 + a) / 2 - v) u (by linarith)
      linarith [le_max_right 0 (u + v - (1 + a) / 2)]
  have hpair₁ := hpair (s - a - w) (2 * a + 2 * w) (by linarith) (by linarith) (by linarith)
  have hpair₂ := hpair (s - a - w) (s - 2 * a - w) (by linarith) (by linarith) (by linarith)
  have htriple₁ := o2_trimmed_triple_above_donor hP h420 ha hab (by linarith) hstep hy le_rfl
    (u := s - 2 * a) (v := 4 * a + 2 * w) (w := s) (by linarith) (by linarith) (by linarith)
  have htriple₂ := o2_trimmed_triple_above_donor hP h420 ha hab (by linarith) hstep hy le_rfl
    (u := 3 * a + w) (v := s - a + w) (w := s) (by linarith) (by linarith) (by linarith)
  have hwbudget : w ≤ 1 / 14 - 3 * a / 5 := by
    linarith only [h₉, hfloor]
  have hbudget : 2 * s + a + w ≤ 1 := by
    rw [hs]
    linarith only [ha₂, hwbudget]
  rw [max_eq_left (by linarith only [hbudget, hw])] at htriple₁ htriple₂
  simp only [windowMass] at hpair₁ hpair₂ htriple₁ htriple₂
  rw [show s - a - w - a = s - 2 * a - w by ring,
    show 2 * a + 2 * w - a = a + 2 * w by ring,
    show s - a - w + (2 * a + 2 * w) - (1 + a) / 2 = s + a / 2 + w - 1 / 2 by ring] at hpair₁
  rw [show s - a - w - a = s - 2 * a - w by ring,
    show s - 2 * a - w - a = s - 3 * a - w by ring,
    show s - a - w + (s - 2 * a - w) - (1 + a) / 2 =
      2 * s - 1 / 2 - 7 * a / 2 - 2 * w by ring] at hpair₂
  rw [show s - 2 * a - b = s - 3 * a - w by linarith,
    show 4 * a + 2 * w - b = 3 * a + w by linarith,
    show s - b = s - a - w by linarith, add_zero] at htriple₁
  rw [show 3 * a + w - b = 2 * a by linarith, show s - a + w - b = s - 2 * a by linarith,
    show s - b = s - a - w by linarith, add_zero] at htriple₂
  have hbound : P s ≤ 9 * a / 10 + 3 * w / 5 + p / 5 +
      max 0 (4 * a + 2 * w - s) / 5 + 2 * max 0 (s - 4 * a - 2 * w) / 5 +
      2 * max 0 (s + a / 2 + w - 1 / 2) / 5 + max 0 (2 * s - 1 / 2 - 7 * a / 2 - 2 * w) / 5 := by
    linarith only [hdon₁, hdon₂, hsite₁, hsite₂, hsite₃, hshift₁, hshift₂, hgrow, hpair₁, hpair₂,
      htriple₁, htriple₂, hw]
  have hbase : 9 * a / 10 + 3 * w / 5 + p / 5 ≤ 1 / 10 := by linarith
  have hA : max 0 (4 * a + 2 * w - s) ≤ 1 / 1372 := max_le (by norm_num) (by linarith)
  have hB : max 0 (s - 4 * a - 2 * w) ≤ 1 / 84 := max_le (by norm_num) (by linarith)
  have hC : max 0 (s + a / 2 + w - 1 / 2) ≤ 1 / 588 := max_le (by norm_num) (by linarith)
  have hD : max 0 (2 * s - 1 / 2 - 7 * a / 2 - 2 * w) ≤ 1 / 168 := max_le (by norm_num) (by linarith)
  change P s ≤ 3 / 28
  linarith only [hbound, hbase, hA, hB, hC, hD]

end Erdos361.Row6
