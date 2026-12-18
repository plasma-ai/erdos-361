module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.Reciprocal.LevGrowth
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Translated Lev intervals for positive prefix donors -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A10

/-- The translated Lev data of the positive prefix through `t` in a standing profile. -/
structure PrefixDonor (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a t : ℝ) where
  /-- The limiting scaled greatest element of the prefix. -/
  b : ℝ
  /-- The eventually constant difference step. -/
  d : ℕ
  /-- The eventually constant translated Lev parameter. -/
  k : ℕ
  /-- The common class of the prefix members. -/
  r : ZMod d
  b_ge : a ≤ b
  b_le : b ≤ t
  mass_eq : P t = P b
  d_pos : 0 < d
  k_pos : 0 < k
  span : (d : ℝ) * k * P t ≤ b - a
  least_class : ∀ᶠ n in U, (leastPositive (S n) : ZMod d) = r
  prefix_class : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ≤ ⌊t * n⌋₊ → z ∈ S n → (z : ZMod d) = r
  /-- The finite left endpoint for each arity and target. -/
  lower : ℕ → ℕ → ℕ
  /-- The finite right endpoint for each arity and target. -/
  upper : ℕ → ℕ → ℝ
  lower_limit : ∀ h : ℕ, Tendsto (fun n => (lower h n : ℝ) / n) U
    (𝓝 (h * a + 2 * k * (b - a) - k * (k + 1) * d * P t))
  upper_limit : ∀ h : ℕ, Tendsto (fun n => upper h n / n) U
    (𝓝 (h * a + (h - 2 * (k : ℝ)) * (b - a) + k * (k + 1) * d * P t))
  contains : ∀ h : ℕ, 2 * k ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * r →
    lower h n ≤ z → (z : ℝ) ≤ upper h n → z ∈ S n

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- The limiting left endpoint in original physical units. -/
def PrefixDonor.left (D : PrefixDonor U S P a t) (h : ℕ) : ℝ :=
  h * a + 2 * D.k * (D.b - a) - D.k * (D.k + 1) * D.d * P t

/-- The limiting right endpoint in original physical units. -/
def PrefixDonor.right (D : PrefixDonor U S P a t) (h : ℕ) : ℝ :=
  h * a + (h - 2 * (D.k : ℝ)) * (D.b - a) + D.k * (D.k + 1) * D.d * P t

/-- Extract the Lev block, its upper span bound, and the actual top and difference step of the
same prefix. -/
theorem exists_prefixDonor_with_top (hP : StandingProfile U S P a) (ht : 0 ≤ t) (hp : 0 < P t) :
    ∃ D : PrefixDonor U S P a t, D.b - a ≤ (D.d : ℝ) * (D.k + 1) * P t ∧
      ∃ y : ℕ → ℕ, Tendsto (fun n => (y n : ℝ) / n) U (𝓝 D.b) ∧
        ∀ᶠ n in U, prefixMembers (S n) ⌊t * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n) ∧
          differenceStep (prefixMembers (S n) ⌊t * n⌋₊) (leastPositive (S n)) = D.d := by
  classical
  let X (n : ℕ) := (Finset.Icc 1 ⌊t * n⌋₊).filter (· ∈ S n)
  let lo (n : ℕ) := leastPositive (S n)
  let hi (n : ℕ) := (X n).sup id
  have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := hP.tendsto t
  have hne : ∀ᶠ n in U, (X n).Nonempty := by
    filter_upwards [hmass.eventually (lt_mem_nhds hp)] with n hn
    by_contra! hz
    rw [hz] at hn
    simp at hn
  have hblock : ∀ᶠ n in U, lo n ∈ X n ∧ hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n) := by
    filter_upwards [hne] with n hn
    obtain ⟨z, hz⟩ := hn
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
    have hz0 : 0 < z := (Finset.mem_Icc.mp hzI).1
    have hnonempty : ({z | 0 < z ∧ z ∈ S n} : Set ℕ).Nonempty := ⟨z, hz0, hzS⟩
    have hmin : 0 < lo n ∧ lo n ∈ S n := Nat.sInf_mem hnonempty
    have hlez : lo n ≤ z := Nat.sInf_le ⟨hz0, hzS⟩
    have hmax : hi n ∈ X n := by
      simpa [hi] using Finset.sup_mem_of_nonempty (f := id) (show (X n).Nonempty from ⟨z, hz⟩)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hmin.1, hlez.trans (Finset.mem_Icc.mp hzI).2⟩, hmin.2⟩,
      hmax, ?_⟩
    intro w hw
    obtain ⟨hwI, hwS⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_Icc.mpr ⟨Nat.sInf_le ⟨(Finset.mem_Icc.mp hwI).1, hwS⟩,
      Finset.le_sup (f := id) hw⟩
  have hhiBound : ∀ᶠ n in U, (hi n : ℝ) / n ∈ Set.Icc 0 t := by
    filter_upwards [hblock, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
    have hceil : (hi n : ℝ) ≤ t * n :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn.2.1).1).2).trans
        (Nat.floor_le (by positivity))
    exact ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hn0)).mpr hceil⟩
  obtain ⟨b, _, hbt, hhi⟩ := Shared.boundedTendsto U (fun n => (hi n : ℝ) / n) 0 t hhiBound
  have hlo : Tendsto (fun n => (lo n : ℝ) / n) U (𝓝 a) := hP.scale
  have hlohi : ∀ᶠ n in U, lo n ≤ hi n := hblock.mono fun _ hn => (Finset.mem_Icc.mp (hn.2.2 hn.1)).2
  have hab : a ≤ b := le_of_tendsto_of_tendsto hlo hhi
    (hlohi.mono fun _ hn => div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))
  have hspan : Tendsto (fun n => ((hi n - lo n : ℕ) : ℝ) / n) U (𝓝 (b - a)) := by
    apply (hhi.sub hlo).congr'
    filter_upwards [hlohi] with n hn
    rw [Nat.cast_sub hn, sub_div]
  have hmb : P t = P b := by
    apply tendsto_nhds_unique (f := fun n => ((X n).card : ℝ) / n) hmass
    apply (Shared.profileAlongCutoffs U S P hP.toIsProfile hi b hhi).congr'
    filter_upwards [hblock] with n hn
    have hcut := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn.2.1).1).2
    have heq : (Finset.Icc 1 (hi n)).filter (· ∈ S n) = X n := by
      ext z
      simp only [X, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hz0, hzh⟩, hzS⟩
        exact ⟨⟨hz0, hzh.trans hcut⟩, hzS⟩
      · rintro ⟨⟨hz0, hzt⟩, hzS⟩
        have hzX : z ∈ X n := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz0, hzt⟩, hzS⟩
        exact ⟨⟨hz0, (Finset.mem_Icc.mp (hn.2.2 hzX)).2⟩, hzS⟩
    simp only [semigroupPrefixCard, heq]
  obtain ⟨d, k, r, hd, hk, _, _, hdata, hpacking, hwidth, hmem, hlimit⟩ :=
    Shared.levLimitingBlock U X lo hi (P t) a (b-a) hP.le_atTop hblock hmass hp hlo hspan
  let g (n : ℕ) := levEndpoint ((hi n - lo n) / d) (X n).card
  let L (h n : ℕ) := h * lo n + d * g n
  let R (h n : ℕ) : ℝ := (h * hi n : ℕ) - (d * g n : ℕ)
  have hprefix : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ≤ ⌊t * n⌋₊ → z ∈ S n → (z : ZMod d) = r := by
    filter_upwards [hdata, hblock] with n hn hnX
    intro z hz0 hzE hzS
    have hz : z ∈ X n := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz0, hzE⟩, hzS⟩
    have hdiv : d ∣ z - lo n := by
      rw [← hn.1]
      exact Finset.gcd_dvd hz
    have hz' := (ZMod.natCast_eq_zero_iff (z - lo n) d).mpr hdiv
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hnX.2.2 hz)).1, hn.2.2, sub_eq_zero] at hz'
    exact hz'
  refine ⟨⟨b, d, k, r, hab, hbt, hmb, hd, hk, hpacking, hdata.mono (fun _ hn => hn.2.2),
    hprefix, L, R, fun h => (hlimit h).1, fun h => ?_, fun h hh => ?_⟩, hwidth, hi, hhi, ?_⟩
  · simpa only [R, sub_div] using (hlimit h).2
  · filter_upwards [hmem h hh] with n hn
    intro z hz hzL hzR
    have huz : z + d * g n ≤ h * hi n := by
      have hR : (z : ℝ) + (d * g n : ℕ) ≤ (h * hi n : ℕ) := by dsimp [R] at hzR; linarith
      exact_mod_cast hR
    obtain ⟨xs, _, hxs, rfl⟩ := Reciprocal.mem_repeatedSumset.mp (hn z hz hzL huz)
    exact (S n).list_sum_mem fun x hx => (Finset.mem_filter.mp (hxs x hx)).2
  · filter_upwards [hblock, hdata] with n hn hnd
    exact ⟨hn.2.2, hnd.1⟩

/-- A positive-mass prefix has a translated Lev block and the upper span bound of its type. -/
theorem exists_prefixDonor_with_span (hP : StandingProfile U S P a) (ht : 0 ≤ t) (hp : 0 < P t) :
    ∃ D : PrefixDonor U S P a t, D.b - a ≤ (D.d : ℝ) * (D.k + 1) * P t := by
  obtain ⟨D, hw, -⟩ := exists_prefixDonor_with_top hP ht hp
  exact ⟨D, hw⟩

/-- A positive-mass prefix has a translated Lev block with the actual least member at its left. -/
theorem exists_prefixDonor (hP : StandingProfile U S P a) (ht : 0 ≤ t) (hp : 0 < P t) :
    Nonempty (PrefixDonor U S P a t) := by
  obtain ⟨D, -⟩ := exists_prefixDonor_with_span hP ht hp
  exact ⟨D⟩

/-- An omitted target cannot strictly straddle a donor interval on its own lattice. -/
theorem PrefixDonor.no_straddle (D : PrefixDonor U S P a t) (hP : StandingProfile U S P a)
    {h : ℕ} (hh : 2 * D.k ≤ h) (hclass : ∀ᶠ n : ℕ in U, (n : ZMod D.d) = h * D.r) :
    ¬ (D.left h < 1 ∧ 1 < D.right h) := by
  rintro ⟨hL, hR⟩
  have hhit : ∀ᶠ n in U, n ∈ S n := Shared.strictStraddle U S D.d
    (fun n => D.lower h n) (D.upper h) (D.left h) (D.right h) hP.le_atTop
    (D.lower_limit h) (D.upper_limit h) hL hR (by
      filter_upwards [D.contains h hh, hclass] with n hn hclassn
      intro z hzL hzR hz
      exact hn z (hz.trans hclassn) (by exact_mod_cast hzL) hzR)
  obtain ⟨n, hn, hm⟩ := (hP.omits.and hhit).exists
  exact hn hm

/-- Divisibility of the arity and target supplies compatibility with the donor lattice. -/
theorem PrefixDonor.no_straddle_of_dvd (D : PrefixDonor U S P a t) (hP : StandingProfile U S P a)
    {h : ℕ} (hh : 2 * D.k ≤ h) (hdh : D.d ∣ h) (hdn : ∀ᶠ n in U, D.d ∣ n) :
    ¬ (D.left h < 1 ∧ 1 < D.right h) := by
  apply D.no_straddle hP hh
  filter_upwards [hdn] with n hn
  rw [(ZMod.natCast_eq_zero_iff n D.d).mpr hn, (ZMod.natCast_eq_zero_iff h D.d).mpr hdh, zero_mul]

end Erdos361.A10
