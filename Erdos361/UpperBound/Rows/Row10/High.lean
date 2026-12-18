module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.RankHigh.Cover
import Erdos361.UpperBound.MiddleInverse
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # High minimum scales in the order-five comparison -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

/-- The positive members of a submonoid through a finite cutoff. -/
private noncomputable def eligiblePrefix (S : AddSubmonoid ℕ) (E : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 E).filter (· ∈ S)

/-- Membership in the positive prefix. -/
private theorem mem_eligiblePrefix {S : AddSubmonoid ℕ} {E z : ℕ} :
    z ∈ eligiblePrefix S E ↔ 0 < z ∧ z ≤ E ∧ z ∈ S := by
  classical
  simp only [eligiblePrefix, Finset.mem_filter, Finset.mem_Icc, Nat.one_le_iff_ne_zero,
    Nat.pos_iff_ne_zero, and_assoc]

/-- A positive-mass prefix has a limiting maximum, and its mass is unchanged at that maximum. -/
private theorem prefix_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} {E : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c)) (hm : 0 < P c) :
    ∃ (B : ℕ → ℕ) (b : ℝ), a ≤ b ∧ b ≤ c ∧ P b = P c ∧
      (∀ᶠ n in (U : Filter ℕ), leastPositive (S n) ∈ eligiblePrefix (S n) (E n) ∧
        B n ∈ eligiblePrefix (S n) (E n) ∧ eligiblePrefix (S n) (E n) ⊆
          Finset.Icc (leastPositive (S n)) (B n)) ∧
      Tendsto (fun n => (B n : ℝ) / n) U (𝓝 b) := by
  classical
  let B (n : ℕ) : ℕ := (eligiblePrefix (S n) (E n)).sup id
  have hm' : Tendsto (fun n => ((eligiblePrefix (S n) (E n)).card : ℝ) / n) U (𝓝 (P c)) :=
    Shared.profileAlongCutoffs U S P hP.toIsProfile E c hE
  have hne : ∀ᶠ n in (U : Filter ℕ), (eligiblePrefix (S n) (E n)).Nonempty := by
    filter_upwards [hm'.eventually (lt_mem_nhds hm)] with n hn
    by_contra! hempty
    rw [hempty] at hn
    simp at hn
  have hmem : ∀ᶠ n in (U : Filter ℕ), leastPositive (S n) ∈ eligiblePrefix (S n) (E n) ∧
      B n ∈ eligiblePrefix (S n) (E n) ∧ eligiblePrefix (S n) (E n) ⊆
        Finset.Icc (leastPositive (S n)) (B n) := by
    filter_upwards [hne] with n hne
    obtain ⟨z, hz⟩ := hne
    obtain ⟨hz0, hzE, hzS⟩ := mem_eligiblePrefix.mp hz
    have hx := Nat.sInf_mem (show {w | 0 < w ∧ w ∈ S n}.Nonempty from ⟨z, hz0, hzS⟩)
    have hxz : leastPositive (S n) ≤ z := Nat.sInf_le ⟨hz0, hzS⟩
    have hB : B n ∈ eligiblePrefix (S n) (E n) := by
      simpa [B] using (Finset.sup_mem_of_nonempty (f := id) (show
        (eligiblePrefix (S n) (E n)).Nonempty from ⟨z, hz⟩))
    refine ⟨mem_eligiblePrefix.mpr ⟨hx.1, hxz.trans hzE, hx.2⟩, hB, fun y hy => ?_⟩
    obtain ⟨hy0, -, hyS⟩ := mem_eligiblePrefix.mp hy
    exact Finset.mem_Icc.mpr ⟨Nat.sInf_le ⟨hy0, hyS⟩, Finset.le_sup (f := id) hy⟩
  have hle : ∀ᶠ n in (U : Filter ℕ), B n ≤ E n := hmem.mono fun _ hn =>
    (mem_eligiblePrefix.mp hn.2.1).2.1
  obtain ⟨b, -, -, hb⟩ := Shared.boundedTendsto U (fun n => (B n : ℝ) / n) 0 (c + 1) (by
    filter_upwards [hle, hE.eventually (gt_mem_nhds (lt_add_one c))] with n hn hE'
    exact ⟨by positivity, (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)).trans hE'.le⟩)
  have hab : a ≤ b := le_of_tendsto_of_tendsto hP.scale hb (hmem.mono fun n hn =>
    div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp (hn.2.2 hn.1)).2) (by positivity))
  have hbc : b ≤ c := le_of_tendsto_of_tendsto hb hE (hle.mono fun _ h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))
  have hcards : ∀ᶠ n in (U : Filter ℕ), semigroupPrefixCard (S n) (B n) =
      (eligiblePrefix (S n) (E n)).card := by
    filter_upwards [hmem, hle] with n hn hle'
    change (eligiblePrefix (S n) (B n)).card = _
    congr 1
    ext z
    simp only [mem_eligiblePrefix]
    constructor
    · exact fun h => ⟨h.1, h.2.1.trans hle', h.2.2⟩
    · intro h
      have hz := Finset.mem_Icc.mp (hn.2.2 (mem_eligiblePrefix.mpr h))
      exact ⟨h.1, hz.2, h.2.2⟩
  have hPeq : P b = P c := tendsto_nhds_unique
    (Shared.profileAlongCutoffs U S P hP.toIsProfile B b hb)
    (hm'.congr' (hcards.mono fun _ heq => by simp only [heq]))
  exact ⟨B, b, hab, hbc, hPeq, hmem, hb⟩

/-- The inverse bound on multiples of six below one third. -/
private theorem prefix_inverse_below {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n ∧ 0 < leastPositive (S n)) (hb0 : 0 ≤ b)
    (hb : b ≤ 1 / 3) : P b ≤ b / 4 := by
  have hthreshold := middleThreshold_inverse (d := 6) (q := 4) (by decide)
    (fun j hj hlt => by interval_cases j <;> decide) hb0 (by norm_num; linarith)
  exact (hthreshold.scaledPrefixBound a a).profile_le hP hS le_rfl le_rfl

/-- The inverse bound gives a lower bound on a cutoff in terms of its prefix mass. -/
private theorem prefix_inverse {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n ∧ 0 < leastPositive (S n)) (hb0 : 0 ≤ b) :
    min (4 * P b) (1 / 3) ≤ b := by
  rcases le_or_gt b (1 / 3) with hb | hb
  · exact (min_le_left ..).trans (by linarith [prefix_inverse_below hP hS hb0 hb])
  · exact (min_le_right ..).trans hb.le

/-- The limiting lower endpoint of the interval in the sum of `h` donor copies. -/
private noncomputable def donorLower (a b m : ℝ) (d k h : ℕ) : ℝ :=
  h * a + 2 * k * (b - a) - k * (k + 1) * d * m

/-- The limiting upper endpoint of the interval in the sum of `h` donor copies. -/
private noncomputable def donorUpper (a b m : ℝ) (d k h : ℕ) : ℝ :=
  h * a + (h - 2 * k) * (b - a) + k * (k + 1) * d * m

/-- A dense donor of span less than three times its mass has one of three Lev types. A
sum of sufficiently many copies at step one, or an even number at step two, cannot
have open interval endpoints on opposite sides of the target. -/
private theorem exists_dense_donor_type {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b m : ℝ} {X : ℕ → Finset ℕ} {A B : ℕ → ℕ}
    (hP : StandingProfile U S P a) (h6 : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n)
    (hX : ∀ᶠ n in (U : Filter ℕ), A n ∈ X n ∧ B n ∈ X n ∧ X n ⊆ Finset.Icc (A n) (B n))
    (hXS : ∀ᶠ n in (U : Filter ℕ), ∀ z ∈ X n, z ∈ S n)
    (hA : Tendsto (fun n => (A n : ℝ) / n) U (𝓝 a))
    (hB : Tendsto (fun n => (B n : ℝ) / n) U (𝓝 b))
    (hm : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 m))
    (hm0 : 0 < m) (hspan : b - a < 3 * m) :
    ∃ d k : ℕ, ((d = 1 ∧ k = 1) ∨ (d = 2 ∧ k = 1) ∨ (d = 1 ∧ k = 2)) ∧
      d * k * m ≤ b - a ∧ b - a ≤ d * (k + 1) * m ∧
      ∀ h : ℕ, 2 * k ≤ h → (d = 1 ∨ d = 2 ∧ Even h) →
        1 ≤ donorLower a b m d k h ∨ donorUpper a b m d k h ≤ 1 := by
  have hspanlim : Tendsto (fun n => ((B n - A n : ℕ) : ℝ) / n) U (𝓝 (b - a)) := by
    refine (hB.sub hA).congr' (hX.mono fun n hn => ?_)
    have hAB := (Finset.mem_Icc.mp (hn.2.2 hn.1)).2
    simp only [Nat.cast_sub hAB, sub_div]
  obtain ⟨d, k, ρ, hd, hk, -, -, -, hspanlo, hspanhi, hblock, hlimits⟩ :=
    Shared.levLimitingBlock U X A B m a (b - a) hP.le_atTop hX hm hm0 hA hspanlim
  have hdk : d * k ≤ 2 := by
    by_contra! hh
    have hdk' : (3 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast (show 3 ≤ d * k by omega)
    linarith only [mul_le_mul_of_nonneg_right hdk' hm0.le, hspanlo, hspan]
  have hd2 := (Nat.le_mul_of_pos_right d (by omega : 0 < k)).trans hdk
  have hk2 := (Nat.le_mul_of_pos_left k (by omega : 0 < d)).trans hdk
  refine ⟨d, k, ?_, hspanlo, hspanhi, fun h hh hmod => ?_⟩
  · interval_cases d <;> interval_cases k <;> omega
  by_contra! hbad
  have hL : Tendsto (fun n => ((h * A n + d * levEndpoint ((B n - A n) / d) (X n).card : ℕ) : ℝ) / n)
      U (𝓝 (donorLower a b m d k h)) := (hlimits h).1
  have hH := (hlimits h).2
  suffices hfalse : ∀ᶠ n in (U : Filter ℕ), False from hfalse.exists.elim fun _ h => h
  filter_upwards [hL.eventually (gt_mem_nhds hbad.1), hH.eventually (lt_mem_nhds hbad.2),
    hblock h hh, h6, hXS, hP.le_atTop (eventually_gt_atTop 0), hP.omits]
    with n hnL hnH hnblock hn6 hnXS hn0 hnmiss
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hres : (n : ZMod d) = h * ρ := by
    rcases hmod with rfl | ⟨rfl, hEven⟩
    · exact Subsingleton.elim _ _
    · have hn2 : 2 ∣ n := (by decide : 2 ∣ 6).trans hn6
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hn2, hEven.natCast_zmod_two, zero_mul]
  have hlow : h * A n + d * levEndpoint ((B n - A n) / d) (X n).card ≤ n := by
    have hh' := ((div_lt_iff₀ hnR).mp hnL).le
    rw [one_mul] at hh'
    exact_mod_cast hh'
  have hhigh : n + d * levEndpoint ((B n - A n) / d) (X n).card ≤ h * B n := by
    have hh' : (1 : ℝ) < ((h * B n : ℕ) : ℝ) / n -
        ((d * levEndpoint ((B n - A n) / d) (X n).card : ℕ) : ℝ) / n := hnH
    rw [← sub_div, lt_div_iff₀ hnR, one_mul] at hh'
    exact_mod_cast (show (n : ℝ) + ((d * levEndpoint ((B n - A n) / d) (X n).card : ℕ) : ℝ) ≤
      ((h * B n : ℕ) : ℝ) by linarith)
  have hhit := hnblock n hres hlow hhigh
  have hm' : n ∈ S n := by
    obtain ⟨zs, -, hzs, rfl⟩ := Reciprocal.mem_repeatedSumset.mp (show n ∈ Reciprocal.repeatedSumset (X n) h from hhit)
    exact (S _).list_sum_mem fun z hz => hnXS z (hzs z hz)
  exact hnmiss hm'

/-- The triple and quadruple endpoint inequalities exclude both parameter-one types. -/
private theorem direct_donor_types {a b c m r : ℝ} {d k : ℕ}
    (ha0 : 0 ≤ a) (hb : 1 / 3 < b) (hbc : b ≤ c) (hm : r < m) (hwidth : c ≤ 4 * r)
    (h3 : 3 * c - 3 * r ≤ 1) (_h4 : 4 * c - 8 * r ≤ 1)
    (htype : (d = 1 ∧ k = 1) ∨ (d = 2 ∧ k = 1) ∨ (d = 1 ∧ k = 2))
    (hlo : d * k * m ≤ b - a) (hhi : b - a ≤ d * (k + 1) * m)
    (havoid : ∀ h : ℕ, 2 * k ≤ h → (d = 1 ∨ d = 2 ∧ Even h) →
      1 ≤ donorLower a b m d k h ∨ donorUpper a b m d k h ≤ 1) :
    d = 1 ∧ k = 2 := by
  rcases htype with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
  · exfalso
    have h3avoid := havoid 3 (by decide) (Or.inl rfl)
    have h4avoid := havoid 4 (by decide) (Or.inl rfl)
    norm_num [donorLower, donorUpper] at hlo hhi h3avoid h4avoid
    rcases h3avoid with h3avoid | h3avoid <;> rcases h4avoid with h4avoid | h4avoid <;> linarith
  · exfalso
    have h4avoid := havoid 4 (by decide) (Or.inr ⟨rfl, by decide⟩)
    norm_num [donorLower, donorUpper] at hlo hhi h4avoid
    rcases h4avoid with h4avoid | h4avoid <;> linarith only [_h4, hb, ha0, hbc, hm, hlo, hhi, h4avoid]
  · exact h

/-- Extract the limiting maximum and the Lev type for a positive-mass dense prefix. -/
private theorem prefix_donor_at_cutoff {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} {E : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h6 : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n)
    (hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c)) (hm : 0 < P c)
    (hspan : c - a < 3 * P c) :
    ∃ (B : ℕ → ℕ) (b : ℝ) (d k : ℕ), a ≤ b ∧ b ≤ c ∧ P b = P c ∧
      (∀ᶠ n in (U : Filter ℕ), leastPositive (S n) ∈ eligiblePrefix (S n) (E n) ∧
        B n ∈ eligiblePrefix (S n) (E n) ∧ eligiblePrefix (S n) (E n) ⊆
          Finset.Icc (leastPositive (S n)) (B n)) ∧
      Tendsto (fun n => (B n : ℝ) / n) U (𝓝 b) ∧
      ((d = 1 ∧ k = 1) ∨ (d = 2 ∧ k = 1) ∨ (d = 1 ∧ k = 2)) ∧
      d * k * P c ≤ b - a ∧ b - a ≤ d * (k + 1) * P c ∧
      ∀ h : ℕ, 2 * k ≤ h → (d = 1 ∨ d = 2 ∧ Even h) →
        1 ≤ donorLower a b (P c) d k h ∨ donorUpper a b (P c) d k h ≤ 1 := by
  obtain ⟨B, b, hab, hbc, hPeq, hmem, hb⟩ := prefix_donor hP hE hm
  have hmass : Tendsto (fun n => ((eligiblePrefix (S n) (E n)).card : ℝ) / n) U (𝓝 (P c)) :=
    Shared.profileAlongCutoffs U S P hP.toIsProfile E c hE
  obtain ⟨d, k, htype, hlo, hhi, havoid⟩ := exists_dense_donor_type hP h6 hmem
    (Eventually.of_forall fun _ _ hz => (mem_eligiblePrefix.mp hz).2.2)
    hP.scale hb hmass hm (by linarith)
  exact ⟨B, b, d, k, hab, hbc, hPeq, hmem, hb, htype, hlo, hhi, havoid⟩

/-- For cutoffs through `7/16`, the order-five bound holds when the minimum scale is at least
`1/2 - c`. The fourfold translated Lev intervals handle step two and parameter two. -/
theorem row10_high_lower_scaled {c : ℝ} (hcl : 9 / 22 ≤ c) (hch : c ≤ 7 / 16) :
    ScaledPrefixBound 6 c (2 / 5 * c - 1 / 20) (1 / 2 - c) c := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha0 ha _ hm
  let E (n : ℕ) : ℕ := ⌊c * n⌋₊
  let r := (2 * c - 1 / 4) / 5
  have hm' : r < P c := by dsimp [r]; linarith
  have hgates := Certificates.RankHigh.lowerGates_of_mem hcl hch
  change 1 / 12 ≤ r ∧ (4 * c - 1) / 6 ≤ r ∧ c ≤ 4 * r ∧ 3 * c - 3 * r ≤ 1 ∧
    4 * c - 8 * r ≤ 1 at hgates
  obtain ⟨hr, hH, hw, h3, h4⟩ := hgates
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (show 0 ≤ c by linarith)))
  obtain ⟨B, b, d, k, hab, hbc, hpeq, hmem, hbt, htype, hlo, hhi, havoid⟩ :=
    prefix_donor_at_cutoff hP (hS.mono fun _ h => h.1) hE (by linarith) (by linarith)
  have hb : 1 / 3 < b := by
    by_contra! hle
    have hbound := prefix_inverse_below hP hS (ha0.trans hab) hle
    rw [hpeq] at hbound
    linarith
  obtain ⟨rfl, rfl⟩ := direct_donor_types ha0 hb hbc hm' hw h3 h4 htype hlo hhi havoid
  have h := havoid 4 (by decide) (Or.inl rfl)
  norm_num [donorLower, donorUpper] at h
  rcases h with h | h <;> linarith

/-- Trim the slab paired by reflection in the target minus the least positive member. -/
private theorem reflected_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b : ℝ} {B : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n in (U : Filter ℕ), leastPositive (S n) ∈ S n)
    (hB : Tendsto (fun n => (B n : ℝ) / n) U (𝓝 b))
    (htop : a + b < 1) (hwidth : 0 < a - (1 - 2 * b)) :
    ∃ E : ℕ → ℕ, Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (1 - a - b)) ∧
      P b - (a - (1 - 2 * b)) / 2 ≤ P (1 - a - b) := by
  let y (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := n - y n - B n - 1
  have hpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hbudget : ∀ᶠ n in (U : Filter ℕ), y n + B n + 1 ≤ n := by
    have hlim := (hP.scale.add hB).add hone
    simp only [add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds htop), hpos] with n hn hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    simp only [← add_div] at hn
    have hh := (div_lt_iff₀ hnR).mp hn
    rw [one_mul] at hh
    exact_mod_cast hh.le
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (1 - a - b)) := by
    have hlim : Tendsto (fun n => 1 - (y n : ℝ) / n - (B n : ℝ) / n - 1 / (n : ℝ)) U
        (𝓝 (1 - a - b)) := by
      simpa only [sub_zero] using (((tendsto_const_nhds.sub hP.scale).sub hB).sub hone)
    refine hlim.congr' ?_
    filter_upwards [hbudget, hpos] with n hn hnpos
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
    simp only [E, Nat.cast_sub (by omega : y n ≤ n), Nat.cast_sub (by omega : B n ≤ n - y n),
      Nat.cast_sub (by omega : 1 ≤ n - y n - B n), sub_div, Nat.cast_one, div_self hnR]
  have hEB : ∀ᶠ n in (U : Filter ℕ), E n ≤ B n := by
    filter_upwards [(hB.sub hE).eventually (lt_mem_nhds (by linarith : 0 < b - (1 - a - b))), hpos]
      with n hn hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [← sub_div, lt_div_iff₀ hnR, zero_mul] at hn
    exact_mod_cast (sub_nonneg.mp hn.le)
  have hBp := Shared.profileAlongCutoffs U S P hP.toIsProfile B b hB
  have hEp := Shared.profileAlongCutoffs U S P hP.toIsProfile E (1 - a - b) hE
  have hlim := (hBp.sub hEp).const_mul 2
  refine ⟨E, hE, ?_⟩
  have hcount := le_of_tendsto_of_tendsto hlim (hB.sub hE) ?_
  · linarith
  filter_upwards [hbudget, hEB, hx, hP.omits, hpos] with n hbudget hEB hx hmiss hnpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hqmiss : n - y n ∉ S n := by
    intro hq
    have := (S n).add_mem hx hq
    rw [Nat.add_sub_of_le (by omega : y n ≤ n)] at this
    exact hmiss this
  have hpair := Shared.pairCount_prefix (a := E n) (b := B n) hqmiss hEB (by omega)
  rw [show n - y n - B n - 1 = E n from rfl,
    show n - y n - E n - 1 = B n by dsimp [E]; omega] at hpair
  have hpair' : 2 * (semigroupPrefixCard (S n) (B n) : ℝ) + E n ≤
      (B n : ℝ) + 2 * (semigroupPrefixCard (S n) (E n) : ℝ) := by
    exact_mod_cast (show 2 * semigroupPrefixCard (S n) (B n) + E n ≤
      B n + 2 * semigroupPrefixCard (S n) (E n) by omega)
  simp only [← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hnR]
  linarith

/-- The order-five bound above `7/16` at minimum scale at least `2c - 6R(c)`. When
the original fourfold interval lies past the target, reflection bounds the mass lost by
trimming its terminal slab. The retained donor has a fourfold interval containing the target. -/
theorem row10_high_upper_scaled {c : ℝ} (hcl : 7 / 16 ≤ c) (hch : c ≤ 17 / 36) :
    ScaledPrefixBound 6 c (2 / 5 * c - 1 / 20) (2 * c - 6 * ((2 * c - 1 / 4) / 5)) c := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha0 ha _ hexcess
  let E (n : ℕ) : ℕ := ⌊c * n⌋₊
  let r := (2 * c - 1 / 4) / 5
  let m := P c
  have hm : r < m := by dsimp [r, m]; linarith
  have ha' : 2 * c - 6 * r ≤ a := ha
  have hgates := Certificates.RankHigh.upperGates_of_mem hcl hch
  change 1 / 12 ≤ r ∧ 3 * r ≤ c ∧ 4 * c - 8 * r ≤ 1 ∧ 3 * c - 3 * r ≤ 1 ∧ c ≤ 4 * r ∧
    1 ≤ 4 * (2 * c - 6 * r) + 6 * r ∧ 1 / 2 - 3 * r ≤ 2 * c - 6 * r ∧
    0 ≤ 1 - 3 * c + 4 * r ∧ c ≤ 1 / 2 ∧ 1 ≤ 2 * c - 6 * r + 6 * r + 3 * (1 - 2 * c) ∧
    1 ≤ 8 * r + 4 * (1 - 2 * c) ∧ 0 ≤ 16 * r + 4 - 13 * c ∧ 4 * r ≤ 2 / 3 at hgates
  obtain ⟨hr, hspan, h4, h3, hw, hfirst, hslab, hretain, hc2, hnew2, hnew21, hmass, hcut⟩ := hgates
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (show 0 ≤ c by linarith)))
  obtain ⟨B, b, d, k, hab, hbc, hpeq, hmem, hbt, htype, hlo, hhi, havoid⟩ :=
    prefix_donor_at_cutoff hP (hS.mono fun _ h => h.1) hE (show 0 < m by linarith)
      (show c - a < 3 * m by linarith)
  have hPm : P b = m := hpeq
  have hb : 1 / 3 < b := by
    by_contra! hle
    have hinv := prefix_inverse_below hP hS (ha0.trans hab) hle
    rw [hPm] at hinv
    linarith
  obtain ⟨rfl, rfl⟩ := direct_donor_types ha0 hb hbc (show r < P c from hm) hw h3 h4 htype hlo hhi havoid
  have hold := havoid 4 (by decide) (Or.inl rfl)
  norm_num [donorLower, donorUpper] at hold hlo
  change 2 * m ≤ b - a at hlo
  have hleft : 1 ≤ 4 * b - 6 * m := by
    rcases hold with h | h <;> linarith
  have ha_le : a ≤ c - 2 * m := by linarith
  have htrim_pos : 0 < a - (1 - 2 * b) := by linarith
  have htop : a + b < 1 := by linarith
  obtain ⟨E', hE', hkeep⟩ := reflected_trim hP (hmem.mono fun _ h => (mem_eligiblePrefix.mp h.1).2.2)
    hbt htop htrim_pos
  let m' := P (1 - a - b)
  have hkeep' : m - (a - (1 - 2 * b)) / 2 ≤ m' := by simpa only [hPm] using hkeep
  have hm0 : 0 < m' := by linarith
  have hspan' : 1 - a - b - a < 3 * m' := by linarith
  obtain ⟨B', b', d', k', hab', hbc', hpeq', -, -, htype', hlo', hhi', havoid'⟩ :=
    prefix_donor_at_cutoff hP (hS.mono fun _ h => h.1) hE' hm0 hspan'
  have hinv' : min (4 * m') (1 / 3) ≤ b' := by
    have h := prefix_inverse hP hS (ha0.trans hab')
    rwa [hpeq'] at h
  rcases htype' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := havoid' 4 (by decide) (Or.inl rfl)
    norm_num [donorLower, donorUpper] at h
    rcases h with h | h
    · linarith
    · rcases le_total (4 * m') (1 / 3) with hle | hle
      · rw [min_eq_left hle] at hinv'
        linarith
      · rw [min_eq_right hle] at hinv'
        linarith
  · have h := havoid' 4 (by decide) (Or.inr ⟨rfl, by decide⟩)
    norm_num [donorLower, donorUpper] at h hlo'
    rcases h with h | h <;> linarith
  · have h := havoid' 4 (by decide) (Or.inl rfl)
    norm_num [donorLower, donorUpper] at h
    rcases h with h | h <;> linarith

end Erdos361
