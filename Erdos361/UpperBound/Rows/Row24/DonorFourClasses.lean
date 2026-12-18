module

public import Erdos361.UpperBound.Rows.Row19.Donors
public import Erdos361.UpperBound.Rows.Row24.PackingDonor
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: class profiles for the step-four donor

The short donor occupies one residue class. Its reflected Lev blocks
give class-specific gaps, and its mass and class density bound the
one-sided signed donor rows.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Row19 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

private theorem classProfile_le_profile (hP : StandingProfile U S P a) (d r : ℕ) (u : ℝ) :
    classProfile U S d r u ≤ P u := by
  refine le_of_tendsto_of_tendsto' (tendsto_classProfile hP d r u) (hP.tendsto u) fun n => ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  change ((classMembers (S n) d r ⌊u * n⌋₊).card : ℝ) ≤ semigroupPrefixCard (S n) ⌊u * n⌋₊
  rw [← card_prefixMembers]
  exact_mod_cast Finset.card_filter_le _ _

private theorem classProfile_nonneg (hP : StandingProfile U S P a) (d r : ℕ) (u : ℝ) :
    0 ≤ classProfile U S d r u :=
  ge_of_tendsto' (tendsto_classProfile hP d r u) fun _ => by positivity

/-- Every class profile is zero at cutoffs at or below the least scale. -/
theorem classProfile_zero_below_scale (hP : StandingProfile U S P a) (d r : ℕ) {u : ℝ} (hu : u ≤ a) :
    classProfile U S d r u = 0 := by
  have h := classProfile_le_profile hP d r u
  rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale u hu] at h
  exact h.antisymm (classProfile_nonneg hP d r u)

/-- The class site bound also applies when an affine cutoff is negative. -/
theorem classProfile_site (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    {d : ℕ} (hd : 0 < d) (r : ℕ) {u v : ℝ} (huv : u ≤ v) :
    classProfile U S d r v - classProfile U S d r u ≤ (v - u) / d := by
  by_cases hu : 0 ≤ u
  · exact classProfile_sub_le hP hd r hu huv
  have hu' : u ≤ 0 := le_of_not_ge hu
  rw [classProfile_zero_below_scale hP d r (hu'.trans ha), sub_zero]
  by_cases hv : 0 ≤ v
  · have h := classProfile_sub_le hP hd r (α := 0) (β := v) le_rfl hv
    simp only [classProfile_zero_below_scale hP d r ha, sub_zero] at h
    exact h.trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg d))
  · rw [classProfile_zero_below_scale hP d r ((le_of_not_ge hv).trans ha)]
    exact div_nonneg (sub_nonneg.mpr huv) (Nat.cast_nonneg d)

/-- Up to the donor cutoff, the occupied class contains the entire profile. -/
theorem classProfile_eq_donor_prefix (hP : StandingProfile U S P a)
    (D : A10.PrefixDonor U S P a t) (r : ℕ) {u : ℝ} (hu : u ≤ t) :
    classProfile U S D.d r u = if r = D.r.val then P u else 0 := by
  have castClass : ∀ {z : ℕ}, (z : ZMod D.d) = D.r → z % D.d = D.r.val := fun h => by
    rw [← ZMod.val_natCast, h]
  by_cases hr : r = D.r.val
  · rw [ite_eq_left hr]
    refine tendsto_nhds_unique (tendsto_classProfile hP D.d r u) ((hP.tendsto u).congr' ?_)
    filter_upwards [D.prefix_class] with n hclass
    have hcast := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n))
    have hset : classMembers (S n) D.d r ⌊u * n⌋₊ = prefixMembers (S n) ⌊u * n⌋₊ := by
      refine Finset.filter_eq_self.mpr fun z hz => ?_
      obtain ⟨⟨hz₀, hz₁⟩, hzS⟩ := mem_prefixMembers.mp hz
      exact (castClass (hclass z hz₀ (hz₁.trans hcast) hzS)).trans hr.symm
    rw [hset, card_prefixMembers, prefixDensity]
  · rw [ite_eq_right hr]
    refine tendsto_nhds_unique (tendsto_classProfile hP D.d r u) (tendsto_const_nhds.congr' ?_)
    filter_upwards [D.prefix_class] with n hclass
    have hcast := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n))
    have hset : classMembers (S n) D.d r ⌊u * n⌋₊ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hz, hzclass⟩ := Finset.mem_filter.mp hz
      obtain ⟨⟨hz₀, hz₁⟩, hzS⟩ := mem_prefixMembers.mp hz
      exact hr (hzclass.symm.trans (castClass (hclass z hz₀ (hz₁.trans hcast) hzS)))
    rw [hset, Finset.card_empty, Nat.cast_zero, zero_div]

/-- At the donor top, its occupied class has the full donor mass. -/
theorem classProfile_eq_donor_mass (hP : StandingProfile U S P a)
    (D : A10.PrefixDonor U S P a t) :
    classProfile U S D.d D.r.val D.b = P t := by
  rw [classProfile_eq_donor_prefix hP D _ D.b_le, ite_eq_left rfl, ← D.mass_eq]

/-- The mass and density rows for the unique occupied donor class. -/
theorem classProfile_donor_rows (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (D : A10.PrefixDonor U S P a t) :
    (∀ u ≤ t, classProfile U S D.d D.r.val u ≤ P t) ∧
    (∀ u, D.b ≤ u → P t ≤ classProfile U S D.d D.r.val u) ∧
    (∀ u ≤ D.b, P t - (D.b - u) / D.d ≤ classProfile U S D.d D.r.val u) := by
  have hmass := classProfile_eq_donor_mass hP D
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [classProfile_eq_donor_prefix hP D _ hu, ite_eq_left rfl]
    exact profile_monotone hP.toIsProfile hu
  · intro u hu
    simpa only [hmass] using classProfile_mono hP D.d D.r.val hu
  · intro u hu
    have h := classProfile_site hP ha D.d_pos D.r.val hu
    rw [hmass] at h
    linarith

/-- A closed reflected Lev interval has zero mass in each compatible class. -/
theorem classProfile_eq_of_donor_gap (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 ≤ a)
    (D : A10.PrefixDonor U S P a t) (hd : D.d ∣ 420) {h j r : ℕ}
    (hh : 2 * D.k ≤ h) (hj : 0 < j)
    (hclass : (h : ZMod D.d) * D.r + (j : ZMod D.d) * (r : ZMod D.d) = 0)
    {u v : ℝ} (huv : u ≤ v) (hL : (1 - D.right h) / j ≤ u) (hR : v ≤ (1 - D.left h) / j) :
    classProfile U S D.d r v = classProfile U S D.d r u := by
  rcases le_or_gt v 0 with hv | hv
  · rw [classProfile_zero_below_scale hP _ _ (hv.trans ha),
      classProfile_zero_below_scale hP _ _ (huv.trans (hv.trans ha))]
  have hstart : 0 ≤ D.left h := ge_of_tendsto' (D.lower_limit h) fun _ => by positivity
  have htarget : ∀ᶠ n : ℕ in U, (n : ZMod D.d) = (h : ZMod D.d) * D.r + (j : ZMod D.d) * r :=
    h420.mono fun n hn => ((ZMod.natCast_eq_zero_iff n D.d).mpr (hd.trans hn)).trans hclass.symm
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hgap := classGap_of_fill hP hj (D.lower_limit h) (D.upper_limit h) (by
    filter_upwards [D.contains h hh] with n hn
    intro z hz hzL hzR
    exact hn z hz (by exact_mod_cast hzL) hzR) htarget
  have htop : classProfile U S D.d r v = classProfile U S D.d r (max 0 u) := by
    refine classProfile_eq_of_gap hP D.d_pos (le_max_left _ _) (max_le hv.le huv) ?_
    intro lo hi hlo hhi
    refine hgap lo hi (lt_of_le_of_lt (hL.trans (le_max_right _ _)) hlo) (hhi.trans_le hR) ?_
    have h := (lt_div_iff₀ hj').mp (hhi.trans_le hR)
    linarith
  rcases le_or_gt 0 u with hu | hu
  · simpa only [max_eq_right hu] using htop
  · rw [max_eq_left hu.le, classProfile_zero_below_scale hP _ _ ha] at htop
    rwa [classProfile_zero_below_scale hP _ _ (hu.le.trans ha)]

private theorem class_count_of_fill {M : AddSubmonoid ℕ} {r A B : ℕ} (hr : r < 4) (hAB : A ≤ B)
    (hfill : ∀ z : ℕ, A < z → z ≤ B → z % 4 = r → z ∈ M) :
    ((B : ℝ) - A) / 4 - 2 ≤
      ((classMembers M 4 r B).card : ℝ) - (classMembers M 4 r A).card := by
  classical
  have hsub := classMembers_mono M 4 r hAB
  have hcount := Finset.card_le_card_of_injOn (fun k : ℕ => 4 * k + r)
    (s := Finset.Ioo (A / 4) (B / 4)) (t := classMembers M 4 r B \ classMembers M 4 r A)
    (fun k hk => by
      have hk' := Finset.mem_Ioo.mp (Finset.mem_coe.mp hk)
      have hA : A < 4 * k + r := by omega
      have hB : 4 * k + r ≤ B := by omega
      have hz : (4 * k + r) % 4 = r := by omega
      apply Finset.mem_coe.mpr
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_prefixMembers.mpr
        ⟨⟨(Nat.zero_le A).trans_lt hA, hB⟩, hfill _ hA hB hz⟩, hz⟩, ?_⟩
      intro hm
      exact (not_le_of_gt hA) (mem_prefixMembers.mp (Finset.mem_filter.mp hm).1).1.2)
    (fun k _ l _ h => by
      change 4 * k + r = 4 * l + r at h
      omega)
  rw [Finset.card_sdiff_of_subset hsub] at hcount
  have hreal : ((Finset.Ioo (A / 4) (B / 4)).card : ℝ) ≤
      ((classMembers M 4 r B).card : ℝ) - (classMembers M 4 r A).card := by
    rw [← Nat.cast_sub (Finset.card_le_card hsub)]
    exact_mod_cast hcount
  have hroom : B / 4 ≤ A / 4 + 1 + (Finset.Ioo (A / 4) (B / 4)).card := by
    rw [Nat.card_Ioo]
    omega
  have hroom' : ((B / 4 : ℕ) : ℝ) ≤ (A / 4 : ℕ) + 1 + (Finset.Ioo (A / 4) (B / 4)).card := by
    exact_mod_cast hroom
  have hA : ((A / 4 : ℕ) : ℝ) ≤ A / 4 := Nat.cast_div_le
  have hB : (B : ℝ) / 4 < (B / 4 : ℕ) + 1 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast (show B < (B / 4 + 1) * 4 by omega)
  linarith

private theorem classProfile_ge_of_donor_fill (hP : StandingProfile U S P a)
    (D : A10.PrefixDonor U S P a t) (hd : D.d = 4) {h : ℕ} (hh : 2 * D.k ≤ h)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hL : D.left h < u) (hR : v < D.right h) :
    (v - u) / 4 ≤ classProfile U S 4 ((h : ZMod D.d) * D.r).val v -
      classProfile U S 4 ((h : ZMod D.d) * D.r).val u := by
  let r := ((h : ZMod D.d) * D.r).val
  let _ : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hr : r < 4 := (ZMod.val_lt ((h : ZMod D.d) * D.r)).trans_le hd.le
  have hlo := tendsto_floor_mul_div hP.le_atTop hu
  have hhi := tendsto_floor_mul_div hP.le_atTop (hu.trans huv)
  have hlim : Tendsto (fun n : ℕ => ((⌊v * n⌋₊ : ℝ) / n - (⌊u * n⌋₊ : ℝ) / n) / 4 - 2 / n)
      U (𝓝 ((v - u) / 4)) := by
    simpa only [sub_zero] using ((hhi.sub hlo).div_const (4 : ℝ)).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mono_left hP.le_atTop)
  refine le_of_tendsto_of_tendsto hlim ((tendsto_classProfile hP 4 r v).sub
    (tendsto_classProfile hP 4 r u)) ?_
  filter_upwards [(D.lower_limit h).eventually_lt hlo hL, hhi.eventually_lt (D.upper_limit h) hR,
    D.contains h hh, hP.le_atTop (eventually_gt_atTop 0)] with n hnL hnR hfill hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_div_iff_of_pos_right hn'] at hnL hnR
  have hAB := Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv hn'.le)
  have hcount := class_count_of_fill hr hAB (M := S n) fun z hzL hzR hzclass => by
    have hlabel : (z : ZMod D.d) = (h : ZMod D.d) * D.r := by
      apply ZMod.val_injective D.d
      exact (ZMod.val_natCast _ _).trans ((congrArg (z % ·) hd).trans hzclass)
    have hA : D.lower h n ≤ ⌊u * n⌋₊ := by exact_mod_cast hnL.le
    exact hfill z hlabel (hA.trans hzL.le) ((Nat.cast_le.mpr hzR).trans hnR.le)
  rw [← sub_div]
  convert div_le_div_of_nonneg_right hcount hn'.le using 1 <;> ring

/-- The occupied residue of a closed Lev block has limiting density one quarter. -/
theorem classProfile_eq_of_donor_fill (hP : StandingProfile U S P a)
    (D : A10.PrefixDonor U S P a t) (hd : D.d = 4) {h : ℕ} (hh : 2 * D.k ≤ h)
    {u v : ℝ} (huv : u ≤ v) (hL : D.left h ≤ u) (hR : v ≤ D.right h) :
    classProfile U S 4 ((h : ZMod D.d) * D.r).val v - classProfile U S 4 ((h : ZMod D.d) * D.r).val u =
      (v - u) / 4 := by
  let r := ((h : ZMod D.d) * D.r).val
  have hstart : 0 ≤ D.left h := ge_of_tendsto' (D.lower_limit h) fun _ => by positivity
  have hu := hstart.trans hL
  refine (classProfile_sub_le hP (by decide : (0 : ℕ) < 4) r hu huv).antisymm ?_
  rcases huv.eq_or_lt with rfl | huv
  · simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η := min ε ((v - u) / 3)
  have hη₀ : 0 < η := lt_min hε (by linarith)
  have hηε : η ≤ ε := min_le_left _ _
  have hηuv : η ≤ (v - u) / 3 := min_le_right _ _
  have hmiddle := classProfile_ge_of_donor_fill hP D hd hh (u := u + η) (v := v - η)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hlo := classProfile_mono hP 4 r (show u ≤ u + η by linarith)
  have hhi := classProfile_mono hP 4 r (show v - η ≤ v by linarith)
  linarith

end Erdos361.Row24
