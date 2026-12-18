module

public import Erdos361.UpperBound.Rows.Row20.LowerExteriorDonor

import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reflected receivers in the unit-donor exterior strip -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open A15 Shared

private noncomputable def physicalStrip (F : AddSubmonoid ℕ) (n : ℕ) (l u : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioc ⌊l * n⌋₊ ⌊u * n⌋₊).filter (· ∈ F)

private theorem mem_physicalStrip {F : AddSubmonoid ℕ} {n z : ℕ} {l u : ℝ}
    (hu : 0 ≤ u) (hz : z ∈ physicalStrip F n l u) :
    z ∈ F ∧ l * n < (z : ℝ) ∧ (z : ℝ) ≤ u * n := by
  classical
  obtain ⟨hzI, hzF⟩ := Finset.mem_filter.mp hz
  obtain ⟨hzl, hzu⟩ := Finset.mem_Ioc.mp hzI
  exact ⟨hzF, (Nat.lt_floor_add_one (l * n)).trans_le (by exact_mod_cast hzl),
    (Nat.cast_le.mpr hzu).trans (Nat.floor_le (mul_nonneg hu (Nat.cast_nonneg n)))⟩

private theorem physicalStrip_limit {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile U F P) {l u : ℝ} (hlu : l ≤ u) :
    Tendsto (fun n => ((physicalStrip (F n) n l u).card : ℝ) / n) U (𝓝 (P u - P l)) := by
  classical
  refine ((hP.tendsto u).sub (hP.tendsto l)).congr fun n => ?_
  have hf := Nat.floor_mono (mul_le_mul_of_nonneg_right hlu (Nat.cast_nonneg n))
  simp only [prefixDensity, semigroupPrefixCard_eq_add (F n) hf, Nat.cast_add, add_div,
    add_sub_cancel_left, physicalStrip]

private theorem profile_eq_of_emptyStrip {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile U F P) {l u : ℝ} (hlu : l ≤ u) (hu : 0 ≤ u)
    (hgap : ∀ᶠ n in U, ∀ z : ℕ, z ∈ F n → l * n ≤ z → (z : ℝ) ≤ u * n → False) :
    P u = P l := by
  have hzero : Tendsto (fun n => ((physicalStrip (F n) n l u).card : ℝ) / n) U (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hgap] with n hn
    have he : physicalStrip (F n) n l u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
      obtain ⟨hzF, hzl, hzu⟩ := mem_physicalStrip hu hz
      exact hn z hzF hzl.le hzu
    simp [he]
  exact sub_eq_zero.mp (tendsto_nhds_unique (physicalStrip_limit hP hlu) hzero)

private theorem reflectedStrip_finite (F : AddSubmonoid ℕ) {n j : ℕ} (hn : n ∉ F)
    (hj : 0 < j) {l u L R : ℝ} (hlu : l ≤ u) (hl : 0 ≤ l) (hLR : L ≤ R) (hL : 0 ≤ L)
    (hleft : L ≤ 1 - j * u) (hright : 1 - j * l ≤ R) :
    (j : ℝ) * (physicalStrip F n l u).card + (physicalStrip F n L R).card ≤ (R - L) * n + (j : ℝ) + 1 := by
  classical
  let E := physicalStrip F n l u
  let W := OpenMathAgents.sumFinset (fun _ : Fin j => E)
  let I := Finset.Icc ⌊L * n⌋₊ ⌊R * n⌋₊
  let B := physicalStrip F n L R
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hI : (I.card : ℝ) ≤ (R - L) * n + 2 := by
    dsimp only [I]
    rw [Nat.card_Icc]
    have htop : (⌊R * n⌋₊ : ℝ) ≤ R * n := Nat.floor_le (mul_nonneg (hL.trans hLR) hn₀)
    have hbot := Nat.lt_floor_add_one (L * n)
    have hle := Nat.floor_mono (mul_le_mul_of_nonneg_right hLR hn₀)
    rw [Nat.cast_sub (show ⌊L * n⌋₊ ≤ ⌊R * n⌋₊ + 1 by omega), Nat.cast_add, Nat.cast_one]
    linarith only [htop, hbot]
  have hBI : B ⊆ I := by
    intro z hz
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1).1.le,
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1).2⟩
  have hW (s : ℕ) (hs : s ∈ W) : s ∈ F ∧ (j : ℝ) * l * n ≤ s ∧ (s : ℝ) ≤ j * u * n := by
    obtain ⟨f, hf, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff (fun _ : Fin j => E) s).mp hs
    have hm (i : Fin j) := mem_physicalStrip (hl.trans hlu) (hf i)
    refine ⟨F.sum_mem fun i _ => (hm i).1, ?_, ?_⟩ <;> rw [Nat.cast_sum]
    · calc
        (j : ℝ) * l * n = ∑ _ : Fin j, l * n := by simp [nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ i, (f i : ℝ) := Finset.sum_le_sum fun i _ => (hm i).2.1.le
    · calc
        ∑ i, (f i : ℝ) ≤ ∑ _ : Fin j, u * n := Finset.sum_le_sum fun i _ => (hm i).2.2
        _ = (j : ℝ) * u * n := by simp [nsmul_eq_mul, mul_assoc]
  have hReflect (s : ℕ) (hs : s ∈ W) : s ≤ n ∧ n - s ∈ I ∧ n - s ∉ F := by
    obtain ⟨hsF, hlo, hhi⟩ := hW s hs
    have hle : s ≤ n := by
      exact_mod_cast (show (s : ℝ) ≤ n by
        linarith only [hhi, mul_le_mul_of_nonneg_right hleft hn₀, mul_nonneg hL hn₀])
    refine ⟨hle, ?_, fun hc => hn ?_⟩
    · apply Finset.mem_Icc.mpr
      constructor
      · apply Nat.floor_le_of_le
        rw [Nat.cast_sub hle]
        linarith only [hhi, mul_le_mul_of_nonneg_right hleft hn₀]
      · apply Nat.le_floor
        rw [Nat.cast_sub hle]
        linarith only [hlo, mul_le_mul_of_nonneg_right hright hn₀]
    · simpa only [Nat.add_sub_of_le hle] using F.add_mem hsF hc
  let C := W.image (fun s => n - s)
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro z hzB hzC
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hzC
    exact (hReflect s hs).2.2 (mem_physicalStrip (hL.trans hLR) hzB).1
  have hC : C.card = W.card :=
    Finset.card_image_of_injOn fun s hs t ht heq => by
      have hs' := (hReflect s hs).1
      have ht' := (hReflect t ht).1
      omega
  have hU : B.card + W.card ≤ I.card := by
    rw [← hC, ← Finset.card_union_of_disjoint hBC]
    exact Finset.card_le_card (Finset.union_subset hBI fun z hz => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact (hReflect s hs).2.1)
  have hG : j * E.card ≤ W.card + (j - 1) := by
    rcases E.eq_empty_or_nonempty with he | he
    · simp [he]
    · simpa [W, Finset.sum_const, mul_comm] using
        sumsetGrowth j (fun _ : Fin j => E) hj (fun _ => he)
  have hFin' : (j : ℝ) * E.card + B.card ≤ I.card + j - 1 := by
    have hBound : j * E.card + B.card + 1 ≤ I.card + j := by omega
    exact (by have h : ((j * E.card + B.card + 1 : ℕ) : ℝ) ≤ (I.card + j : ℕ) := by exact_mod_cast hBound
              push_cast at h
              linarith only [h])
  linarith only [hFin', hI]

/-- Sums from one strip occupy distinct holes in the reflected receiver
interval. A fixed arity therefore charges that multiple of the strip mass. -/
private theorem reflectedStrip {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U F P a) {j : ℕ}
    (hj : 0 < j) {l u L R : ℝ} (hlu : l ≤ u) (hl : 0 ≤ l) (hLR : L ≤ R) (hL : 0 ≤ L)
    (hleft : L ≤ 1 - j * u) (hright : 1 - j * l ≤ R) :
    (j : ℝ) * (P u - P l) + (P R - P L) ≤ R - L := by
  have hlim := ((physicalStrip_limit hP.toIsProfile hlu).const_mul (j : ℝ)).add
    (physicalStrip_limit hP.toIsProfile hLR)
  have hvanish := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hbound : Tendsto (fun n : ℕ => R - L + ((j : ℝ) + 1) * (1 / (n : ℝ))) U (𝓝 (R - L)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hvanish.const_mul ((j : ℝ) + 1))
  apply le_of_tendsto_of_tendsto hlim hbound
  filter_upwards [hP.omits, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  rw [← mul_div_assoc, ← add_div]
  refine (div_le_div_of_nonneg_right
    (reflectedStrip_finite (F n) hn hj hlu hl hLR hL hleft hright) hn'.le).trans (le_of_eq ?_)
  field_simp
  ring

private theorem step_one_zero {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ} {a t p : ℝ}
    (D : DonorGeometry U F a t p) (hd : D.step = 1) (z : ZMod D.step) : z = 0 := by
  have : NeZero D.step := ⟨by rw [hd]; decide⟩
  have hv : z.val < 1 := z.val_lt.trans_le hd.le
  have hz : z.val = 0 := by omega
  simpa only [hz, Nat.cast_zero] using (ZMod.natCast_zmod_val z).symm

/-- Every unit Lev word with at least two slots strictly covers its
uniform inner block. This makes each reflected gap valid at both edges. -/
private theorem unit_donor_reflected_gap {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t p : ℝ} (hP : StandingProfile U F P a) (D : DonorGeometry U F a t p)
    (hd : D.step = 1) (hk : D.parameter = 1) (ha₀ : 33 / 364 ≤ a) (ha₁ : a ≤ 13 / 140)
    (hpf : benchmark - a / 2 < p) (h10 : 10 * a + 8 * D.span + 2 * p ≤ 1)
    {h j : ℕ} (hh : 2 ≤ h) {l u : ℝ} (hlu : l ≤ u) (hu : 0 ≤ u) (hju : (j : ℝ) * u ≤ 1)
    (hlo : (h : ℝ) * (13 / 140) ≤ 1 - j * u)
    (hhi : 1 - j * l ≤ (h : ℝ) * (benchmark + (33 / 364) / 2)) :
    P u = P l := by
  have hw := D.packing.1
  norm_num [hd, hk, benchmark] at hw hpf hhi
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hL : (h : ℝ) * a + 2 * D.span - 2 * p < 1 - j * u := by
    have hmono := mul_le_mul_of_nonneg_left ha₁ (show (0 : ℝ) ≤ h - 5 / 4 by linarith only [hh'])
    linarith only [h10, hpf, hmono, hlo]
  have hR : 1 - j * l < (h : ℝ) * a + ((h : ℝ) - 2) * D.span + 2 * p := by
    have hm := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hh')
    have ha : (3 / 56 + (33 / 364) / 2 : ℝ) < a + p := by linarith only [hpf, ha₀]
    have hm' := mul_lt_mul_of_pos_left ha (show (0 : ℝ) < h by linarith only [hh'])
    linarith only [hm, hm', hhi]
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod D.step) - (j : ZMod D.step) * 0 =
      (h : ZMod D.step) * D.residue := Eventually.of_forall fun n => by
    rw [step_one_zero D hd n, step_one_zero D hd D.residue, mul_zero, mul_zero, sub_zero]
  have havoid := D.avoids_repeated_reflection (h := h) (j := j) (l := l) (u := u)
    hP (by rw [hk]; exact hh) hju hres
    (by norm_num [hk, hd]; exact hL) (by norm_num [hk, hd]; exact hR)
  apply profile_eq_of_emptyStrip hP.toIsProfile hlu hu
  filter_upwards [havoid] with n hn
  exact fun z hz hzl hzu => hn z hz (step_one_zero D hd z) hzl hzu

/-- The two reciprocal gaps and the five reflected donor strips close the
physical unit-donor case. -/
theorem exteriorDonorUnitReceiverCases : ExteriorDonorUnitReceiverCases := by
  intro U F P a hP ha₀ ha₁ hex hpf D hd hk h10
  have hgap (h j : ℕ) (l u : ℝ) (hh : 2 ≤ h) (hlu : l ≤ u) (hu : 0 ≤ u) (hju : (j : ℝ) * u ≤ 1)
      (hl : (h : ℝ) * (13 / 140) ≤ 1 - j * u)
      (hr : 1 - j * l ≤ (h : ℝ) * (benchmark + (33 / 364) / 2)) :=
    unit_donor_reflected_gap hP D hd hk ha₀ ha₁ hpf h10 hh hlu hu hju hl hr
  have h₁ := hgap 2 8 (73 / 728) (57 / 560) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have h₂ := hgap 6 4 (57 / 560) (31 / 280) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have h₃ := hgap 9 1 (31 / 280) (23 / 140) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have h₄ := hgap 7 2 (23 / 140) (7 / 40) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have h₅ := hgap 5 3 (7 / 40) (5 / 28) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have h₆ := hgap 3 4 (5 / 28) (101 / 560) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have hg₁ : P (101 / 560) = P (73 / 728) :=
    h₆.trans (h₅.trans (h₄.trans (h₃.trans (h₂.trans h₁))))
  have h₇ := hgap 2 4 (73 / 364) (57 / 280) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have h₈ := hgap 6 2 (57 / 280) (31 / 140) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have h₉ := hgap 8 1 (31 / 140) (9 / 35) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have h₁₀ := hgap 5 2 (9 / 35) (15 / 56) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have h₁₁ := hgap 2 3 (15 / 56) (19 / 70) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [benchmark])
  have hg₂ : P (19 / 70) = P (73 / 364) :=
    h₁₁.trans (h₁₀.trans (h₉.trans (h₈.trans h₇)))
  have hc₁ := reflectedStrip hP (j := 10) (l := 33 / 364) (u := 1 / 11) (L := 1 / 11) (R := 1 / 10)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc₂ := reflectedStrip hP (j := 9) (l := 1 / 10) (u := 73 / 728) (L := 1 / 11) (R := 1 / 10)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc₃ := reflectedStrip hP (j := 5) (l := 101 / 560) (u := 2 / 11) (L := 1 / 11) (R := 1 / 10)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc₄ := reflectedStrip hP (j := 4) (l := 1 / 5) (u := 73 / 364) (L := 2 / 11) (R := 1 / 5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc₅ := reflectedStrip hP (j := 3) (l := 19 / 70) (u := 3 / 11) (L := 2 / 11) (R := 1 / 5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv₁ := profile_sub_le hP.toIsProfile (show (1 / 11 : ℝ) ≤ 1 / 10 by norm_num)
  have hv₂ := profile_sub_le hP.toIsProfile (show (2 / 11 : ℝ) ≤ 1 / 5 by norm_num)
  have hlast := profile_sub_le hP.toIsProfile (show (3 / 11 : ℝ) ≤ anchor by norm_num [anchor])
  have hzero := profileZeroBelowScale U F P a hP.toIsProfile hP.scale (33 / 364) ha₀
  norm_num [anchor, benchmark] at hex
  norm_num [anchor] at hlast
  norm_num only [Nat.cast_ofNat] at hc₁ hc₂ hc₃ hc₄ hc₅
  linarith only [hc₁, hc₂, hc₃, hc₄, hc₅, hv₁, hv₂, hlast, hzero, hg₁, hg₂, hex]

/-- Translated donor comparisons close the full low exterior interval. -/
theorem exteriorDonorCases : ExteriorDonorCases :=
  exteriorDonorCases_of_unitReceiverCases exteriorDonorUnitReceiverCases

/-- The anchor bound for the lower exterior up to the empty-donor seam. -/
theorem lowerExterior : ScaledPrefixBound 420 anchor benchmark exteriorStart (anchor / 3) :=
  exteriorDonorBound_of_cases doubledGate exteriorDonorCases

end Erdos361.Row20
