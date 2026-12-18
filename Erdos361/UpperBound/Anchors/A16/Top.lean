module

public import Erdos361.UpperBound.Rows.Row20.Exterior
import Erdos361.UpperBound.Anchors.A16.Labels
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The upper exterior strip at three tenths -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A16

open Shared

private theorem fourthRankCases {e r : ℕ} (hnot : ¬ e ∣ 420) (hr : 4 * r ≤ e + 1) :
    19 * r ≤ 5 * e ∨ (e = 11 ∧ r = 3) := by
  by_cases he : 19 ≤ e
  · exact Or.inl (by omega)
  · interval_cases e <;> omega

/-- Every physical prefix member has a label in the image of the projected support. -/
theorem mem_cast_prefix {S : AddSubmonoid ℕ} {T e y z : ℕ} (hey : e ∣ y)
    (hzT : z ≤ T) (hzS : z ∈ S) :
    (z : ZMod e) ∈ (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e) := by
  refine Finset.mem_image.mpr ⟨(z : ZMod y), ?_, ZMod.cast_natCast hey z⟩
  exact Finset.mem_image.mpr ⟨z, by simpa [Finset.mem_filter] using And.intro hzT hzS, rfl⟩

/-- Every label of the projected support has a positive representative through the cutoff
when that cutoff contains the period. -/
theorem nonempty_label_of_mem_cast_prefix {S : AddSubmonoid ℕ} {T e y : ℕ}
    {r : ZMod e} (hey : e ∣ y) (hyT : y ≤ T) (hy0 : 0 < y) (hy : y ∈ S)
    (hr : r ∈ (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)) :
    (labelMembers S T e r).Nonempty := by
  obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr'
  obtain ⟨hzT, hzS⟩ : z ≤ T ∧ z ∈ S := by simpa [Finset.mem_filter] using hz
  rw [ZMod.cast_natCast hey]
  rcases Nat.eq_zero_or_pos z with rfl | hz0
  · refine ⟨y, mem_labelMembers.mpr ⟨⟨hy0, hyT⟩, hy, ?_⟩⟩
    simpa using (ZMod.natCast_eq_zero_iff y e).mpr hey
  · exact ⟨z, mem_labelMembers.mpr ⟨⟨hz0, hzT⟩, hzS, rfl⟩⟩

private theorem fourth_count_or_cap {S : AddSubmonoid ℕ} {n T p : ℕ} (hn : n ∉ S)
    (hd : 420 ∣ n) (hy : leastPositive S ∈ S) (hy0 : 0 < leastPositive S)
    (hyT : leastPositive S ≤ T) (hbudget : 4 * T + 1 ≤ n + leastPositive S)
    (hnlarge : 50 ≤ n) (hp : p.Prime) (hpLo : (n : ℝ) / 20 < p)
    (hpHi : (p : ℝ) ≤ 11 * (n : ℝ) / 200)
    (hT : (T : ℝ) ≤ 143 * (n : ℝ) / 500)
    (hyLo : 69 * (n : ℝ) / 500 ≤ leastPositive S) :
    (semigroupPrefixCard S T : ℝ) ≤ 37 * (n : ℝ) / 950 + 300 ∨
      ((rowResidues S (leastPositive S) T).card : ℝ) ≤ 301 * (leastPositive S : ℝ) / 1200 := by
  classical
  let y := leastPositive S
  have : NeZero y := ⟨hy0.ne'⟩
  let R := rowResidues S y T
  have hzR : (0 : ZMod y) ∈ R := zero_mem_rowResidues S y T
  have hmiss : (n : ZMod y) ∉ sumFinset (fun _ : Fin 4 => R) := by
    apply wordOmission S n y 4 (fun _ => T) hn hy hy0
    simpa [Finset.sum_const, nsmul_eq_mul] using hbudget
  obtain ⟨e, hey, he0, hpre, -, hpartial, -, hcard⟩ :=
    kneserZModQuotient y 4 (fun _ => R) (by decide) (fun _ => ⟨0, hzR⟩)
  have : NeZero e := ⟨he0.ne'⟩
  let A := R.image (ZMod.cast : ZMod y → ZMod e)
  have hecast : ((n : ZMod y).cast : ZMod e) = n := ZMod.cast_natCast hey n
  have hzero : (0 : ZMod e) ∈ A := Finset.mem_image.mpr ⟨0, hzR, by simp⟩
  have hcnot := mt (hpre (n : ZMod y)).mpr hmiss
  rw [hecast] at hcnot
  change (n : ZMod e) ∉ sumFinset (fun _ : Fin 4 => A) at hcnot
  have hsum4 : sumFinset (fun _ : Fin 4 => A) = (A + A) + (A + A) := by
    change 0 + A + A + A + A = (A + A) + (A + A)
    simp [add_assoc]
  rw [hsum4] at hcnot
  have hnot : ¬ e ∣ 420 := by
    intro he
    have he' : (n : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff n e).mpr (he.trans hd)
    exact hcnot (he' ▸ Finset.mem_add.mpr
      ⟨0, Finset.mem_add.mpr ⟨0, hzero, 0, hzero, by simp⟩,
        0, Finset.mem_add.mpr ⟨0, hzero, 0, hzero, by simp⟩, by simp⟩)
  have hsum2 : sumFinset (fun _ : Fin 2 => A) = A + A := by
    change 0 + A + A = A + A
    rw [zero_add]
  have hdouble : 2 * A.card ≤ (A + A).card + 1 := by
    have h := (hpartial 2 (by decide) (by decide)).2
    change (∑ _ : Fin 2, A.card) ≤ (sumFinset (fun _ : Fin 2 => A)).card + (2 - 1) at h
    simpa [hsum2, Fin.sum_univ_two, two_mul] using h
  have hw := halfWordZMod e n (A + A) hcnot
  have hnEven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hd)
  have hr : 4 * A.card ≤ e + 1 := by
    rcases Nat.even_or_odd e with he | ho
    · have := hw.2 he hnEven
      omega
    · have := hw.1 ho
      omega
  by_cases he300 : 300 ≤ e
  · right
    have hq : (1200 * R.card) * e ≤ (301 * y) * e := calc
      (1200 * R.card) * e = 1200 * (R.card * e) := by ring
      _ ≤ 1200 * (A.card * y) := Nat.mul_le_mul_left _ (hcard 0)
      _ = (1200 * A.card) * y := by ring
      _ ≤ (301 * e) * y := Nat.mul_le_mul_right y (by omega)
      _ = (301 * y) * e := by ring
    have hreal : (1200 : ℝ) * R.card ≤ 301 * y := by
      exact_mod_cast Nat.le_of_mul_le_mul_right hq he0
    change (R.card : ℝ) ≤ 301 * (y : ℝ) / 1200
    linarith
  · left
    have hA : ∀ z : ℕ, 1 ≤ z → z ≤ T → z ∈ S → (z : ZMod e) ∈ A :=
      fun z _ hzT hzS => mem_cast_prefix hey hzT hzS
    have hspan : (T : ℝ) - y ≤ 37 * (n : ℝ) / 250 := by dsimp [y]; linarith
    rcases fourthRankCases hnot hr with hnormal | ⟨rfl, hrank⟩
    · have hsum := Finset.sum_le_sum (s := A)
        (fun r _ => labelCard_le_width (r := r) he0 hyT)
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← prefixCard_eq_sum_labels A hA] at hsum
      have he' : (0 : ℝ) < e := by exact_mod_cast he0
      have hrank : (A.card : ℝ) / e ≤ 5 / 19 := (div_le_iff₀ he').mpr (by
        have hn' : (19 : ℝ) * A.card ≤ 5 * e := by exact_mod_cast hnormal
        linarith)
      have hwidth : 0 ≤ (T : ℝ) - y := sub_nonneg.mpr (by exact_mod_cast hyT)
      have hmul := mul_le_mul_of_nonneg_right hrank hwidth
      have hA300 : (A.card : ℝ) ≤ 300 := by
        have hcard' : A.card ≤ e := (Finset.card_le_univ A).trans_eq (ZMod.card e)
        exact_mod_cast hcard'.trans (by omega : e ≤ 300)
      rw [show (A.card : ℝ) * (((T : ℝ) - y) / e + 1) =
        (A.card : ℝ) / e * ((T : ℝ) - y) + A.card by ring] at hsum
      linarith
    · have hb := threeLabels_card_le hp hn hnlarge hyT (by
          have hlt : (T : ℝ) - y < 11 * p := by dsimp [y]; linarith
          have hyT' : (y : ℝ) ≤ T := by exact_mod_cast hyT
          exact_mod_cast (show ((T - y : ℕ) : ℝ) < 11 * p by rwa [Nat.cast_sub hyT]))
        (by exact_mod_cast (show (5 : ℝ) * T < n + 11 * p by linarith))
        (by exact_mod_cast (show (n : ℝ) < 5 * (leastPositive S : ℝ) + 11 * p by linarith))
        hrank hA (fun r hr => nonempty_label_of_mem_cast_prefix hey hyT hy0 hy hr)
      dsimp [y] at hspan
      linarith

/-- The fourfold stabilizer and short sevenfold donor prove the upper exterior
strip at the anchor and at later cutoffs by charging the added sites. -/
theorem upperExterior_of_cutoff {s : ℝ} (hs : Row20.anchor ≤ s) :
    ScaledPrefixBound 420 s (s - 27 / 110) (9 / 65) (213 / 1505) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha ha' hex
  have ha0 : 0 < a := by linarith
  let t : ℝ := (1 + a) / 4
  let y := fun n => leastPositive (S n)
  have hy := leastPositive_actualPeriod hP ha0
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hts : t ≤ s := by
    have htS : t ≤ Row20.anchor := by norm_num [t, Row20.anchor]; linarith
    exact htS.trans hs
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, hTle, hTlim, hbud, horder, hRlim⟩ := inwardTrim U S P y a (fun n => n) 1 4
    (fun _ => t) hP.toIsProfile hy hone (by linarith) (fun _ => ht0)
    (by simpa [Finset.sum_const, nsmul_eq_mul, t] using (show 4 * ((1 + a) / 4) ≤ 1 + a by linarith))
  obtain ⟨X₀, hX₀⟩ := shortIntervalPrimes (1 / 10) (by norm_num)
  have hlarge : ∀ᶠ n : ℕ in (U : Filter ℕ), X₀ ≤ (n : ℝ) / 20 := by
    have h : ∀ᶠ n : ℕ in (U : Filter ℕ), 20 * X₀ ≤ (n : ℝ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left hP.le_atTop)
      (eventually_ge_atTop (20 * X₀))
    exact h.mono fun n hn => by linarith
  have hyLo := hy.tendsto.eventually (le_mem_nhds (show (69 / 500 : ℝ) < a by linarith))
  have hyT := ((hy.tendsto).sub (hTlim 0)).eventually
    (Iic_mem_nhds (show a - t < (0 : ℝ) by dsimp [t]; linarith))
  have hcases : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (semigroupPrefixCard (S n) (T 0 n) : ℝ) ≤ 37 * (n : ℝ) / 950 + 300 ∨
        ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) ≤ 301 * (y n : ℝ) / 1200 := by
    filter_upwards [hP.omits, hS, hy.mem, hbud, hlarge, hyLo, hyT,
      hP.le_atTop (eventually_ge_atTop 50)] with n hn hd hym hb hX hymass hyt h50
    obtain ⟨p, hp, hpLo, hpHi⟩ := hX₀ _ hX
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hyn : y n ≤ T 0 n := by
      have hyt' := sub_nonpos.mp (Set.mem_Iic.mp hyt)
      exact_mod_cast ((div_le_div_iff_of_pos_right hn').mp hyt')
    have hs (i : Fin 4) : T i n = T 0 n :=
      le_antisymm (horder i 0 le_rfl n) (horder 0 i le_rfl n)
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    exact fourth_count_or_cap hn hd.1 hym hd.2 hyn hb h50 hp hpLo (by linarith)
      (by have h := hTle 0 n
          have h' : t ≤ 143 / 500 := by dsimp [t]; linarith
          linarith [mul_le_mul_of_nonneg_right h' hn'.le])
      (by have h := (le_div_iff₀ hn').mp hymass; linarith)
  have hshell := profile_sub_le hP.toIsProfile hts
  rcases Ultrafilter.eventually_or.mp hcases with hcount | hcap
  · have hlim := le_of_tendsto_of_tendsto
      (profileAlongCutoffs U S P hP.toIsProfile (T 0) t (hTlim 0))
      ((tendsto_const_nhds (x := (37 / 950 : ℝ))).add
        ((tendsto_const_div_atTop_nhds_zero_nat (300 : ℝ)).mono_left hP.le_atTop))
      (by
        filter_upwards [hcount, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        apply (div_le_iff₀ hn').mpr
        calc
          (semigroupPrefixCard (S n) (T 0 n) : ℝ) ≤ 37 * (n : ℝ) / 950 + 300 := hn
          _ = (37 / 950 + 300 / (n : ℝ)) * n := by field_simp)
    norm_num at hlim
    dsimp [t] at hshell
    linarith
  · have hlim := le_of_tendsto_of_tendsto (hRlim 0) (hy.tendsto.const_mul (301 / 1200 : ℝ))
      (by
        filter_upwards [hcap, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        apply (div_le_iff₀ hn').mpr
        calc
          ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) ≤ 301 * (y n : ℝ) / 1200 := hn
          _ = (301 / 1200) * ((y n : ℝ) / n) * n := by field_simp)
    have hseven : a ≤ 1 / 7 := by linarith
    have hdonor := Row20.centered_le_radius hP ha0 (h := 7) (by decide)
      (sub_nonneg.mpr hseven) (by norm_num) (by norm_num; linarith)
    norm_num at hdonor
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    rw [hzero a le_rfl] at hdonor
    have hlow := profile_monotone hP.toIsProfile
      (show t - a ≤ 1 / 7 + (1 / 7 - a) by dsimp [t]; linarith)
    unfold windowMass at hlim
    dsimp [t] at hlim hshell
    linarith

/-- The upper exterior strip at three tenths. -/
theorem upperExterior : ScaledPrefixBound 420 (3 / 10) (3 / 55) (9 / 65) (213 / 1505) := by
  have h := upperExterior_of_cutoff (s := 3 / 10) (by norm_num [Row20.anchor])
  convert h using 1
  norm_num

/-- The same upper exterior strip at the geometric anchor. -/
theorem upperExterior_at_anchor :
    ScaledPrefixBound 420 Row20.anchor Row20.benchmark (9 / 65) (213 / 1505) := by
  have h := upperExterior_of_cutoff (s := Row20.anchor) le_rfl
  convert h using 1
  norm_num [Row20.anchor, Row20.benchmark]

end Erdos361.A16
