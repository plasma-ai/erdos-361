module

public import Erdos361.UpperBound.Rows.Row20.Basic

import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The actual translated Lev parameters of a positive donor prefix -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A15

open Shared

/-- A positive donor has a fixed difference step and Lev parameter. The
limiting interval of each compatible word fails to straddle the target. -/
structure DonorGeometry (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (a t p : ℝ) where
  /-- Difference step of the actual donor. -/
  step : ℕ
  /-- Lev parameter of the normalized donor. -/
  parameter : ℕ
  /-- Width between the first and last donor heights. -/
  span : ℝ
  /-- Residue of the actual least positive element. -/
  residue : ZMod step
  /-- The step and parameter are positive. -/
  positive : 1 ≤ step ∧ 1 ≤ parameter
  /-- Site packing and the donor cutoff bound the span. -/
  packing : (step : ℝ) * parameter * p ≤ span ∧ span ≤ (step : ℝ) * (parameter + 1) * p ∧ span ≤ t - a
  /-- The residue is that of the actual least element along the ultrafilter. -/
  realized : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod step) = residue
  /-- The interior of each limiting donor interval is filled on its translated lattice. -/
  fills : ∀ (h : ℕ), 2 * parameter ≤ h → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod step) = (h : ZMod step) * residue →
      ((h : ℝ) * a + 2 * parameter * span -
        (parameter : ℝ) * (parameter + 1) * step * p + ε) * n ≤ z →
      (z : ℝ) ≤ ((h : ℝ) * a + ((h : ℝ) - 2 * parameter) * span +
        (parameter : ℝ) * (parameter + 1) * step * p - ε) * n → z ∈ S n
  /-- A compatible word with copies of the least and greatest donor sites
  cannot strictly straddle the omitted target. -/
  cannot_straddle : ∀ h i j : ℕ, 2 * parameter ≤ h →
    (∀ᶠ n : ℕ in U, (n : ZMod step) = ((h + i + j : ℕ) : ZMod step) * residue) →
    (1 ≤ (h + i + j : ℝ) * a + (2 * parameter + j) * span -
      (parameter : ℝ) * (parameter + 1) * step * p) ∨
    ((h + i + j : ℝ) * a + ((h : ℝ) - 2 * parameter + j) * span +
      (parameter : ℝ) * (parameter + 1) * step * p ≤ 1)

private theorem donor_word_mem {S : AddSubmonoid ℕ} {X : Finset ℕ} (hX : ∀ z ∈ X, z ∈ S) :
    ∀ (h : ℕ) (z : ℕ), z ∈ h • X → z ∈ S := by
  intro h
  induction h with
  | zero => simp
  | succ h ih =>
    intro z hz
    rw [succ_nsmul] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    exact S.add_mem (ih x hx) (hX y hy)

/-- A positive prefix under any integer cutoffs converging to its physical
cutoff has actual fixed translated Lev data. Widening a cutoff by `o(n)`
therefore preserves the same interface. -/
theorem exists_donorGeometry {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {T : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hp : 0 < P t)
    (hpos : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    ∃ D : DonorGeometry U S a t (P t),
      ((∀ᶠ n : ℕ in U, 2 * leastPositive (S n) ≤ T n) → D.residue = 0) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let X (n : ℕ) := (Finset.Icc 1 (T n)).filter (· ∈ S n)
  let y (n : ℕ) := if h : (X n).Nonempty then (X n).max' h else 0
  have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) :=
    profileAlongCutoffs U S P hP.toIsProfile T t hT
  have hnonempty : ∀ᶠ n : ℕ in U, (X n).Nonempty := by
    filter_upwards [hmass.eventually (lt_mem_nhds hp)] with n hn
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero (fun h => by rw [h, Nat.cast_zero, zero_div] at hn; exact lt_irrefl _ hn))
  have hX : ∀ᶠ n : ℕ in U, x n ∈ X n ∧ y n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n) := by
    filter_upwards [hnonempty, hpos] with n hn hxn
    have hy : y n ∈ X n := by simpa [y, hn] using (X n).max'_mem hn
    have hbound : ∀ z ∈ X n, x n ≤ z := by
      intro z hz
      obtain ⟨hz₁, hzS⟩ := Finset.mem_filter.mp hz
      exact Nat.sInf_le ⟨(Finset.mem_Icc.mp hz₁).1, hzS⟩
    have hx : x n ∈ S n := (Nat.sInf_mem (by
      obtain ⟨z, hz⟩ := hn
      exact ⟨z, (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩ :
      {z | 0 < z ∧ z ∈ S n}.Nonempty)).2
    have htop := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxn, (hbound _ hy).trans htop⟩, hx⟩,
      hy, fun z hz => Finset.mem_Icc.mpr ⟨hbound z hz, by simpa [y, hn] using (X n).le_max' z hz⟩⟩
  have hyT : ∀ᶠ n : ℕ in U, y n ≤ T n :=
    hX.mono fun _ hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn.2.1).1).2
  obtain ⟨b, -, -, hb⟩ := boundedTendsto U (fun n => (y n : ℝ) / n) 0 (t + 1) (by
    filter_upwards [hyT, hT.eventually (gt_mem_nhds (lt_add_one t))] with n hn ht
    exact ⟨by positivity, (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)).trans ht.le⟩)
  have hbt' : b ≤ t :=
    le_of_tendsto_of_tendsto hb hT (hyT.mono fun _ hn => div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _))
  have hspan : Tendsto (fun n => ((y n - x n : ℕ) : ℝ) / n) U (𝓝 (b - a)) := by
    refine (hb.sub hP.scale).congr' ?_
    filter_upwards [hX] with n hn
    have hn' := (Finset.mem_Icc.mp (hn.2.2 hn.1)).2
    rw [Nat.cast_sub hn', sub_div]
  obtain ⟨d, k, r, hd, hk, -, -, hconst, hlo, hhi, hblock, hlim⟩ :=
    levLimitingBlock U X x y (P t) a (b - a) hP.le_atTop hX hmass hp hP.scale hspan
  have hdiv {n z : ℕ} (h₁ : x n ≤ z) (hz : z ∈ X n) (hd : differenceStep (X n) (x n) = d) :
      (z : ZMod d) = x n := by
    have hdv : d ∣ z - x n := by
      rw [← hd, differenceStep]
      exact Finset.gcd_dvd hz
    have hzero := (ZMod.natCast_eq_zero_iff (z - x n) d).mpr hdv
    rwa [Nat.cast_sub h₁, sub_eq_zero] at hzero
  have hfill (h : ℕ) (hh : 2 * k ≤ h) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = (h : ZMod d) * r →
        ((h : ℝ) * a + 2 * k * (b - a) - (k : ℝ) * (k + 1) * d * P t + ε) * n ≤ z →
        (z : ℝ) ≤ ((h : ℝ) * a + ((h : ℝ) - 2 * k) * (b - a) +
          (k : ℝ) * (k + 1) * d * P t - ε) * n → z ∈ S n := by
    let L := (h : ℝ) * a + 2 * k * (b - a) - (k : ℝ) * (k + 1) * d * P t
    let R := (h : ℝ) * a + ((h : ℝ) - 2 * k) * (b - a) + (k : ℝ) * (k + 1) * d * P t
    have hLt : L < L + ε := lt_add_of_pos_right _ hε
    have hRt : R - ε < R := sub_lt_self _ hε
    filter_upwards [(hlim h).1.eventually (gt_mem_nhds hLt), (hlim h).2.eventually (lt_mem_nhds hRt),
      hblock h hh, hP.le_atTop (eventually_gt_atTop 0)] with n hnL hnR hbn hn₀
    intro z hz hz₁ hz₂
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hL := (div_lt_iff₀ hn').mp hnL
    rw [← sub_div] at hnR
    have hR := (lt_div_iff₀ hn').mp hnR
    have hlo : h * x n + d * levEndpoint ((y n - x n) / d) (X n).card ≤ z := by
      have hyp : (↑(h * x n + d * levEndpoint ((y n - x n) / d) (X n).card) : ℝ) < z :=
        hL.trans_le hz₁
      exact_mod_cast hyp.le
    have hhi : z + d * levEndpoint ((y n - x n) / d) (X n).card ≤ h * y n := by
      have hyp := hz₂.trans_lt hR
      have h' : (↑(z + d * levEndpoint ((y n - x n) / d) (X n).card) : ℝ) < h * y n := by
        push_cast at hyp ⊢
        linarith only [hyp]
      exact_mod_cast h'.le
    exact donor_word_mem (fun z hz => (Finset.mem_filter.mp hz).2) h z (hbn z hz hlo hhi)
  let hns : ∀ h i j : ℕ, 2 * k ≤ h →
      (∀ᶠ n : ℕ in U, (n : ZMod d) = ((h + i + j : ℕ) : ZMod d) * r) →
      (1 ≤ (h + i + j : ℝ) * a + (2 * k + j) * (b - a) - (k : ℝ) * (k + 1) * d * P t) ∨
      ((h + i + j : ℝ) * a + ((h : ℝ) - 2 * k + j) * (b - a) + (k : ℝ) * (k + 1) * d * P t ≤ 1) := by
    intro h i j hh hcongr
    by_contra! hbad
    let W (n : ℕ) := i * x n + j * y n
    let dens (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hW : Tendsto (fun n => (W n : ℝ) / n) U (𝓝 ((i : ℝ) * a + j * b)) := by
      simpa only [W, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc] using
        (hP.scale.const_mul (i : ℝ)).add (hb.const_mul (j : ℝ))
    have hL := (hlim h).1.add hW
    have hR := (hlim h).2.add hW
    have hbelow : (h : ℝ) * a + 2 * k * (b - a) - (k : ℝ) * (k + 1) * d * P t + (i * a + j * b) < 1 := by
      nlinarith only [hbad.1]
    have habove : 1 < (h : ℝ) * a + ((h : ℝ) - 2 * k) * (b - a) + (k : ℝ) * (k + 1) * d * P t +
        (i * a + j * b) := by nlinarith only [hbad.2]
    have hfalse : ∀ᶠ n : ℕ in U, False := by
      filter_upwards [hL.eventually (gt_mem_nhds hbelow), hR.eventually (lt_mem_nhds habove), hX,
        hconst, hblock h hh, hcongr, hP.omits, hP.le_atTop (eventually_gt_atTop 0)]
        with n hLn hRn hXn hcn hBn hres hnot hn₀
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
      have hleft : h * x n + dens n + W n ≤ n := by
        rw [← add_div, div_lt_iff₀ hn', one_mul] at hLn
        exact_mod_cast (le_of_lt hLn)
      have hright : (n - W n) + dens n ≤ h * y n := by
        have hR' : 1 < ((h * y n : ℕ) + W n - (dens n : ℝ)) / n := by
          rw [sub_div, add_div]
          linarith only [hRn]
        have hi := (lt_div_iff₀ hn').mp hR'
        rw [one_mul] at hi
        have hw : W n ≤ n := by omega
        have hu : (n : ℝ) - W n + dens n ≤ (h * y n : ℕ) := by linarith
        rw [← Nat.cast_sub hw] at hu
        exact_mod_cast hu
      have hWmod : (W n : ZMod d) = ((i + j : ℕ) : ZMod d) * r := by
        have hymod := hdiv (Finset.mem_Icc.mp (hXn.2.2 hXn.1)).2 hXn.2.1 hcn.1
        dsimp [W]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hymod, hcn.2.2, Nat.cast_add, add_mul]
      have hremres : ((n - W n : ℕ) : ZMod d) = (h : ZMod d) * r := by
        rw [Nat.cast_sub (by omega), hres, hWmod]
        push_cast
        ring
      have hremLo : h * x n + dens n ≤ n - W n := by omega
      have hrem := hBn (n - W n) hremres hremLo hright
      have hnS := donor_word_mem (fun z hz => (Finset.mem_filter.mp hz).2) h _ hrem
      have hxS := (Finset.mem_filter.mp hXn.1).2
      have hyS := (Finset.mem_filter.mp hXn.2.1).2
      have hWS : W n ∈ S n := by
        dsimp [W]
        exact (S n).add_mem (by simpa [nsmul_eq_mul] using (S n).nsmul_mem hxS i)
          (by simpa [nsmul_eq_mul] using (S n).nsmul_mem hyS j)
      exact hnot (by simpa [Nat.sub_add_cancel (show W n ≤ n by omega)] using (S n).add_mem hnS hWS)
    exact hfalse.exists.choose_spec
  refine ⟨⟨d, k, b - a, r, ⟨hd, hk⟩, ⟨hlo, hhi, by linarith⟩,
    hconst.mono (fun _ hn => hn.2.2), hfill, hns⟩, ?_⟩
  intro htwice
  obtain ⟨n, hn, hdₙ, htₙ, hpₙ⟩ := (hX.and (hconst.and (htwice.and hpos))).exists
  change 2 * x n ≤ T n at htₙ
  change 0 < x n at hpₙ
  have hxS := (Finset.mem_filter.mp hn.1).2
  have htwo : 2 * x n ∈ X n := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, htₙ⟩, by simpa [nsmul_eq_mul] using (S n).nsmul_mem hxS 2⟩
  have h := hdiv (by omega) htwo hdₙ.1
  rw [Nat.cast_mul, hdₙ.2.2, Nat.cast_ofNat, two_mul] at h
  exact (add_eq_right.mp h)


/-- The cutoff can be widened to include the second multiple of the minimum
through the seam where its limiting height meets the cutoff. -/
theorem exists_donorGeometry_at_cutoff {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a) (ht : 0 ≤ t) (hp : 0 < P t)
    (hpos : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    ∃ D : DonorGeometry U S a t (P t), (2 * a ≤ t → D.residue = 0) := by
  let x := fun n => leastPositive (S n)
  let T (n : ℕ) := if 2 * a ≤ t then max ⌊t * n⌋₊ (2 * x n) else ⌊t * n⌋₊
  have hfloor : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le ht))
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) := by
    by_cases hl : 2 * a ≤ t
    · have hlim := hfloor.max (hP.scale.const_mul 2)
      rw [max_eq_left hl] at hlim
      refine hlim.congr fun n => ?_
      dsimp only [T]
      rw [← mul_div_assoc, ite_eq_left hl, Nat.cast_max, max_div_div_right (Nat.cast_nonneg n)]
      push_cast
      rfl
    · simpa only [T, ite_eq_right hl] using hfloor
  obtain ⟨D, hD⟩ := exists_donorGeometry hP hT hp hpos
  refine ⟨D, fun h => hD (Eventually.of_forall fun n => ?_)⟩
  dsimp only [T]
  rw [ite_eq_left h]
  exact le_max_right _ _

/-- A repeated point cannot complement the interior of a filled donor interval
when its residue makes the combined word compatible with the target. -/
theorem DonorGeometry.avoids_repeated_reflection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t p l u : ℝ} (D : DonorGeometry U S a t p) (hP : StandingProfile U S P a)
    {h j : ℕ} (hh : 2 * D.parameter ≤ h) {r : ZMod D.step} (hu : (j : ℝ) * u ≤ 1)
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod D.step) - (j : ZMod D.step) * r = (h : ZMod D.step) * D.residue)
    (hlo : (h : ℝ) * a + 2 * D.parameter * D.span -
      (D.parameter : ℝ) * (D.parameter + 1) * D.step * p < 1 - j * u)
    (hhi : 1 - j * l < (h : ℝ) * a + ((h : ℝ) - 2 * D.parameter) * D.span +
      (D.parameter : ℝ) * (D.parameter + 1) * D.step * p) :
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, z ∈ S n → (z : ZMod D.step) = r →
      l * n ≤ z → (z : ℝ) ≤ u * n → False := by
  let L := (h : ℝ) * a + 2 * D.parameter * D.span -
    (D.parameter : ℝ) * (D.parameter + 1) * D.step * p
  let R := (h : ℝ) * a + ((h : ℝ) - 2 * D.parameter) * D.span +
    (D.parameter : ℝ) * (D.parameter + 1) * D.step * p
  let ε := min (1 - j * u - L) (R - (1 - j * l))
  have hε : 0 < ε := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  have hL : L + ε ≤ 1 - j * u := by
    dsimp [ε]
    linarith only [min_le_left (1 - j * u - L) (R - (1 - j * l))]
  have hR : 1 - j * l ≤ R - ε := by
    dsimp [ε]
    linarith only [min_le_right (1 - j * u - L) (R - (1 - j * l))]
  filter_upwards [D.fills h hh ε hε, hres, hP.omits] with n hn hmod hnot
  intro z hz hzmod hz₀ hz₁
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hhi' := mul_le_mul_of_nonneg_left hz₁ (Nat.cast_nonneg (α := ℝ) j)
  have hlo' := mul_le_mul_of_nonneg_left hz₀ (Nat.cast_nonneg (α := ℝ) j)
  have hzle : j * z ≤ n := by
    have hg : (j : ℝ) * z ≤ n := by linarith only [hhi', mul_le_mul_of_nonneg_right hu hn₀]
    exact_mod_cast hg
  have hmem : n - j * z ∈ S n := by
    apply hn
    · rw [Nat.cast_sub hzle, Nat.cast_mul, hzmod, hmod]
    · rw [Nat.cast_sub hzle, Nat.cast_mul]
      linarith only [hhi', mul_le_mul_of_nonneg_right hL hn₀]
    · rw [Nat.cast_sub hzle, Nat.cast_mul]
      linarith only [hlo', mul_le_mul_of_nonneg_right hR hn₀]
  have hj : j * z ∈ S n := by simpa [nsmul_eq_mul] using (S n).nsmul_mem hz j
  exact hnot (by simpa only [Nat.sub_add_cancel hzle] using (S n).add_mem hmem hj)

/-- Reflection of a filled donor interval forbids the compatible labels in any
closed interval whose reflection lies in the interior of the donor block. -/
theorem DonorGeometry.avoids_reflection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t p l u : ℝ} (D : DonorGeometry U S a t p) (hP : StandingProfile U S P a)
    {h : ℕ} (hh : 2 * D.parameter ≤ h) {r : ZMod D.step} (hu : u ≤ 1)
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod D.step) - r = (h : ZMod D.step) * D.residue)
    (hlo : (h : ℝ) * a + 2 * D.parameter * D.span -
      (D.parameter : ℝ) * (D.parameter + 1) * D.step * p < 1 - u)
    (hhi : 1 - l < (h : ℝ) * a + ((h : ℝ) - 2 * D.parameter) * D.span +
      (D.parameter : ℝ) * (D.parameter + 1) * D.step * p) :
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, z ∈ S n → (z : ZMod D.step) = r →
      l * n ≤ z → (z : ℝ) ≤ u * n → False := by
  apply D.avoids_repeated_reflection hP hh (j := 1) (r := r)
  · simpa only [Nat.cast_one, one_mul] using hu
  · simpa only [Nat.cast_one, one_mul] using hres
  · simpa only [Nat.cast_one, one_mul] using hlo
  · simpa only [Nat.cast_one, one_mul] using hhi

/-- For a positive scale, compatible donor arities give either an initial
left endpoint at or above the target or two consecutive compatible arities
around the target. -/
theorem DonorGeometry.bracket {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {a t p : ℝ} (D : DonorGeometry U S a t p) (ha : 0 < a) (hp : 0 ≤ p)
    {first period : ℕ} (hfirst : 2 * D.parameter ≤ first) (hperiod : 0 < period)
    (hcompat : ∀ m : ℕ, ∀ᶠ n : ℕ in U,
      (n : ZMod D.step) = ((first + m * period : ℕ) : ZMod D.step) * D.residue) :
    (1 ≤ (first : ℝ) * a + 2 * D.parameter * D.span -
      (D.parameter : ℝ) * (D.parameter + 1) * D.step * p) ∨
    ∃ m : ℕ, (first + m * period : ℝ) * a ≤ 1 ∧
      (first + m * period : ℝ) * a + ((first + m * period : ℝ) - 2 * D.parameter) * D.span +
        (D.parameter : ℝ) * (D.parameter + 1) * D.step * p ≤ 1 ∧
      1 ≤ (first + (m + 1) * period : ℝ) * a + 2 * D.parameter * D.span -
        (D.parameter : ℝ) * (D.parameter + 1) * D.step * p := by
  let arity (m : ℕ) : ℕ := first + m * period
  let L (m : ℕ) : ℝ := (arity m : ℝ) * a + 2 * D.parameter * D.span -
    (D.parameter : ℝ) * (D.parameter + 1) * D.step * p
  let R (m : ℕ) : ℝ := (arity m : ℝ) * a + ((arity m : ℝ) - 2 * D.parameter) * D.span +
    (D.parameter : ℝ) * (D.parameter + 1) * D.step * p
  have htypes (m : ℕ) : 2 * D.parameter ≤ arity m := by dsimp [arity]; omega
  have hnonneg : 0 ≤ D.span := (by positivity : 0 ≤ (D.step : ℝ) * D.parameter * p).trans D.packing.1
  have hright (m : ℕ) : (arity m : ℝ) * a ≤ R m := by
    have hk : 2 * (D.parameter : ℝ) ≤ arity m := by exact_mod_cast htypes m
    dsimp [R]
    linarith only [mul_nonneg (sub_nonneg.mpr hk) hnonneg,
      (by positivity : (0 : ℝ) ≤ (D.parameter : ℝ) * (D.parameter + 1) * D.step * p)]
  have hgap (m : ℕ) : 1 ≤ L m ∨ R m ≤ 1 := by
    simpa [L, R] using D.cannot_straddle (arity m) 0 0 (htypes m) (by simpa [arity] using hcompat m)
  have hsome : ∃ m : ℕ, 1 < R m := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / a)
    have hmp : m ≤ arity m := by
      dsimp [arity]
      exact (Nat.le_mul_of_pos_right m hperiod).trans (Nat.le_add_left _ _)
    have hg := ((div_lt_iff₀ ha).mp hm).trans_le
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmp) ha.le)
    exact ⟨m, hg.trans_le (hright m)⟩
  classical
  let m := Nat.find hsome
  have hm : 1 < R m := Nat.find_spec hsome
  have hmL : 1 ≤ L m := (hgap m).resolve_right hm.not_ge
  rcases Nat.eq_zero_or_pos m with hzero | hpos
  · left
    simpa [hzero, L, arity] using hmL
  · right
    let k := m - 1
    have hk : k < m := by dsimp [k]; omega
    have hkm : k + 1 = m := by dsimp [k]; omega
    have hkR : R k ≤ 1 := le_of_not_gt (Nat.find_min hsome hk)
    refine ⟨k, ?_, ?_, ?_⟩
    · have h := (hright k).trans hkR
      simpa only [arity, Nat.cast_add, Nat.cast_mul] using h
    · simpa only [R, arity, Nat.cast_add, Nat.cast_mul] using hkR
    · simpa only [L, arity, ← hkm, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hmL

end Erdos361.A15
