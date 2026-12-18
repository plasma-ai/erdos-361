module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Anchor A1 at large minima

Anchor A1 bounds the prefix at `c = 67/220` by `3/55 = c - 1/4` on multiples of `420` when the
least positive member has scale `a ≥ 327/5000`. This file proves the range `a ≥ 153/1100`.

For `a ≥ 1/2 - c` the prefix lies in `[(1/2 - c) n, c n]`, and the reflection about `n/2` pairs
its members. Otherwise put `t = (1 + a)/4`, so that four cutoffs `t` fit the budget `1 + a`. If
the projected mass `z = Z_a(t)` is at most `a/4`, the reflection about `n - 4x` bounds the prefix
above `t`. If `z > a/4`, Kneser's theorem in the stabilizer quotient of the fourfold word gives
an index `e ≡ 3 mod 4` with `e ≥ 11`, a label set `B` of `(e + 1)/4` labels and `|4B| ≥ e - 2`.
The window fibers of `B` are nearly full, so every label of `2B` is filled from `(1/2 - a) n` and
every label of `4B` from `(1 - 2a) n`. The prefix below `2a n` then uses at most two labels. -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)
open scoped Pointwise

namespace Erdos361.A1

open Shared

/-- The fourfold word of one residue set modulo `m` missing an even target `n`. With `e` the
index of the stabilizer of its sum and `B` the labels of the set, the label of `n` misses `4B`,
`4|B| ≤ |4B| + 3`, `4|B| ≤ e + 1`, `4|B| ≤ e` for even `e`, and the set has at most
`|B| m / e` residues. -/
theorem exists_fourfoldIndex (m n : ℕ) (R : Finset (ZMod m)) :
    ∃ e : ℕ, 0 < m → R.Nonempty → 2 ∣ n → (n : ZMod m) ∉ sumFinset (fun _ : Fin 4 => R) →
      e ∣ m ∧ 0 < e ∧
      (n : ZMod e) ∉ (R.image (ZMod.cast : ZMod m → ZMod e) + R.image ZMod.cast) +
        (R.image (ZMod.cast : ZMod m → ZMod e) + R.image ZMod.cast) ∧
      4 * (R.image (ZMod.cast : ZMod m → ZMod e)).card ≤
        ((R.image (ZMod.cast : ZMod m → ZMod e) + R.image ZMod.cast) +
          (R.image (ZMod.cast : ZMod m → ZMod e) + R.image ZMod.cast)).card + 3 ∧
      4 * (R.image (ZMod.cast : ZMod m → ZMod e)).card ≤ e + 1 ∧
      (Even e → 4 * (R.image (ZMod.cast : ZMod m → ZMod e)).card ≤ e) ∧
      R.card * e ≤ (R.image (ZMod.cast : ZMod m → ZMod e)).card * m := by
  by_cases hc : 0 < m ∧ R.Nonempty
  swap
  · exact ⟨0, fun hm hR => absurd ⟨hm, hR⟩ hc⟩
  have : NeZero m := ⟨hc.1.ne'⟩
  obtain ⟨e, hdvd, he, hiff, -, hgrow, -, hDA⟩ :=
    kneserZModQuotient m 4 (fun _ => R) (by norm_num) fun _ => hc.2
  refine ⟨e, fun _ _ hn2 hn => ?_⟩
  have : NeZero e := ⟨he.ne'⟩
  set B := R.image (ZMod.cast : ZMod m → ZMod e) with hB
  have hsum : sumFinset (fun _ : Fin 4 => B) = (B + B) + (B + B) := sumFinset_four _
  have hmiss : (n : ZMod e) ∉ (B + B) + (B + B) := by
    intro h
    apply hn
    rw [hiff, ZMod.cast_natCast hdvd]
    rw [← hsum] at h
    exact h
  have hgrow4 : 4 * B.card ≤ ((B + B) + (B + B)).card + 3 := by
    have := (hgrow 4 le_rfl (by norm_num)).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [← hsum]
    exact this
  have hgrow2 : 2 * B.card ≤ (B + B).card + 1 := by
    have := (hgrow 2 (by norm_num) (by norm_num)).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [sumFinset_two] at this
    exact this
  obtain ⟨hodd, heven⟩ := halfWordZMod e n (B + B) hmiss
  refine ⟨hdvd, he, hmiss, hgrow4, ?_, fun hev => ?_, hDA 0⟩
  · rcases Nat.even_or_odd e with hev | hod
    · have := heven hev (even_iff_two_dvd.mpr hn2)
      omega
    · have := hodd hod
      omega
  · have := heven hev (even_iff_two_dvd.mpr hn2)
    omega

/-- **Reflection about `n/2`.** For `a ≥ 1/2 - c` the prefix at `c = 67/220` lies in
`[(1/2 - c) n, c n]`, whose reflection about `n/2` pairs its members. -/
theorem large_reflection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h2 : ∀ᶠ n in U, 2 ∣ n) (ha : 43 / 220 ≤ a) :
    P (67 / 220) ≤ 3 / 55 := by
  have homit : ∀ᶠ n in (U : Filter ℕ), ¬ MemInt (S n) ((n / 2 : ℕ) : ℤ) := by
    filter_upwards [hP.omits, h2] with n hn h2n
    rintro ⟨m, hm, hmeq⟩
    have hm' : m = n / 2 := by exact_mod_cast hmeq
    obtain ⟨k, rfl⟩ := h2n
    apply hn
    have hsum := (S (2 * k)).add_mem hm hm
    rwa [hm', show 2 * k / 2 + 2 * k / 2 = 2 * k by omega] at hsum
  have hμ : Tendsto (fun n : ℕ => ((((n / 2 : ℕ) : ℤ)) : ℝ) / n) U (𝓝 (2 * (1 / 4))) := by
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    refine tendsto_div_of_abs_sub_le (K := 1) hP.le_atTop (Eventually.of_forall fun n => ?_)
    have h₁ : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
    have h₂ : (n : ℝ) < ((n / 2 : ℕ) : ℝ) * 2 + 2 := by
      exact_mod_cast (show n < n / 2 * 2 + 2 by omega)
    rw [Int.cast_natCast, abs_le]
    constructor <;> linarith
  have hpair := pairCountOmittedLimit hP.toIsProfile homit hμ (α := 43 / 220) (β := 67 / 220)
    (by norm_num) (by norm_num)
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (43 / 220) ha
  rw [show (2 : ℝ) * (1 / 4) - 43 / 220 = 67 / 220 by norm_num,
    show (2 : ℝ) * (1 / 4) - 67 / 220 = 43 / 220 by norm_num, hzero] at hpair
  linarith

/-- **The thin case.** On `153/1100 ≤ a ≤ 43/220`, a projected mass `Z_a((1 + a)/4) ≤ a/4`
bounds the prefix at `67/220` by `3/55`: the prefix below `t - a` reflects about `n - 4x` into
holes above `t`, or is empty for `a ≥ 1/7`. -/
theorem large_thin {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 153 / 1100 ≤ a) (ha' : a ≤ 43 / 220)
    (hz : windowMass P a ((1 + a) / 4) ≤ a / 4) : P (67 / 220) ≤ 3 / 55 := by
  have ha0 : 0 < a := by linarith
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  have hct := profile_sub_le hP.toIsProfile (show (1 + a) / 4 ≤ 67 / 220 by linarith)
  unfold windowMass at hz
  rcases le_or_gt (1 / 7) a with h7 | h7
  · have := hzero ((1 + a) / 4 - a) (by linarith)
    linarith
  -- Reflection about `n - 4x`.
  obtain ⟨homit, hlim⟩ := omittedPeriodMultiple hP (leastPositive_actualPeriod hP ha0) 4
  have hμ : Tendsto (fun n : ℕ =>
      ((((n : ℤ) - ((4 : ℕ) : ℤ) * (leastPositive (S n) : ℤ) : ℤ) : ℝ)) / n) U
      (𝓝 (2 * ((1 - 4 * a) / 2))) := by
    rw [show 2 * ((1 - 4 * a) / 2) = 1 - ((4 : ℕ) : ℝ) * a by push_cast; ring]
    simpa only [Int.cast_sub, Int.cast_mul] using hlim
  have hpair := pairCountOmittedLimit hP.toIsProfile homit hμ (α := a) (β := (1 + a) / 4 - a)
    ha0.le (by linarith)
  rw [show 2 * ((1 - 4 * a) / 2) - a = 1 - 5 * a by ring,
    show 2 * ((1 - 4 * a) / 2) - ((1 + a) / 4 - a) = 1 - 3 * a - (1 + a) / 4 by ring,
    hzero a le_rfl] at hpair
  have h₁ := profile_sub_le hP.toIsProfile (show 1 - 5 * a ≤ 67 / 220 by linarith)
  have h₂ := profile_sub_le hP.toIsProfile (show (1 + a) / 4 ≤ 1 - 3 * a - (1 + a) / 4 by linarith)
  linarith

/-- **Saturation of the fourfold word.** Let `Z_Y(t) > Y/4` at `t = (1 + Y)/4`, so that four
cutoffs `t` fit the budget `1 + Y`. In the stabilizer quotient of the fourfold word, the index `e`
and the labels `B` of the window satisfy `4|B| = e + 1`, the target label `b` misses `4B`,
Kneser gives `4|B| ≤ |4B| + 3`, and every label of `2B` is filled from `(1/2 - Y) n`. -/
theorem fourfoldSaturation {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {y : ℕ → ℕ} {Y : ℝ} (hP : StandingProfile U S P a) (h2 : ∀ᶠ n in U, 2 ∣ n)
    (hy : IsActualPeriod U S y Y) (hz : Y / 4 < windowMass P Y ((1 + Y) / 4)) :
    ∃ (e : ℕ) (b : ZMod e) (B : Finset (ZMod e)), 0 < e ∧ 4 * B.card = e + 1 ∧
      (0 : ZMod e) ∈ B ∧ b ∉ (B + B) + (B + B) ∧ 4 * B.card ≤ ((B + B) + (B + B)).card + 3 ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ B + B → (1 / 2 - Y) * n ≤ z → z ∈ S n := by
  have hl := hP.le_atTop
  have hY := hy.pos
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + Y) / 4 := ⟨_, rfl⟩
  rw [← ht] at hz
  obtain ⟨δ, hδ, hZ⟩ : ∃ δ : ℝ, 0 < δ ∧ windowMass P Y t = Y / 4 + δ :=
    ⟨windowMass P Y t - Y / 4, by linarith, by ring⟩
  -- The fourfold word `t, t, t, t` within the budget.
  obtain ⟨T, -, hTlim, hbudget, hnest, hDlim⟩ := inwardTrim U S P y Y (fun n => n) 1 4
    (fun _ => t) hP.toIsProfile hy hone (by linarith) (fun _ => by show 0 ≤ t; rw [ht]; linarith)
    (by show ∑ _ : Fin 4, t ≤ 1 + Y; rw [Fin.sum_univ_four, ht]; linarith)
  have hT (n : ℕ) (i : Fin 4) : T i n = T 0 n :=
    le_antisymm (hnest i 0 le_rfl n) (hnest 0 i le_rfl n)
  have hR (n : ℕ) : (fun i => rowResidues (S n) (y n) (T i n)) =
      fun _ : Fin 4 => rowResidues (S n) (y n) (T 0 n) := funext fun i => by rw [hT n i]
  have hT0 : Tendsto (fun n => (T 0 n : ℝ) / n) U (𝓝 t) := hTlim 0
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℝ, ∀ n, D n = ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hD : Tendsto (fun n => D n / n) U (𝓝 (Y / 4 + δ)) := by
    rw [← hZ]
    exact (hDlim 0).congr fun n => by rw [hDdef]
  -- The good targets.
  have hgood : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ 0 < y n ∧ y n ∈ S n ∧ 2 ∣ n ∧
      (n : ZMod (y n)) ∉ sumFinset (fun _ : Fin 4 => rowResidues (S n) (y n) (T 0 n)) := by
    filter_upwards [hl (eventually_gt_atTop 0), hy.tendsto.eventually (lt_mem_nhds hY), hy.mem,
      hP.omits, h2, hbudget] with n hn hyn hyS hnS h2n hb
    have hy0 : 0 < y n := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    have hw := wordOmission (S n) n (y n) 4 (fun i => T i n) hnS hyS hy0 hb
    rw [hR n] at hw
    exact ⟨hn, hy0, hyS, h2n, hw⟩
  -- Kneser's theorem in the stabilizer quotient at each target.
  choose E hE using fun n => exists_fourfoldIndex (y n) n (rowResidues (S n) (y n) (T 0 n))
  have hE' (n : ℕ) (hy0 : 0 < y n) (h2n : 2 ∣ n)
      (hmn : (n : ZMod (y n)) ∉ sumFinset (fun _ : Fin 4 => rowResidues (S n) (y n) (T 0 n))) :=
    hE n hy0 ⟨0, zero_mem_rowResidues _ _ _⟩ h2n hmn
  -- The index is bounded, so eventually constant.
  have hEineq : ∀ᶠ n : ℕ in (U : Filter ℕ), (E n : ℝ) * (4 * D n) ≤ (E n + 1) * y n := by
    filter_upwards [hgood] with n hn
    obtain ⟨-, hy0, -, h2n, hmn⟩ := hn
    obtain ⟨-, -, -, -, h4, -, hDA⟩ := hE' n hy0 h2n hmn
    have h₀ := (Nat.cast_le (α := ℝ)).mpr hDA
    have h₁ := (Nat.cast_le (α := ℝ)).mpr h4
    push_cast at h₀ h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (y n))
    rw [hDdef]
    linarith
  have hEbound : ∀ᶠ n : ℕ in (U : Filter ℕ), E n ≤ ⌈Y / δ + 1⌉₊ := by
    filter_upwards [hEineq, hD.eventually (lt_mem_nhds (by linarith : Y / 4 + δ / 2 < Y / 4 + δ)),
      hy.tendsto.eventually (gt_mem_nhds (by linarith : Y < Y + δ)), hgood]
      with n hEn hDn hyn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
    rw [lt_div_iff₀ hn'] at hDn
    rw [div_lt_iff₀ hn'] at hyn
    have h₀ : (E n : ℝ) * ((Y + 2 * δ) * n) ≤ E n * (4 * D n) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h₁ : ((E n : ℝ) + 1) * y n ≤ (E n + 1) * ((Y + δ) * n) :=
      mul_le_mul_of_nonneg_left hyn.le (by positivity)
    have h₂ : (E n : ℝ) * δ * n ≤ (Y + δ) * n := by linarith
    have h₃ := le_of_mul_le_mul_right h₂ hn'
    have h₄ : (E n : ℝ) ≤ Y / δ + 1 := by
      have := (le_div_iff₀ hδ).mpr h₃
      rwa [add_div, div_self hδ.ne'] at this
    exact Nat.cast_le.mp (h₄.trans (Nat.le_ceil _))
  obtain ⟨e, -, hEc⟩ := boundedEventuallyConst U E _ hEbound
  have he0 : 0 < e := by
    obtain ⟨n, hn, hEn⟩ := (hgood.and hEc).exists
    obtain ⟨-, hy0, -, h2n, hmn⟩ := hn
    exact hEn ▸ (hE' n hy0 h2n hmn).2.1
  have : NeZero e := ⟨he0.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  -- The target label and the labels of the window are eventually constant.
  obtain ⟨r, -, hrc⟩ := boundedEventuallyConst U (fun n => n % e) e
    (Eventually.of_forall fun n => (Nat.mod_lt _ he0).le)
  obtain ⟨b, hbdef⟩ : ∃ b : ZMod e, (r : ZMod e) = b := ⟨_, rfl⟩
  have hb : ∀ᶠ n : ℕ in (U : Filter ℕ), (n : ZMod e) = b := by
    filter_upwards [hrc] with n hrn
    rw [← hbdef, ← ZMod.natCast_mod n e]
    exact congrArg Nat.cast hrn
  obtain ⟨B, hB⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (y n) (T 0 n)).image (ZMod.cast : ZMod (y n) → ZMod e))
  have hfacts : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ 0 < y n ∧ y n ∈ S n ∧ 2 ∣ n ∧ e ∣ y n ∧
      (n : ZMod e) = b ∧ b ∉ (B + B) + (B + B) ∧ 4 * B.card ≤ ((B + B) + (B + B)).card + 3 ∧
      4 * B.card ≤ e + 1 ∧ (rowResidues (S n) (y n) (T 0 n)).card * e ≤ B.card * y n ∧
      (rowResidues (S n) (y n) (T 0 n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B := by
    filter_upwards [hgood, hEc, hb, hB] with n hn hEn hbn hBn
    obtain ⟨hn0, hy0, hyS, h2n, hmn⟩ := hn
    obtain ⟨hdvd, -, hmissK, hgrow, h4, -, hDA⟩ := hE' n hy0 h2n hmn
    rw [hEn] at hdvd hmissK hgrow h4 hDA
    simp only [hBn, hbn] at hmissK hgrow h4 hDA
    exact ⟨hn0, hy0, hyS, h2n, hdvd, hbn, hmissK, hgrow, h4, hDA, hBn⟩
  obtain ⟨n₀, hn₀⟩ := hfacts.exists
  obtain ⟨-, -, -, -, -, -, hbB, hgrow, h4, -, hBn₀⟩ := hn₀
  have h0B : (0 : ZMod e) ∈ B := by
    rw [← hBn₀]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  -- The window mass against the label count: `4|B| = e + 1` and `e δ ≤ Y/4`.
  have hmass : (Y / 4 + δ) * e ≤ B.card * Y := by
    have hle : Y / 4 + δ ≤ B.card * Y / e := by
      refine le_of_tendsto_of_tendsto hD
        ((hy.tendsto.const_mul (B.card : ℝ)).div_const (e : ℝ)) ?_
      filter_upwards [hfacts, hl (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [show (B.card : ℝ) * ((y n : ℝ) / n) / e = B.card * y n / e / n by ring, hDdef]
      refine div_le_div_of_nonneg_right ((le_div_iff₀ he').mpr ?_) hn'.le
      exact_mod_cast hn.2.2.2.2.2.2.2.2.2.1
    rwa [le_div_iff₀ he'] at hle
  have h4eq : 4 * B.card = e + 1 := by
    by_contra hne
    have h₁ : 4 * (B.card : ℝ) ≤ e := by exact_mod_cast (by omega : 4 * B.card ≤ e)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hY.le
    have h₃ : (0 : ℝ) < δ * e := mul_pos hδ he'
    linarith
  have hBR : (B.card : ℝ) = (e + 1) / 4 := by
    have : 4 * (B.card : ℝ) = e + 1 := by exact_mod_cast h4eq
    linarith
  have heδ : (e : ℝ) * δ ≤ Y / 4 := by
    rw [hBR] at hmass
    linarith
  -- The tails. The window has at most `(e + 1) y/(4e) - |R|` holes in each label.
  have hD4 : ∀ᶠ n : ℕ in (U : Filter ℕ), (y n : ℝ) + 1 ≤ 4 * D n := by
    filter_upwards [(hy.tendsto.add h1n).eventually (gt_mem_nhds (by linarith : Y + 0 < Y + 2 * δ)),
      (hD.const_mul 4).eventually (lt_mem_nhds (by linarith : Y + 2 * δ < 4 * (Y / 4 + δ))),
      hl (eventually_gt_atTop 0)] with n h₁ h₂ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h₃ : ((y n : ℝ) + 1) / n < 4 * D n / n := by
      rw [add_div, mul_div_assoc]
      linarith
    exact ((div_lt_div_iff_of_pos_right hn').mp h₃).le
  have hheight : ∀ᶠ n : ℕ in (U : Filter ℕ), 2 * (T 0 n : ℝ) - 2 * y n + 2 * e +
      (e + 1) * y n / 2 - 2 * e * D n < (1 / 2 - Y) * n := by
    have hlim : Tendsto (fun n => (2 * (T 0 n : ℝ) - 2 * y n + 2 * e + (e + 1) * y n / 2 -
        2 * e * D n) / n) U (𝓝 (2 * t - 2 * Y + 2 * e * 0 + (e + 1) / 2 * Y -
          2 * e * (Y / 4 + δ))) := by
      refine (((((hT0.const_mul 2).sub (hy.tendsto.const_mul 2)).add
        (h1n.const_mul (2 * (e : ℝ)))).add (hy.tendsto.const_mul (((e : ℝ) + 1) / 2))).sub
          (hD.const_mul (2 * (e : ℝ)))).congr' ?_
      filter_upwards [hl (eventually_gt_atTop 0)] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hlt : 2 * t - 2 * Y + 2 * e * 0 + (e + 1) / 2 * Y - 2 * e * (Y / 4 + δ) <
        1 / 2 - Y := by
      have : (0 : ℝ) < e * δ := by positivity
      rw [ht]
      linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), hl (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rwa [div_lt_iff₀ hn'] at h
  have hfill : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ z : ℕ, (z : ZMod e) ∈ B + B →
      (1 / 2 - Y) * n ≤ z → z ∈ S n := by
    filter_upwards [hfacts, hD4, hheight] with n hn hDn hhn z hz hzh
    obtain ⟨-, hy0, hyS, -, hdvd, -, -, -, -, -, hBn⟩ := hn
    obtain ⟨α, hα, β, hβ, hαβ⟩ := Finset.mem_add.mp hz
    obtain ⟨w₀, hw₀⟩ := exists_windowStart he0 (T 0 n) (y n) α
    obtain ⟨w₁, hw₁⟩ := exists_windowStart he0 (T 0 n) (y n) β
    -- Each chosen fiber has at most the holes of all the labels of the window.
    have hH := sum_windowHoles (T := T 0 n) hyS hy0 he0 hdvd
    rw [hBn] at hH
    have hsel₀ : (windowHoles (S n) (y n) e (T 0 n) α : ℝ) ≤
        B.card * ((y n / e : ℕ) : ℝ) - (rowResidues (S n) (y n) (T 0 n)).card := by
      rw [← hH]
      exact Finset.single_le_sum (f := fun γ => (windowHoles (S n) (y n) e (T 0 n) γ : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hα
    have hsel₁ : (windowHoles (S n) (y n) e (T 0 n) β : ℝ) ≤
        B.card * ((y n / e : ℕ) : ℝ) - (rowResidues (S n) (y n) (T 0 n)).card := by
      rw [← hH]
      exact Finset.single_le_sum (f := fun γ => (windowHoles (S n) (y n) e (T 0 n) γ : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hβ
    have hφ : (e : ℝ) * ((y n / e : ℕ) : ℝ) = y n := by
      rw [Nat.cast_div hdvd he'.ne']
      field_simp
    have hAφ : 4 * ((B.card : ℝ) * ((y n / e : ℕ) : ℝ)) = (e + 1) * ((y n / e : ℕ) : ℝ) := by
      rw [hBR]
      ring
    have hAy : (e : ℝ) * ((B.card : ℝ) * ((y n / e : ℕ) : ℝ)) = (e + 1) * y n / 4 := by
      rw [hBR, ← hφ]
      ring
    rw [hDdef] at hDn hhn
    refine filledTails (S n) (y n) e 2 ![T 0 n, T 0 n] ![α, β] ![w₀, w₁] hyS he0 hdvd
      (Or.inl rfl) (fun i => by fin_cases i; exacts [hw₀, hw₁]) ?_ z
      (by rw [Fin.sum_univ_two]; exact hαβ.symm) ?_
    · rw [ite_eq_left rfl, Fin.sum_univ_two]
      show 2 * (windowHoles (S n) (y n) e (T 0 n) α + windowHoles (S n) (y n) e (T 0 n) β) + 1 ≤
        y n / e
      have key : 2 * ((windowHoles (S n) (y n) e (T 0 n) α : ℝ) +
          windowHoles (S n) (y n) e (T 0 n) β) + 1 ≤ ((y n / e : ℕ) : ℝ) := by
        linarith
      exact_mod_cast key
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      show w₀ + w₁ + (e : ℤ) * ((windowHoles (S n) (y n) e (T 0 n) α : ℤ) +
        windowHoles (S n) (y n) e (T 0 n) β) ≤ z
      have h₀ : (w₀ : ℝ) ≤ T 0 n - y n + e := by exact_mod_cast hw₀.2.2
      have h₁ : (w₁ : ℝ) ≤ T 0 n - y n + e := by exact_mod_cast hw₁.2.2
      have h₂ := mul_le_mul_of_nonneg_left (add_le_add hsel₀ hsel₁) he'.le
      have key : (w₀ : ℝ) + w₁ + e * ((windowHoles (S n) (y n) e (T 0 n) α : ℝ) +
          windowHoles (S n) (y n) e (T 0 n) β) ≤ z := by
        linarith
      exact_mod_cast key
  exact ⟨e, b, B, he0, h4eq, h0B, hbB, hgrow, hb, hfill⟩

/-- **The dense case.** On `153/1100 ≤ a ≤ 43/220`, a projected mass `Z_a((1 + a)/4) > a/4`
bounds the prefix at `67/220` by `3/55`. The fourfold saturation gives `e ≡ 3 mod 4`, which with
`e ∤ 105` forces `e ≥ 11`, and Kneser leaves at most two labels for the prefix through
`min(67/220, 2a - 1/1000) n`. -/
theorem large_dense {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 153 / 1100 ≤ a)
    (ha' : a ≤ 43 / 220) (hz : a / 4 < windowMass P a ((1 + a) / 4)) :
    P (67 / 220) ≤ 3 / 55 := by
  classical
  have ha0 : 0 < a := by linarith
  obtain ⟨e, b, B, he0, h4eq, h0B, hbB, hgrow, hb, htail⟩ :=
    fourfoldSaturation hP (h420.mono fun n h => (by norm_num : 2 ∣ 420).trans h)
      (leastPositive_actualPeriod hP ha0) hz
  have : NeZero e := ⟨he0.ne'⟩
  -- The index is at least `11`: `e ≡ 3 mod 4`, and `e ∤ 105` since `0 ∈ 4B`.
  have he11 : 11 ≤ e := by
    have hsmall : ∀ e' < 11, e' % 4 = 3 → e' ∣ 105 := by decide
    by_contra hlt
    have hd := hsmall e (by omega) (by omega)
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    apply hbB
    rw [← hbn, (ZMod.natCast_eq_zero_iff n e).mpr (hd.trans ((by norm_num : 105 ∣ 420).trans hn))]
    simpa using Finset.add_mem_add (Finset.add_mem_add h0B h0B) (Finset.add_mem_add h0B h0B)
  -- At most two labels `r` have `b - r ∉ 4B`, since `|4B| ≥ e - 2`.
  have hQ : (Finset.univ.filter fun r : ZMod e => b - r ∉ (B + B) + (B + B)).card ≤ 2 := by
    have hsub : (Finset.univ.filter fun r : ZMod e => b - r ∉ (B + B) + (B + B)).image (b - ·) ⊆
        ((B + B) + (B + B))ᶜ := fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_compl.mpr (Finset.mem_filter.mp hr).2
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ sub_right_injective, Finset.card_compl, ZMod.card] at this
    omega
  -- Every label of `4B` is filled from `(1 - 2a + 1/2000) n`.
  have htail4 : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ (B + B) + (B + B) →
      (1 - (2 * a - 1 / 2000)) * n ≤ z → z ∈ S n :=
    (tails_add hP.le_atTop he0 (by linarith : (0 : ℝ) ≤ 1 / 2 - a)
      (by norm_num : (0 : ℝ) < 1 / 2000) htail).mono fun n hn z hz hzh => hn z hz (by linarith)
  have hm (m : ℝ) (hma : a ≤ m) (hm1 : m ≤ 1) (hm2 : m ≤ 2 * a - 1 / 2000) :=
    prefix_le_card hP hb htail4 ha0.le hma hm1 hm2
  have he' : (11 : ℝ) ≤ e := by exact_mod_cast he11
  have hQ' : ((Finset.univ.filter fun r : ZMod e => b - r ∉ (B + B) + (B + B)).card : ℝ) ≤ 2 := by
    exact_mod_cast hQ
  rcases le_or_gt (67 / 220 : ℝ) (2 * a - 1 / 1000) with h | h
  · have h₁ := hm (67 / 220) (by linarith) (by norm_num) (by linarith)
    have h₂ := mul_le_mul_of_nonneg_left he' (profile_nonneg hP.toIsProfile (67 / 220))
    have h₃ := mul_le_mul_of_nonneg_right hQ' (show 0 ≤ 67 / 220 - a by linarith)
    linarith
  · have h₁ := hm (2 * a - 1 / 1000) (by linarith) (by linarith) (by linarith)
    have h₂ := mul_le_mul_of_nonneg_left he' (profile_nonneg hP.toIsProfile (2 * a - 1 / 1000))
    have h₃ := mul_le_mul_of_nonneg_right hQ' (show 0 ≤ 2 * a - 1 / 1000 - a by linarith)
    have h₄ := profile_sub_le hP.toIsProfile h.le
    linarith

/-- **Anchor A1 at large minima.** On multiples of `420`, the prefix at `67/220` is at most
`3/55` once the least positive member has scale at least `153/1100`. -/
theorem large (aHi : ℝ) : ScaledPrefixBound 420 (67 / 220) (3 / 55) (153 / 1100) aHi :=
  scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo _ hlt => by
    have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
    have hbound : P (67 / 220) ≤ 3 / 55 := by
      rcases le_or_gt (43 / 220) a with h | h
      · exact large_reflection hP (h420.mono fun n h => (by norm_num : 2 ∣ 420).trans h) h
      rcases le_or_gt (windowMass P a ((1 + a) / 4)) (a / 4) with hz | hz
      · exact large_thin hP haLo h.le hz
      · exact large_dense hP h420 haLo h.le hz
    linarith

end Erdos361.A1
