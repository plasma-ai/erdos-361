module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Anchor A1 with three windows

On `19/220 ≤ a ≤ 6/55` with excess at `c = 67/220`, the last two windows below `c` carry at most
`a/2`.

The word `2(R_0 + R_1)` of the windows ending at `c n` and `c n - x` misses the target, since
`4c - 2a ≤ 1 + a`. In its stabilizer quotient of index `e`, with `U, V` the labels of the two
windows and `C = U + V`, Kneser gives `2(|U| + |V|) = e + 1` and `|2C| ≥ e - 2`. The deficit
`δ = (e + 1) a/2 - e (z_0 + z_1)` counts the holes of the occupied fibers, every label of `C` is
filled from `H = 2c - 3a + δ`, and every label of `2C` from `2H`. Below `Γ = 1 - 2H` only the
two labels of `T = {r : b - r ∉ 2C}` occur. A label of `U` outside `T` then has at least
`min(a, Γ - c + a)` of holes, and the prefix below `c - 2a` lies in `T`. -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)
open scoped Pointwise

namespace Erdos361.A1

open Shared

/-- The four-slot word `A 0, A 1, A 0, A 1` modulo `m` missing an even target `n`. With `e` the
index of the stabilizer of its sum and `C` the sum of the labels of the first two slots, the
label of `n` misses `C + C`, Kneser gives `2(|A 0'| + |A 1'|) ≤ |C + C| + 3`, the two slots have
at most `(e + 1)/2` labels together, or `e/2` for even `e`, and each slot has at most
`|labels| m / e` residues. -/
theorem exists_twoWindowIndex (m n : ℕ) (A : Fin 4 → Finset (ZMod m)) :
    ∃ e : ℕ, 0 < m → (∀ i, (A i).Nonempty) → A 2 = A 0 → A 3 = A 1 → 2 ∣ n →
      (n : ZMod m) ∉ sumFinset A →
      e ∣ m ∧ 0 < e ∧
      (n : ZMod e) ∉ (A 0).image (ZMod.cast : ZMod m → ZMod e) +
          (A 1).image (ZMod.cast : ZMod m → ZMod e) +
        ((A 0).image (ZMod.cast : ZMod m → ZMod e) + (A 1).image (ZMod.cast : ZMod m → ZMod e)) ∧
      2 * (((A 0).image (ZMod.cast : ZMod m → ZMod e)).card +
          ((A 1).image (ZMod.cast : ZMod m → ZMod e)).card) ≤
        ((A 0).image (ZMod.cast : ZMod m → ZMod e) + (A 1).image (ZMod.cast : ZMod m → ZMod e) +
          ((A 0).image (ZMod.cast : ZMod m → ZMod e) +
            (A 1).image (ZMod.cast : ZMod m → ZMod e))).card + 3 ∧
      2 * (((A 0).image (ZMod.cast : ZMod m → ZMod e)).card +
          ((A 1).image (ZMod.cast : ZMod m → ZMod e)).card) ≤ e + 1 ∧
      (Even e → 2 * (((A 0).image (ZMod.cast : ZMod m → ZMod e)).card +
          ((A 1).image (ZMod.cast : ZMod m → ZMod e)).card) ≤ e) ∧
      ∀ i, (A i).card * e ≤ ((A i).image (ZMod.cast : ZMod m → ZMod e)).card * m := by
  by_cases hc : 0 < m ∧ ∀ i, (A i).Nonempty
  swap
  · exact ⟨0, fun hm hA => absurd ⟨hm, hA⟩ hc⟩
  have : NeZero m := ⟨hc.1.ne'⟩
  obtain ⟨e, hdvd, he, hiff, -, hgrow, -, hDA⟩ := kneserZModQuotient m 4 A (by norm_num) hc.2
  refine ⟨e, fun _ _ h2 h3 hn2 hn => ?_⟩
  have : NeZero e := ⟨he.ne'⟩
  have hsum : sumFinset (fun i => (A i).image (ZMod.cast : ZMod m → ZMod e)) =
      (A 0).image (ZMod.cast : ZMod m → ZMod e) + (A 1).image (ZMod.cast : ZMod m → ZMod e) +
        ((A 0).image (ZMod.cast : ZMod m → ZMod e) +
          (A 1).image (ZMod.cast : ZMod m → ZMod e)) := by
    rw [sumFinset_four, h2, h3]
  have hmiss : (n : ZMod e) ∉ (A 0).image (ZMod.cast : ZMod m → ZMod e) +
      (A 1).image (ZMod.cast : ZMod m → ZMod e) +
      ((A 0).image (ZMod.cast : ZMod m → ZMod e) + (A 1).image (ZMod.cast : ZMod m → ZMod e)) := by
    intro h
    apply hn
    rw [hiff, ZMod.cast_natCast hdvd, hsum]
    exact h
  -- Kneser's bounds for the first two slots and for all four.
  have hgrow2 : ((A 0).image (ZMod.cast : ZMod m → ZMod e)).card +
      ((A 1).image (ZMod.cast : ZMod m → ZMod e)).card ≤
        ((A 0).image (ZMod.cast : ZMod m → ZMod e) +
          (A 1).image (ZMod.cast : ZMod m → ZMod e)).card + 1 := by
    have := (hgrow 2 (by norm_num) (by norm_num)).2
    rw [Fin.sum_univ_two, sumFinset_two] at this
    exact this
  have hgrow4 := (hgrow 4 le_rfl (by norm_num)).2
  simp only [Fin.castLE_refl] at hgrow4
  rw [Fin.sum_univ_four, hsum, h2, h3] at hgrow4
  obtain ⟨hodd, heven⟩ := halfWordZMod e n _ hmiss
  refine ⟨hdvd, he, hmiss, by omega, ?_, fun hev => ?_, hDA⟩
  · rcases Nat.even_or_odd e with hev | hod
    · have := heven hev (even_iff_two_dvd.mpr hn2)
      omega
    · have := hodd hod
      omega
  · have := heven hev (even_iff_two_dvd.mpr hn2)
    omega

/-- **Saturation of two windows.** Let `0 ≤ v ≤ u` with `2(u + v) ≤ 1 + Y` and
`Z_Y(u) + Z_Y(v) > Y/2`. The stabilizer quotient of the word `u, v, u, v` has an odd index `e`,
labels `A₀ ⊇ A₁ ∋ 0` of the two windows with `2(|A₀| + |A₁|) = e + 1`, and a target label `b`
missing `2C` for `C = A₀ + A₁`, with `|2C| ≥ e - 2`. With the deficit
`δ = (e + 1) Y/2 - e (Z_Y(u) + Z_Y(v)) ≥ 0`, every label of `C` is filled from
`(u + v - 2Y + δ + η) n`, and every label of `A₀` has at most `(δ + η) n / e` holes in the
window ending at `T₀ n ~ u n`. -/
theorem twoWindowSaturation {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {y : ℕ → ℕ} {Y u v : ℝ} (hP : StandingProfile U S P a) (h2 : ∀ᶠ n in U, 2 ∣ n)
    (hy : IsActualPeriod U S y Y) (hv : 0 ≤ v) (hvu : v ≤ u) (hbud : 2 * (u + v) ≤ 1 + Y)
    (hz : Y / 2 < windowMass P Y u + windowMass P Y v) :
    ∃ (e : ℕ) (b : ZMod e) (A₀ A₁ : Finset (ZMod e)) (T₀ : ℕ → ℕ), Odd e ∧
      2 * (A₀.card + A₁.card) = e + 1 ∧ A₁ ⊆ A₀ ∧ (0 : ZMod e) ∈ A₁ ∧
      b ∉ (A₀ + A₁) + (A₀ + A₁) ∧ e + 1 ≤ ((A₀ + A₁) + (A₀ + A₁)).card + 3 ∧
      e * (windowMass P Y u + windowMass P Y v) ≤ (e + 1) * Y / 2 ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧ (∀ᶠ n : ℕ in U, y n ∈ S n ∧ e ∣ y n) ∧
      Tendsto (fun n => (T₀ n : ℝ) / n) U (𝓝 u) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ A₀ + A₁ →
        (u + v - 2 * Y + ((e + 1) * Y / 2 - e * (windowMass P Y u + windowMass P Y v)) + η) *
          n ≤ z → z ∈ S n) ∧
      ∀ α ∈ A₀, ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, (e : ℝ) * windowHoles (S n) (y n) e (T₀ n) α ≤
        ((e + 1) * Y / 2 - e * (windowMass P Y u + windowMass P Y v) + η) * n := by
  have hl := hP.le_atTop
  have hY := hy.pos
  have hu : 0 ≤ u := hv.trans hvu
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  obtain ⟨δ, hδ, hsum⟩ : ∃ δ : ℝ, 0 < δ ∧ windowMass P Y u + windowMass P Y v = Y / 2 + δ :=
    ⟨windowMass P Y u + windowMass P Y v - Y / 2, by linarith, by ring⟩
  rw [hsum]
  -- The four-slot word `u, v, u, v` within the budget.
  obtain ⟨T, -, hTlim, hbudget', hnest, hDlim⟩ := inwardTrim U S P y Y (fun n => n) 1 4
    ![u, v, u, v] hP.toIsProfile hy hone (by linarith)
    (fun i => by fin_cases i; exacts [hu, hv, hu, hv])
    (by rw [Fin.sum_univ_four]; show u + v + u + v ≤ 1 + Y; linarith)
  have hT0 : Tendsto (fun n => (T 0 n : ℝ) / n) U (𝓝 u) := hTlim 0
  have hT1 : Tendsto (fun n => (T 1 n : ℝ) / n) U (𝓝 v) := hTlim 1
  have hT2 (n : ℕ) : T 2 n = T 0 n := le_antisymm (hnest 2 0 le_rfl n) (hnest 0 2 le_rfl n)
  have hT3 (n : ℕ) : T 3 n = T 1 n := le_antisymm (hnest 3 1 le_rfl n) (hnest 1 3 le_rfl n)
  have hT10 (n : ℕ) : T 1 n ≤ T 0 n := hnest 1 0 hvu n
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ n, D n =
      ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) + (rowResidues (S n) (y n) (T 1 n)).card :=
    ⟨_, fun n => rfl⟩
  have hDsum : Tendsto (fun n => D n / n) U (𝓝 (Y / 2 + δ)) := by
    rw [← hsum]
    refine ((hDlim 0).add (hDlim 1)).congr fun n => ?_
    rw [hD, add_div]
  -- The good targets.
  have hgood : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ 0 < y n ∧ y n ∈ S n ∧ 2 ∣ n ∧
      (n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) := by
    filter_upwards [hl (eventually_gt_atTop 0), hy.tendsto.eventually (lt_mem_nhds hY), hy.mem,
      hP.omits, h2, hbudget'] with n hn hyn hyS hnS h2n hb
    have hy0 : 0 < y n := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    exact ⟨hn, hy0, hyS, h2n, wordOmission (S n) n (y n) 4 (fun i => T i n) hnS hyS hy0 hb⟩
  -- Kneser's theorem in the stabilizer quotient at each target.
  choose E hE using fun n =>
    exists_twoWindowIndex (y n) n (fun i => rowResidues (S n) (y n) (T i n))
  have hE' (n : ℕ) (hn : 0 < y n ∧ 2 ∣ n ∧
      (n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n))) :=
    hE n hn.1 (fun i => ⟨0, zero_mem_rowResidues _ _ _⟩) (by simp only [hT2 n])
      (by simp only [hT3 n]) hn.2.1 hn.2.2
  -- The index is bounded, so eventually constant.
  have hEineq : ∀ᶠ n : ℕ in (U : Filter ℕ), (E n : ℝ) * (2 * D n) ≤ (E n + 1) * y n := by
    filter_upwards [hgood] with n hn
    obtain ⟨-, hy0, -, h2n, hmn⟩ := hn
    obtain ⟨-, -, -, -, hhalf, -, hDA⟩ := hE' n ⟨hy0, h2n, hmn⟩
    have h₀ := (Nat.cast_le (α := ℝ)).mpr (hDA 0)
    have h₁ := (Nat.cast_le (α := ℝ)).mpr (hDA 1)
    have h₂ := (Nat.cast_le (α := ℝ)).mpr hhalf
    push_cast at h₀ h₁ h₂
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (y n))
    rw [hD]
    linarith
  have hEbound : ∀ᶠ n : ℕ in (U : Filter ℕ), E n ≤ ⌈2 * Y / δ + 1⌉₊ := by
    filter_upwards [hEineq,
      hDsum.eventually (lt_mem_nhds (by linarith : Y / 2 + δ / 2 < Y / 2 + δ)),
      hy.tendsto.eventually (gt_mem_nhds (by linarith : Y < Y + δ / 2)), hgood]
      with n hEn hDn hyn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
    rw [lt_div_iff₀ hn'] at hDn
    rw [div_lt_iff₀ hn'] at hyn
    have h₀ : (E n : ℝ) * ((Y + δ) * n) ≤ E n * (2 * D n) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h₁ : ((E n : ℝ) + 1) * y n ≤ (E n + 1) * ((Y + δ / 2) * n) :=
      mul_le_mul_of_nonneg_left hyn.le (by positivity)
    have h₂ : (E n : ℝ) * (δ / 2) * n ≤ (Y + δ / 2) * n := by linarith
    have h₃ := le_of_mul_le_mul_right h₂ hn'
    have h₄ : (E n : ℝ) ≤ 2 * Y / δ + 1 := by
      rw [div_add_one hδ.ne', le_div_iff₀ hδ]
      linarith
    exact Nat.cast_le.mp (h₄.trans (Nat.le_ceil _))
  obtain ⟨e, -, hEc⟩ := boundedEventuallyConst U E _ hEbound
  have he0 : 0 < e := by
    obtain ⟨n, hn, hEn⟩ := (hgood.and hEc).exists
    obtain ⟨-, hy0, -, h2n, hmn⟩ := hn
    exact hEn ▸ (hE' n ⟨hy0, h2n, hmn⟩).2.1
  have : NeZero e := ⟨he0.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  -- The target label and the labels of the two windows are eventually constant.
  obtain ⟨r, -, hrc⟩ := boundedEventuallyConst U (fun n => n % e) e
    (Eventually.of_forall fun n => (Nat.mod_lt _ he0).le)
  obtain ⟨b, hbdef⟩ : ∃ b : ZMod e, (r : ZMod e) = b := ⟨_, rfl⟩
  have hb : ∀ᶠ n : ℕ in (U : Filter ℕ), (n : ZMod e) = b := by
    filter_upwards [hrc] with n hrn
    rw [← hbdef, ← ZMod.natCast_mod n e]
    exact congrArg Nat.cast hrn
  obtain ⟨A₀, hA₀⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (y n) (T 0 n)).image (ZMod.cast : ZMod (y n) → ZMod e))
  obtain ⟨A₁, hA₁⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (y n) (T 1 n)).image (ZMod.cast : ZMod (y n) → ZMod e))
  have hfacts : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ 0 < y n ∧ y n ∈ S n ∧ 2 ∣ n ∧ e ∣ y n ∧
      (n : ZMod e) = b ∧ b ∉ A₀ + A₁ + (A₀ + A₁) ∧
      2 * (A₀.card + A₁.card) ≤ (A₀ + A₁ + (A₀ + A₁)).card + 3 ∧
      2 * (A₀.card + A₁.card) ≤ e + 1 ∧ (Even e → 2 * (A₀.card + A₁.card) ≤ e) ∧
      (rowResidues (S n) (y n) (T 0 n)).card * e ≤ A₀.card * y n ∧
      (rowResidues (S n) (y n) (T 1 n)).card * e ≤ A₁.card * y n ∧
      (rowResidues (S n) (y n) (T 0 n)).image (ZMod.cast : ZMod (y n) → ZMod e) = A₀ ∧
      (rowResidues (S n) (y n) (T 1 n)).image (ZMod.cast : ZMod (y n) → ZMod e) = A₁ := by
    filter_upwards [hgood, hEc, hb, hA₀, hA₁] with n hn hEn hbn hA₀n hA₁n
    obtain ⟨hn0, hy0, hyS, h2n, hmn⟩ := hn
    obtain ⟨hdvd, -, hmissK, hgrow, hhalf, heven, hDA⟩ := hE' n ⟨hy0, h2n, hmn⟩
    rw [hEn] at hdvd hmissK hgrow hhalf heven hDA
    have hD0 := hDA 0
    have hD1 := hDA 1
    simp only [hA₀n, hA₁n, hbn] at hmissK hgrow hhalf heven hD0 hD1
    exact ⟨hn0, hy0, hyS, h2n, hdvd, hbn, hmissK, hgrow, hhalf, heven, hD0, hD1, hA₀n, hA₁n⟩
  obtain ⟨n₀, hn₀⟩ := hfacts.exists
  obtain ⟨-, -, -, -, -, -, hbC, hgrow, hhalf, heven, -, -, hA₀n₀, hA₁n₀⟩ := hn₀
  have hA1 : (0 : ZMod e) ∈ A₁ := by
    rw [← hA₁n₀]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hsub : A₁ ⊆ A₀ := by
    rw [← hA₀n₀, ← hA₁n₀]
    exact Finset.image_subset_image (rowResidues_mono _ _ (hT10 n₀))
  -- The masses of the two windows, against their label counts.
  have hZ (i : Fin 4) (A : Finset (ZMod e)) (hAi : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (rowResidues (S n) (y n) (T i n)).card * e ≤ A.card * y n) :
      windowMass P Y (![u, v, u, v] i) ≤ A.card * Y / e := by
    refine le_of_tendsto_of_tendsto (hDlim i)
      ((hy.tendsto.const_mul (A.card : ℝ)).div_const (e : ℝ)) ?_
    filter_upwards [hAi, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [show (A.card : ℝ) * ((y n : ℝ) / n) / e = A.card * y n / e / n by ring]
    refine div_le_div_of_nonneg_right ((le_div_iff₀ he').mpr ?_) hn'.le
    exact_mod_cast hn
  have hmass : (Y / 2 + δ) * e ≤ ((A₀.card : ℝ) + A₁.card) * Y := by
    have h₀ := hZ 0 A₀ (by filter_upwards [hfacts] with n hn; exact hn.2.2.2.2.2.2.2.2.2.2.1)
    have h₁ := hZ 1 A₁ (by filter_upwards [hfacts] with n hn; exact hn.2.2.2.2.2.2.2.2.2.2.2.1)
    have := add_le_add h₀ h₁
    rw [show windowMass P Y (![u, v, u, v] 0) + windowMass P Y (![u, v, u, v] 1) = Y / 2 + δ
      from hsum, ← add_div, ← add_mul, le_div_iff₀ he'] at this
    exact this
  -- The index is odd and the two windows have `(e + 1)/2` labels together.
  have h2m : e + 1 ≤ 2 * (A₀.card + A₁.card) := by
    by_contra hlt
    push Not at hlt
    have h₁ : 2 * ((A₀.card : ℝ) + A₁.card) ≤ e := by
      exact_mod_cast (by omega : 2 * (A₀.card + A₁.card) ≤ e)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hY.le
    have h₃ : (0 : ℝ) < δ * e := mul_pos hδ he'
    linarith
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with hev | hod
    · have := heven hev
      omega
    · exact hod
  have h2m' : 2 * (A₀.card + A₁.card) = e + 1 := by omega
  have hAR : (A₀.card : ℝ) + A₁.card = (e + 1) / 2 := by
    have : 2 * ((A₀.card : ℝ) + A₁.card) = e + 1 := by exact_mod_cast h2m'
    linarith
  -- The tails. The two windows have `(e + 1) y/(2e) - |R_0| - |R_1|` holes in their labels.
  have hD2 : ∀ᶠ n : ℕ in (U : Filter ℕ), (y n : ℝ) + 1 ≤ 2 * D n := by
    filter_upwards [(hy.tendsto.add h1n).eventually (gt_mem_nhds (by linarith : Y + 0 < Y + δ)),
      (hDsum.const_mul 2).eventually (lt_mem_nhds (by linarith : Y + δ < 2 * (Y / 2 + δ))),
      hl (eventually_gt_atTop 0)] with n h₁ h₂ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h₃ : ((y n : ℝ) + 1) / n < 2 * D n / n := by
      rw [add_div, mul_div_assoc]
      linarith
    exact ((div_lt_div_iff_of_pos_right hn').mp h₃).le
  have hdef : Tendsto (fun n => ((e + 1) * (y n : ℝ) / 2 - e * D n) / n) U
      (𝓝 (((e : ℝ) + 1) / 2 * Y - e * (Y / 2 + δ))) := by
    refine ((hy.tendsto.const_mul (((e : ℝ) + 1) / 2)).sub (hDsum.const_mul (e : ℝ))).congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hheight (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (T 0 n : ℝ) + T 1 n - 2 * y n + 2 * e + ((e + 1) * y n / 2 - e * D n) <
        (u + v - 2 * Y + ((e + 1) * Y / 2 - e * (Y / 2 + δ)) + η) * n := by
    have hlim : Tendsto (fun n => ((T 0 n : ℝ) + T 1 n - 2 * y n + 2 * e +
        ((e + 1) * y n / 2 - e * D n)) / n) U
          (𝓝 (u + v - 2 * Y + 2 * e * 0 + (((e : ℝ) + 1) / 2 * Y - e * (Y / 2 + δ)))) := by
      refine ((((hT0.add hT1).sub (hy.tendsto.const_mul 2)).add
        (h1n.const_mul (2 * (e : ℝ)))).add hdef).congr' ?_
      filter_upwards [hl (eventually_gt_atTop 0)] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hlt : u + v - 2 * Y + 2 * e * 0 + (((e : ℝ) + 1) / 2 * Y - e * (Y / 2 + δ)) <
        u + v - 2 * Y + ((e + 1) * Y / 2 - e * (Y / 2 + δ)) + η := by
      linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), hl (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rwa [div_lt_iff₀ hn'] at h
  have hfill (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ z : ℕ,
      (z : ZMod e) ∈ A₀ + A₁ →
      (u + v - 2 * Y + ((e + 1) * Y / 2 - e * (Y / 2 + δ)) + η) * n ≤ z → z ∈ S n := by
    filter_upwards [hfacts, hD2, hheight η hη] with n hn hDn hhn z hz hzh
    obtain ⟨-, hy0, hyS, -, hdvd, -, -, -, -, -, -, -, hA₀n, hA₁n⟩ := hn
    obtain ⟨α, hα, β, hβ, hαβ⟩ := Finset.mem_add.mp hz
    obtain ⟨w₀, hw₀⟩ := exists_windowStart he0 (T 0 n) (y n) α
    obtain ⟨w₁, hw₁⟩ := exists_windowStart he0 (T 1 n) (y n) β
    -- Each chosen fiber has at most the holes of all the labels of its window.
    have hH₀ := sum_windowHoles (T := T 0 n) hyS hy0 he0 hdvd
    have hH₁ := sum_windowHoles (T := T 1 n) hyS hy0 he0 hdvd
    rw [hA₀n] at hH₀
    rw [hA₁n] at hH₁
    have hsel₀ : (windowHoles (S n) (y n) e (T 0 n) α : ℝ) ≤
        A₀.card * ((y n / e : ℕ) : ℝ) - (rowResidues (S n) (y n) (T 0 n)).card := by
      rw [← hH₀]
      exact Finset.single_le_sum (f := fun γ => (windowHoles (S n) (y n) e (T 0 n) γ : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hα
    have hsel₁ : (windowHoles (S n) (y n) e (T 1 n) β : ℝ) ≤
        A₁.card * ((y n / e : ℕ) : ℝ) - (rowResidues (S n) (y n) (T 1 n)).card := by
      rw [← hH₁]
      exact Finset.single_le_sum (f := fun γ => (windowHoles (S n) (y n) e (T 1 n) γ : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hβ
    have hφ : (e : ℝ) * ((y n / e : ℕ) : ℝ) = y n := by
      rw [Nat.cast_div hdvd he'.ne']
      field_simp
    have hAφ : 2 * ((A₀.card : ℝ) * ((y n / e : ℕ) : ℝ) + A₁.card * ((y n / e : ℕ) : ℝ)) =
        (e + 1) * ((y n / e : ℕ) : ℝ) := by
      rw [← add_mul, hAR]
      ring
    have hAy : (e : ℝ) * ((A₀.card : ℝ) * ((y n / e : ℕ) : ℝ) + A₁.card * ((y n / e : ℕ) : ℝ)) =
        (e + 1) * y n / 2 := by
      rw [← add_mul, hAR, ← hφ]
      ring
    rw [hD] at hDn hhn
    refine filledTails (S n) (y n) e 2 ![T 0 n, T 1 n] ![α, β] ![w₀, w₁] hyS he0 hdvd
      (Or.inl rfl) (fun i => by fin_cases i; exacts [hw₀, hw₁]) ?_ z
      (by rw [Fin.sum_univ_two]; exact hαβ.symm) ?_
    · rw [ite_eq_left rfl, Fin.sum_univ_two]
      show 2 * (windowHoles (S n) (y n) e (T 0 n) α + windowHoles (S n) (y n) e (T 1 n) β) + 1 ≤
        y n / e
      have key : 2 * ((windowHoles (S n) (y n) e (T 0 n) α : ℝ) +
          windowHoles (S n) (y n) e (T 1 n) β) + 1 ≤ ((y n / e : ℕ) : ℝ) := by
        linarith
      exact_mod_cast key
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      show w₀ + w₁ + (e : ℤ) * ((windowHoles (S n) (y n) e (T 0 n) α : ℤ) +
        windowHoles (S n) (y n) e (T 1 n) β) ≤ z
      have h₀ : (w₀ : ℝ) ≤ T 0 n - y n + e := by exact_mod_cast hw₀.2.2
      have h₁ : (w₁ : ℝ) ≤ T 1 n - y n + e := by exact_mod_cast hw₁.2.2
      have h₂ := mul_le_mul_of_nonneg_left (add_le_add hsel₀ hsel₁) he'.le
      have key : (w₀ : ℝ) + w₁ + e * ((windowHoles (S n) (y n) e (T 0 n) α : ℝ) +
          windowHoles (S n) (y n) e (T 1 n) β) ≤ z := by
        linarith
      exact_mod_cast key
  -- The holes of one label of the first window are at most all the holes.
  have hholes (α : ZMod e) (hα : α ∈ A₀) (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (e : ℝ) * windowHoles (S n) (y n) e (T 0 n) α ≤
        ((e + 1) * Y / 2 - e * (Y / 2 + δ) + η) * n := by
    filter_upwards [hfacts, hdef.eventually (gt_mem_nhds (by linarith :
      ((e : ℝ) + 1) / 2 * Y - e * (Y / 2 + δ) < (e + 1) * Y / 2 - e * (Y / 2 + δ) + η)),
      hl (eventually_gt_atTop 0)] with n hn hlt hn0
    obtain ⟨-, hy0, hyS, -, hdvd, -, -, -, -, -, -, -, hA₀n, hA₁n⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn', hD] at hlt
    have hH₀ := sum_windowHoles (T := T 0 n) hyS hy0 he0 hdvd
    have hH₁ := sum_windowHoles (T := T 1 n) hyS hy0 he0 hdvd
    rw [hA₀n] at hH₀
    rw [hA₁n] at hH₁
    have hsel : (windowHoles (S n) (y n) e (T 0 n) α : ℝ) ≤
        A₀.card * ((y n / e : ℕ) : ℝ) - (rowResidues (S n) (y n) (T 0 n)).card := by
      rw [← hH₀]
      exact Finset.single_le_sum (f := fun γ => (windowHoles (S n) (y n) e (T 0 n) γ : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hα
    have hnn : 0 ≤ (A₁.card : ℝ) * ((y n / e : ℕ) : ℝ) -
        (rowResidues (S n) (y n) (T 1 n)).card := by
      rw [← hH₁]
      exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hφ : (e : ℝ) * ((y n / e : ℕ) : ℝ) = y n := by
      rw [Nat.cast_div hdvd he'.ne']
      field_simp
    have hAy : (e : ℝ) * ((A₀.card : ℝ) * ((y n / e : ℕ) : ℝ) + A₁.card * ((y n / e : ℕ) : ℝ)) =
        (e + 1) * y n / 2 := by
      rw [← add_mul, hAR, ← hφ]
      ring
    have h₁ := mul_le_mul_of_nonneg_left hsel he'.le
    have h₂ := mul_nonneg he'.le hnn
    linarith
  refine ⟨e, b, A₀, A₁, T 0, heodd, h2m', hsub, hA1, hbC, by omega, ?_, hb,
    hfacts.mono fun n hn => ⟨hn.2.2.1, hn.2.2.2.2.1⟩, hT0, hfill, hholes⟩
  rw [hAR] at hmass
  linarith

/-- **Three windows.** On `19/220 ≤ a ≤ 6/55` with excess at `c = 67/220`, the last two windows
below `c` carry at most `a/2`. With `η = 1/1000`, the labels of `2C` are filled from `(1 - g) n`
for `g = Γ - 3η`, a label of the first window outside `T = {r : b - r ∉ 2C}` gives
`min(a, g - c + a) ≤ δ + η`, and the prefix through `c - 2a` lies in `T`. Then `e ≥ 13`
contradicts the label count, `e = 11` the deficit, and at `e = 9` a nonzero label of `T` has no
members below `g n / 2`, since its double lies outside `T`. -/
theorem three_window {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 19 / 220 ≤ a)
    (ha' : a ≤ 6 / 55) (hH : 3 / 55 < P (67 / 220)) :
    windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) ≤ a / 2 := by
  classical
  by_contra hgt
  push Not at hgt
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  obtain ⟨e, b, A₀, A₁, T₀, heodd, hcard, hsub, h0A₁, hbC, hgrow, hmass, hb, hyS, hT₀, htail,
    hholes⟩ := twoWindowSaturation hP (h420.mono fun n h => (by norm_num : 2 ∣ 420).trans h)
      (leastPositive_actualPeriod hP ha0) (by linarith) (by linarith) (by linarith) hgt
  have : NeZero e := ⟨heodd.pos.ne'⟩
  have he0 : 0 < e := heodd.pos
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  obtain ⟨Z, hZ⟩ : ∃ Z, windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) = Z :=
    ⟨_, rfl⟩
  rw [hZ] at hgt hmass htail hholes
  obtain ⟨δ, hδ⟩ : ∃ δ, ((e : ℝ) + 1) * a / 2 - e * Z = δ := ⟨_, rfl⟩
  rw [hδ] at htail hholes
  have hZP : (e : ℝ) * Z = e * P (67 / 220) - e * P (67 / 220 - 2 * a) := by
    rw [← hZ]
    unfold windowMass
    rw [show (67 : ℝ) / 220 - a - a = 67 / 220 - 2 * a by ring]
    ring
  have hδ0 : 0 ≤ δ := by
    rw [← hδ]
    linarith
  have hδa : δ < a / 2 := by
    have := mul_lt_mul_of_pos_left hgt he'
    rw [← hδ]
    linarith
  -- The index is at least `9`: it is odd, and `e ∤ 105` since `0 ∈ 2C`.
  have h0C : (0 : ZMod e) ∈ (A₀ + A₁) + (A₀ + A₁) := by
    simpa using Finset.add_mem_add (Finset.add_mem_add (hsub h0A₁) h0A₁)
      (Finset.add_mem_add (hsub h0A₁) h0A₁)
  have he105 : ¬ e ∣ 105 := fun hd => by
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    apply hbC
    rw [← hbn, (ZMod.natCast_eq_zero_iff n e).mpr (hd.trans ((by norm_num : 105 ∣ 420).trans hn))]
    exact h0C
  have he9 : 9 ≤ e := by
    have hsmall : ∀ e' < 9, e' % 2 = 1 → e' ∣ 105 := by decide
    by_contra hlt
    exact he105 (hsmall e (by omega) (Nat.odd_iff.mp heodd))
  -- The labels `T` of the prefix below `g n`, and the tails of `2C` from `(1 - g) n`.
  obtain ⟨F, hF⟩ : ∃ F : Finset (ZMod e), F = (A₀ + A₁) + (A₀ + A₁) := ⟨_, rfl⟩
  rw [← hF] at hbC hgrow h0C
  obtain ⟨Tset, hTset⟩ : ∃ Tset : Finset (ZMod e),
      Tset = Finset.univ.filter fun r : ZMod e => b - r ∉ F := ⟨_, rfl⟩
  have hTcard : Tset.card ≤ 2 := by
    have hsub' : Tset.image (b - ·) ⊆ Fᶜ := fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      rw [hTset] at hr
      exact Finset.mem_compl.mpr (Finset.mem_filter.mp hr).2
    have := Finset.card_le_card hsub'
    rw [Finset.card_image_of_injective _ sub_right_injective, Finset.card_compl, ZMod.card] at this
    omega
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 - 2 * (2 * (67 / 220) - 3 * a + δ) - 3 / 1000 := ⟨_, rfl⟩
  have hg1 : g ≤ 1 := by
    rw [hg]
    linarith
  have hg0 : 0 ≤ g := by
    rw [hg]
    linarith
  have htail2 : ∀ᶠ n : ℕ in U, ∀ x : ℕ, (x : ZMod e) ∈ F → (1 - g) * n ≤ x → x ∈ S n := by
    rw [hF]
    refine (tails_add hl he0 (h := 67 / 220 + (67 / 220 - a) - 2 * a + δ + 1 / 1000)
      (by linarith) (by norm_num : (0 : ℝ) < 1 / 1000) (htail (1 / 1000) (by norm_num))).mono
        fun n hn x hx hxh => hn x hx ?_
    rw [hg] at hxh
    linarith
  have hexcl : ∀ᶠ n : ℕ in U, ∀ x ∈ S n, 1 ≤ x → (x : ZMod e) ∉ Tset → g * n < x := by
    filter_upwards [hP.omits, hb, htail2] with n hnS hbn hn x hxS h1 hxT
    have hxF : b - (x : ZMod e) ∈ F := by
      rw [hTset] at hxT
      simpa using hxT
    by_contra hle
    push Not at hle
    have hxn : x ≤ n := by
      exact_mod_cast hle.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hg1)
    have hc := hn (n - x) (by rw [Nat.cast_sub hxn, hbn]; exact hxF)
      (by rw [Nat.cast_sub hxn]; linarith)
    apply hnS
    have := (S n).add_mem hc hxS
    rwa [Nat.sub_add_cancel hxn] at this
  -- (1): a label of the first window outside `T` has holes up to `min(c, g n)`.
  have hA₀3 : 3 ≤ A₀.card := by
    have := Finset.card_le_card hsub
    omega
  obtain ⟨α, hαA, hαT⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (by omega : Tset.card < A₀.card)
  have hconst (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hl
  have hgn : Tendsto (fun n : ℕ => g * n / n) U (𝓝 g) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have hhole1 : min a (g - 67 / 220 + a) ≤ δ + 1 / 1000 := by
    have hφlim : Tendsto (fun n => ((leastPositive (S n) / e : ℕ) : ℝ) / n) U (𝓝 (a / e)) := by
      refine (hP.scale.div_const (e : ℝ)).congr' ?_
      filter_upwards [hyS] with n hn
      rw [Nat.cast_div hn.2 he'.ne', div_right_comm]
    have hXlim : Tendsto (fun n => ((g * n - T₀ n + leastPositive (S n)) / e - 1) / n) U
        (𝓝 ((g - 67 / 220 + a) / e - 0)) := by
      refine (((tendsto_add_div (tendsto_sub_div hgn hT₀) hP.scale).div_const (e : ℝ)).sub
        (hconst 1)).congr fun n => ?_
      ring
    have hup : Tendsto (fun n : ℕ => (δ + 1 / 1000) * n / e / n) U (𝓝 ((δ + 1 / 1000) / e)) :=
      tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by
        rw [show (δ + 1 / 1000) * (n : ℝ) / e - (δ + 1 / 1000) / e * n = 0 by ring]
        simp)
    have hle := le_of_tendsto_of_tendsto
      (((hφlim.min hXlim).congr fun n => min_div_div_right (Nat.cast_nonneg n) _ _).sub
        (hconst 1)) hup ?_
    · rw [sub_zero, sub_zero, min_div_div_right he'.le,
        div_le_div_iff_of_pos_right he'] at hle
      exact hle
    filter_upwards [hholes α hαA (1 / 1000) (by norm_num), hexcl, hyS] with n hhn hexn hyn
    have hLB := le_windowHoles (S := S n) (T := T₀ n) (α := α) (L := g * n) he0 hyn.2
      fun x hx _ hxα => by
        rcases Nat.eq_zero_or_pos x with h0 | hpos
        · exact Or.inl h0
        · exact Or.inr (hexn x hx hpos (by rw [hxα]; exact hαT))
    have hh : (windowHoles (S n) (leastPositive (S n)) e (T₀ n) α : ℝ) ≤
        (δ + 1 / 1000) * n / e := by
      rw [le_div_iff₀ he']
      linarith
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  have h3δ : 1 - 5 * (67 / 220) + 7 * a - 4 / 1000 ≤ 3 * δ := by
    rcases min_choice a (g - 67 / 220 + a) with h | h <;> rw [h] at hhole1
    · linarith
    · rw [hg] at hhole1
      linarith
  -- The prefix through `c - 2a` lies in `T`.
  have hmg : 67 / 220 - 2 * a ≤ g := by
    rw [hg]
    linarith
  have hez := mul_lt_mul_of_pos_left hH he'
  have hp := prefix_le_card hP hb htail2 ha0.le (by linarith) (by linarith) hmg
  rw [← hTset] at hp
  have hTR : (Tset.card : ℝ) ≤ 2 := by exact_mod_cast hTcard
  have hT2 := mul_le_mul_of_nonneg_right hTR (show 0 ≤ 67 / 220 - 2 * a - a by linarith)
  rcases Nat.lt_or_ge e 11 with he11 | he11
  · -- `e = 9`: a nonzero label of `T` has no members below `g n / 2`.
    obtain rfl : e = 9 := by
      have := Nat.odd_iff.mp heodd
      omega
    have hTsub (r : ZMod 9) (hr : r ∈ Tset) (hr0 : r ≠ 0) : r + r ∉ Tset := fun h2r => by
      have key : ∀ r : ZMod 9, r ≠ 0 → (0 : ZMod 9) ≠ r ∧ (0 : ZMod 9) ≠ r + r ∧ r ≠ r + r := by
        decide
      obtain ⟨h₁, h₂, h₃⟩ := key r hr0
      have := Finset.card_le_card (show ({0, r, r + r} : Finset (ZMod 9)) ⊆ Tset by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hTset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hbC⟩
        · exact hr
        · exact h2r)
      rw [Finset.card_eq_three.mpr ⟨0, r, r + r, h₁, h₂, h₃, rfl⟩] at this
      omega
    have hg2 : Tendsto (fun n : ℕ => g * n / 2 / n) U (𝓝 (g / 2)) :=
      tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by
        rw [show g * (n : ℝ) / 2 - g / 2 * n = 0 by ring]
        simp)
    have hcount := prefix_le_labels hP hb htail2 (m := 67 / 220 - 2 * a) (by linarith)
      (by linarith) hmg
      (fun r n => if r = 0 then (leastPositive (S n) : ℝ)
        else max (leastPositive (S n) : ℝ) (g * n / 2))
      (fun r => if r = 0 then a else max a (g / 2))
      (fun r => by
        split_ifs
        · exact hP.scale
        · exact tendsto_max_div hP.scale hg2)
      fun r => by
        filter_upwards [hexcl] with n hexn x hx h1 hxr
        have hyx : (leastPositive (S n) : ℝ) ≤ x := by
          exact_mod_cast (Nat.sInf_le ⟨h1, hx⟩ : leastPositive (S n) ≤ x)
        split_ifs with hr0
        · exact hyx
        refine max_le hyx ?_
        by_cases hrT : r ∈ Tset
        · have h2x := hexn (x + x) ((S n).add_mem hx hx) (by omega)
            (by push_cast; rw [hxr]; exact hTsub r hrT hr0)
          push_cast at h2x
          linarith
        · have := hexn x hx h1 (by rw [hxr]; exact hrT)
          have : 0 ≤ g * n := mul_nonneg hg0 (Nat.cast_nonneg n)
          linarith
    rw [← hTset] at hcount
    have hsplit := (Finset.add_sum_erase Tset (fun r : ZMod 9 => max 0 (67 / 220 - 2 * a -
      if r = 0 then a else max a (g / 2))) (show (0 : ZMod 9) ∈ Tset from
        hTset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hbC⟩)).symm
    have herase : ∑ r ∈ Tset.erase 0, max 0 (67 / 220 - 2 * a -
        if r = 0 then a else max a (g / 2)) ≤ max 0 (67 / 220 - 2 * a - g / 2) := by
      have hc1 : (Tset.erase 0).card ≤ 1 := by
        rw [Finset.card_erase_of_mem (hTset ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using hbC⟩)]
        omega
      refine (Finset.sum_le_card_nsmul _ _ (max 0 (67 / 220 - 2 * a - g / 2)) fun r hr => ?_).trans
        ?_
      · rw [ite_eq_right (Finset.ne_of_mem_erase hr)]
        exact max_le_max le_rfl (by linarith [le_max_right a (g / 2)])
      · rw [nsmul_eq_mul]
        have : ((Tset.erase 0).card : ℝ) ≤ 1 := by exact_mod_cast hc1
        nlinarith [le_max_left 0 (67 / 220 - 2 * a - g / 2)]
    rw [hsplit, ite_eq_left rfl, max_eq_right (by linarith)] at hcount
    push_cast at hδ hZP hez
    rcases le_total (67 / 220 - 2 * a - g / 2) 0 with hB | hB
    · rw [max_eq_left hB] at herase
      linarith
    · rw [max_eq_right hB] at herase
      linarith
  · rcases Nat.lt_or_ge e 13 with he13 | he13
    · -- `e = 11`: the deficit is below `1/110`.
      obtain rfl : e = 11 := by
        have := Nat.odd_iff.mp heodd
        omega
      push_cast at hδ hZP hez hp
      linarith
    · -- `e ≥ 13`: the label count.
      have he13' : (13 : ℝ) ≤ e := by exact_mod_cast he13
      have h₁ := mul_le_mul_of_nonneg_left (show a ≤ 1 / 10 by linarith)
        (show (0 : ℝ) ≤ e - 11 by linarith)
      linarith

/-- **Anchor A1 at `1/10 ≤ a ≤ 6/55`.** The last two windows carry at most `a/2`, and the
prefix below `c - 2a` at most `(c - 3a)₊`. -/
theorem three_high (aLo : ℝ) (haLo : 1 / 10 ≤ aLo) :
    ScaledPrefixBound 420 (67 / 220) (3 / 55) aLo (6 / 55) :=
  scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo' haHi hlt => by
    have hZ := three_window hP (hS.mono fun _ h => h.1) (by linarith) haHi hlt
    unfold windowMass at hZ
    have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    rcases le_total (67 / 220 - a - a) a with h | h
    · have := hzero (67 / 220 - a - a) h
      linarith
    · have h₁ := profile_sub_le hP.toIsProfile h
      have h₂ := hzero a le_rfl
      linarith

end Erdos361.A1
