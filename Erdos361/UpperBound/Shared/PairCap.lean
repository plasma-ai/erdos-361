module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The pair cap

Two cutoffs `u, v` with `2(u + v) ≤ 1 + Y` give the four-slot word `u, v, u, v`, whose projected
sum misses the target. Kneser's theorem and the half-word bound make the index `e` of its
stabilizer odd once `Z_Y(u) + Z_Y(v) > Y/2`, give the sum `C` of the two labels `(e - 1)/2`
elements, and fill every label of `C` from `(1/2 - Y) n`.

With the tails of `C` from `C₀ n`, a member of `S n` at most `n` whose complement has a label of
`C` lies above `n - C₀ n`. This empties the labels `b - C` below `s n` and bounds the sums of a
word against `C`. The receiver inequality with the zero label or a label of `C` as receiver
gives the other rows.

For the rank inequality, Kneser's theorem in the quotient by the stabilizer of
`C + A_{j_1} + … + A_{j_k}` puts the target label in this sum once the ranks pass the threshold.
Members realizing the sum then put the complement of their total in the tail of `C`, unless the
least elements of the ranks sum to at least `1 - C₀`. -/

@[expose] public section

open Filter Topology

open scoped Pointwise

namespace Erdos361.Shared

open OpenMathAgents (sumFinset)

/-- A sum of two sets is their pointwise sum. -/
theorem sumFinset_two {G : Type} [AddCommMonoid G] [DecidableEq G] (A : Fin 2 → Finset G) :
    sumFinset A = A 0 + A 1 := by
  ext x
  rw [OpenMathAgents.mem_sumFinset_iff, Finset.mem_add]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, f 1, hf 1, (Fin.sum_univ_two f).symm⟩
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨![c, d], fun i => by fin_cases i; exacts [hc, hd], Fin.sum_univ_two _⟩

/-- The four-slot word `A 0, A 1, A 0, A 1` modulo `m` missing an even target `n`. With `e` the
index of the stabilizer of its sum and `C` the sum of the labels of the first two slots, the
label of `n` misses `C + C`, `C` has at least `|A 0'| + |A 1'| - 1` labels, the two slots have
at most `(e + 1)/2` labels together, and each slot has at most `|labels| m / e` residues. -/
theorem exists_fourSlotIndex (m n : ℕ) (A : Fin 4 → Finset (ZMod m)) :
    ∃ e : ℕ, 0 < m → (∀ i, (A i).Nonempty) → A 2 = A 0 → A 3 = A 1 → 2 ∣ n →
      (n : ZMod m) ∉ sumFinset A →
      e ∣ m ∧ 0 < e ∧
      (n : ZMod e) ∉ (A 0).image (ZMod.cast : ZMod m → ZMod e) +
          (A 1).image (ZMod.cast : ZMod m → ZMod e) +
        ((A 0).image (ZMod.cast : ZMod m → ZMod e) + (A 1).image (ZMod.cast : ZMod m → ZMod e)) ∧
      ((A 0).image (ZMod.cast : ZMod m → ZMod e)).card +
          ((A 1).image (ZMod.cast : ZMod m → ZMod e)).card ≤
        ((A 0).image (ZMod.cast : ZMod m → ZMod e) +
          (A 1).image (ZMod.cast : ZMod m → ZMod e)).card + 1 ∧
      2 * (((A 0).image (ZMod.cast : ZMod m → ZMod e)).card +
          ((A 1).image (ZMod.cast : ZMod m → ZMod e)).card) ≤ e + 1 ∧
      ∀ i, (A i).card * e ≤ ((A i).image (ZMod.cast : ZMod m → ZMod e)).card * m := by
  by_cases hc : 0 < m ∧ ∀ i, (A i).Nonempty
  swap
  · exact ⟨0, fun hm hA => absurd ⟨hm, hA⟩ hc⟩
  have : NeZero m := ⟨hc.1.ne'⟩
  obtain ⟨e, hdvd, he, hiff, -, hgrow, -, hDA⟩ := kneserZModQuotient m 4 A (by norm_num) hc.2
  refine ⟨e, fun _ _ h2 h3 hn2 hn => ?_⟩
  have : NeZero e := ⟨he.ne'⟩
  -- The label of `n` misses `C + C`, which lies in the sum of the four slots.
  have hmiss : (n : ZMod e) ∉ (A 0).image (ZMod.cast : ZMod m → ZMod e) +
      (A 1).image (ZMod.cast : ZMod m → ZMod e) +
      ((A 0).image (ZMod.cast : ZMod m → ZMod e) + (A 1).image (ZMod.cast : ZMod m → ZMod e)) := by
    intro h
    apply hn
    rw [hiff, ZMod.cast_natCast hdvd]
    obtain ⟨c₁, hc₁, c₂, hc₂, hc⟩ := Finset.mem_add.mp h
    obtain ⟨α₁, hα₁, β₁, hβ₁, rfl⟩ := Finset.mem_add.mp hc₁
    obtain ⟨α₂, hα₂, β₂, hβ₂, rfl⟩ := Finset.mem_add.mp hc₂
    refine (OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨![α₁, β₁, α₂, β₂], fun i => ?_, ?_⟩
    · fin_cases i
      · exact hα₁
      · exact hβ₁
      · show α₂ ∈ (A 2).image _
        rw [h2]
        exact hα₂
      · show β₂ ∈ (A 3).image _
        rw [h3]
        exact hβ₂
    · rw [Fin.sum_univ_four, ← hc]
      exact add_assoc _ _ _
  -- Kneser's bound for the first two slots.
  have hgrow2 : ((A 0).image (ZMod.cast : ZMod m → ZMod e)).card +
      ((A 1).image (ZMod.cast : ZMod m → ZMod e)).card ≤
        ((A 0).image (ZMod.cast : ZMod m → ZMod e) +
          (A 1).image (ZMod.cast : ZMod m → ZMod e)).card + 1 := by
    have := (hgrow 2 (by norm_num) (by norm_num)).2
    rw [Fin.sum_univ_two, sumFinset_two] at this
    exact this
  obtain ⟨hodd, heven⟩ := halfWordZMod e n _ hmiss
  refine ⟨hdvd, he, hmiss, hgrow2, ?_, hDA⟩
  rcases Nat.even_or_odd e with hev | hod
  · have := heven hev (even_iff_two_dvd.mpr hn2)
    omega
  · have := hodd hod
    omega

/-- **Saturation and tails.** -/
theorem pairSaturation : PairSaturation := by
  intro U S P a y Y u v δ hP h2 hy hu hv hbudget hsum hδ
  have hl := hP.le_atTop
  have hY := hy.pos
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  -- Step 1: the four-slot word `u, v, u, v` within the budget.
  obtain ⟨T, -, hTlim, hbudget', hnest, hDlim⟩ := inwardTrim U S P y Y (fun n => n) 1 4
    ![u, v, u, v] hP.toIsProfile hy hone (by linarith)
    (fun i => by fin_cases i; exacts [hu, hv, hu, hv])
    (by rw [Fin.sum_univ_four]; show u + v + u + v ≤ 1 + Y; linarith)
  have hT0 : Tendsto (fun n => (T 0 n : ℝ) / n) U (𝓝 u) := hTlim 0
  have hT1 : Tendsto (fun n => (T 1 n : ℝ) / n) U (𝓝 v) := hTlim 1
  have hT2 (n : ℕ) : T 2 n = T 0 n := le_antisymm (hnest 2 0 le_rfl n) (hnest 0 2 le_rfl n)
  have hT3 (n : ℕ) : T 3 n = T 1 n := le_antisymm (hnest 3 1 le_rfl n) (hnest 1 3 le_rfl n)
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
  choose E hE using fun n => exists_fourSlotIndex (y n) n (fun i => rowResidues (S n) (y n) (T i n))
  have hE' (n : ℕ) (hn : 0 < y n ∧ 2 ∣ n ∧
      (n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n))) :=
    hE n hn.1 (fun i => ⟨0, zero_mem_rowResidues _ _ _⟩) (by simp only [hT2 n])
      (by simp only [hT3 n]) hn.2.1 hn.2.2
  -- The index is bounded, so eventually constant.
  have hEineq : ∀ᶠ n : ℕ in (U : Filter ℕ), (E n : ℝ) * (2 * D n) ≤ (E n + 1) * y n := by
    filter_upwards [hgood] with n hn
    obtain ⟨-, hy0, -, h2n, hmn⟩ := hn
    obtain ⟨-, -, -, -, hhalf, hDA⟩ := hE' n ⟨hy0, h2n, hmn⟩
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
  -- The target label and the labels of the two slots are eventually constant.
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
      (n : ZMod e) = b ∧ b ∉ A₀ + A₁ + (A₀ + A₁) ∧ A₀.card + A₁.card ≤ (A₀ + A₁).card + 1 ∧
      (rowResidues (S n) (y n) (T 0 n)).card * e ≤ A₀.card * y n ∧
      (rowResidues (S n) (y n) (T 1 n)).card * e ≤ A₁.card * y n ∧
      (rowResidues (S n) (y n) (T 0 n)).image (ZMod.cast : ZMod (y n) → ZMod e) = A₀ ∧
      (rowResidues (S n) (y n) (T 1 n)).image (ZMod.cast : ZMod (y n) → ZMod e) = A₁ := by
    filter_upwards [hgood, hEc, hb, hA₀, hA₁] with n hn hEn hbn hA₀n hA₁n
    obtain ⟨hn0, hy0, hyS, h2n, hmn⟩ := hn
    obtain ⟨hdvd, -, hmissK, hgrow, -, hDA⟩ := hE' n ⟨hy0, h2n, hmn⟩
    rw [hEn] at hdvd hmissK hgrow hDA
    have hD0 := hDA 0
    have hD1 := hDA 1
    simp only [hA₀n, hA₁n, hbn] at hmissK hgrow hD0 hD1
    exact ⟨hn0, hy0, hyS, h2n, hdvd, hbn, hmissK, hgrow, hD0, hD1, hA₀n, hA₁n⟩
  obtain ⟨n₀, hn₀⟩ := hfacts.exists
  obtain ⟨-, -, -, h2n₀, -, hb₀, hbC, hgrowC, -, -, hA₀n₀, hA₁n₀⟩ := hn₀
  have hA0 : (0 : ZMod e) ∈ A₀ := by
    rw [← hA₀n₀]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hA1 : (0 : ZMod e) ∈ A₁ := by
    rw [← hA₁n₀]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have h0C : (0 : ZMod e) ∈ A₀ + A₁ := Finset.mem_add.mpr ⟨0, hA0, 0, hA1, add_zero 0⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hbC (Finset.mem_add.mpr ⟨0, h0C, 0, h0C, add_zero 0⟩)
  -- The masses of the two slots, against their label counts.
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
    have h₀ := hZ 0 A₀ (by filter_upwards [hfacts] with n hn; exact hn.2.2.2.2.2.2.2.2.1)
    have h₁ := hZ 1 A₁ (by filter_upwards [hfacts] with n hn; exact hn.2.2.2.2.2.2.2.2.2.1)
    have := add_le_add h₀ h₁
    rw [show windowMass P Y (![u, v, u, v] 0) + windowMass P Y (![u, v, u, v] 1) = Y / 2 + δ
      from hsum, ← add_div, ← add_mul, le_div_iff₀ he'] at this
    exact this
  -- The index is odd and the sum `C` of the two labels has `(e - 1)/2` elements.
  have h2m : e + 1 ≤ 2 * (A₀.card + A₁.card) := by
    by_contra hlt
    push Not at hlt
    have h₁ : 2 * ((A₀.card : ℝ) + A₁.card) ≤ e := by
      exact_mod_cast (by omega : 2 * (A₀.card + A₁.card) ≤ e)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hY.le
    have h₃ : (0 : ℝ) < δ * e := mul_pos hδ he'
    linarith
  obtain ⟨hodd, heven⟩ := halfWordZMod e n₀ (A₀ + A₁) (by rw [hb₀]; exact hbC)
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with hev | hod
    · have := heven hev (even_iff_two_dvd.mpr h2n₀)
      omega
    · exact hod
  have hCcard : 2 * (A₀ + A₁).card + 1 = e := by
    have := hodd heodd
    omega
  have h2m' : 2 * (A₀.card + A₁.card) = e + 1 := by
    have := hodd heodd
    omega
  have h2mR : 2 * ((A₀.card : ℝ) + A₁.card) = e + 1 := by exact_mod_cast h2m'
  have heδ : (e : ℝ) * (2 * δ) ≤ Y := by
    have : ((A₀.card : ℝ) + A₁.card) * Y = (e + 1) * Y / 2 := by
      rw [← h2mR]
      ring
    linarith
  -- Step 2: the tails. The two slots have at most `(Y/(2e) - δ) n + o(n)` holes.
  have hD2 : ∀ᶠ n : ℕ in (U : Filter ℕ), (y n : ℝ) + 1 ≤ 2 * D n := by
    filter_upwards [(hy.tendsto.add h1n).eventually (gt_mem_nhds (by linarith : Y + 0 < Y + δ)),
      (hDsum.const_mul 2).eventually (lt_mem_nhds (by linarith : Y + δ < 2 * (Y / 2 + δ))),
      hl (eventually_gt_atTop 0)] with n h₁ h₂ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h₃ : ((y n : ℝ) + 1) / n < 2 * D n / n := by
      rw [add_div, mul_div_assoc]
      linarith
    exact ((div_lt_div_iff_of_pos_right hn').mp h₃).le
  have hheight : ∀ᶠ n : ℕ in (U : Filter ℕ), (T 0 n : ℝ) + T 1 n - 2 * y n + 2 * e +
      (e + 1) * y n / 2 - e * D n < (1 / 2 - Y) * n := by
    have hlim : Tendsto (fun n => ((T 0 n : ℝ) + T 1 n - 2 * y n + 2 * e + (e + 1) * y n / 2 -
        e * D n) / n) U (𝓝 (u + v - 2 * Y + 2 * e * 0 + (e + 1) / 2 * Y - e * (Y / 2 + δ))) := by
      refine (((((hT0.add hT1).sub (hy.tendsto.const_mul 2)).add
        (h1n.const_mul (2 * (e : ℝ)))).add (hy.tendsto.const_mul (((e : ℝ) + 1) / 2))).sub
          (hDsum.const_mul (e : ℝ))).congr' ?_
      filter_upwards [hl (eventually_gt_atTop 0)] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hlt : u + v - 2 * Y + 2 * e * 0 + (e + 1) / 2 * Y - e * (Y / 2 + δ) < 1 / 2 - Y := by
      have : (0 : ℝ) < e * δ := by positivity
      linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), hl (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rwa [div_lt_iff₀ hn'] at h
  have hfill : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ z : ℕ, (z : ZMod e) ∈ A₀ + A₁ →
      (1 / 2 - Y) * n + (fun _ : ℕ => (0 : ℝ)) n ≤ z → z ∈ S n := by
    filter_upwards [hfacts, hD2, hheight] with n hn hDn hhn z hz hzh
    obtain ⟨-, hy0, hyS, -, hdvd, -, -, -, -, -, hA₀n, hA₁n⟩ := hn
    obtain ⟨α, hα, β, hβ, hαβ⟩ := Finset.mem_add.mp hz
    obtain ⟨w₀, hw₀⟩ := exists_windowStart he0 (T 0 n) (y n) α
    obtain ⟨w₁, hw₁⟩ := exists_windowStart he0 (T 1 n) (y n) β
    -- Each chosen fiber has at most the holes of all the labels of its slot.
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
      rw [← h2mR]
      ring
    have hAy : (e : ℝ) * ((A₀.card : ℝ) * ((y n / e : ℕ) : ℝ) + A₁.card * ((y n / e : ℕ) : ℝ)) =
        (e + 1) * y n / 2 := by
      rw [show (e : ℝ) * ((A₀.card : ℝ) * ((y n / e : ℕ) : ℝ) + A₁.card * ((y n / e : ℕ) : ℝ)) =
        ((A₀.card : ℝ) + A₁.card) * (e * ((y n / e : ℕ) : ℝ)) by ring, hφ, ← h2mR]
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
  refine ⟨e, b, A₀ + A₁, fun _ => 0, heodd, (le_div_iff₀ (by positivity)).mpr heδ, hb0, h0C,
    hCcard, hbC, (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => by simp, hb, hfill⟩

/-- Normalized limits add. -/
theorem tendsto_add_div {l : Filter ℕ} {f g : ℕ → ℝ} {x y : ℝ}
    (hf : Tendsto (fun n => f n / n) l (𝓝 x)) (hg : Tendsto (fun n => g n / n) l (𝓝 y)) :
    Tendsto (fun n => (f n + g n) / n) l (𝓝 (x + y)) :=
  (hf.add hg).congr fun _ => (add_div _ _ _).symm

/-- Normalized limits subtract. -/
theorem tendsto_sub_div {l : Filter ℕ} {f g : ℕ → ℝ} {x y : ℝ}
    (hf : Tendsto (fun n => f n / n) l (𝓝 x)) (hg : Tendsto (fun n => g n / n) l (𝓝 y)) :
    Tendsto (fun n => (f n - g n) / n) l (𝓝 (x - y)) :=
  (hf.sub hg).congr fun _ => (sub_div _ _ _).symm

/-- The normalized limit of a maximum is the maximum of the normalized limits. -/
theorem tendsto_max_div {l : Filter ℕ} {f g : ℕ → ℝ} {x y : ℝ}
    (hf : Tendsto (fun n => f n / n) l (𝓝 x)) (hg : Tendsto (fun n => g n / n) l (𝓝 y)) :
    Tendsto (fun n => max (f n) (g n) / n) l (𝓝 (max x y)) :=
  (hf.max hg).congr fun n => max_div_div_right (Nat.cast_nonneg n) _ _

/-- Normalized limits scale. -/
theorem tendsto_mul_div {l : Filter ℕ} {f : ℕ → ℝ} {x : ℝ} (c : ℝ)
    (hf : Tendsto (fun n => f n / n) l (𝓝 x)) :
    Tendsto (fun n => c * f n / n) l (𝓝 (c * x)) :=
  (hf.const_mul c).congr fun _ => (mul_div_assoc _ _ _).symm

/-- A bound that holds eventually passes to normalized limits. -/
theorem le_of_eventually_le_div {l : Filter ℕ} [l.NeBot] {f g : ℕ → ℝ} {x y : ℝ}
    (hf : Tendsto (fun n => f n / n) l (𝓝 x)) (hg : Tendsto (fun n => g n / n) l (𝓝 y))
    (h : ∀ᶠ n in l, f n ≤ g n) : x ≤ y :=
  le_of_tendsto_of_tendsto hf hg (h.mono fun n hn => div_le_div_of_nonneg_right hn n.cast_nonneg)

/-- **Empty labels and rows.** -/
theorem pairCapRows : PairCapRows := by
  intro U S P a s C₀ e b C θ μ hP he hs hsC hC₀ has h0C hθ hb htail hμ
  have hl := hP.le_atTop
  have hE : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop hs.le).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hconst (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hl
  have hlin (c : ℝ) : Tendsto (fun n : ℕ => c * (n : ℝ) / n) U (𝓝 c) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  -- Labels of positive mass are eventually present.
  have hpresent (r : ZMod e) (hr : 0 < μ r) :
      ∀ᶠ n : ℕ in (U : Filter ℕ), (labelMembers (S n) ⌊s * n⌋₊ e r).Nonempty := by
    filter_upwards [(hμ r).eventually (lt_mem_nhds hr)] with n hn
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  have hwords {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ≠ 0 ∧ 0 < μ (w i)) :
      ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ i, (labelMembers (S n) ⌊s * n⌋₊ e (w i)).Nonempty := by
    rw [eventually_all]
    exact fun i => hpresent (w i) (hw i).2
  have hsumlim {k : ℕ} (w : Fin k → ZMod e) : Tendsto (fun n => (∑ i, (e : ℝ) *
      (labelMembers (S n) ⌊s * n⌋₊ e (w i)).card) / n) U (𝓝 (∑ i, μ (w i))) :=
    (tendsto_finsetSum _ fun i _ => hμ (w i)).congr fun n => (Finset.sum_div _ _ _).symm
  -- A member `z ≤ n` whose complement has a label of `C` lies above `n - C₀ n - θ n`.
  have hcompl : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ z ∈ S n, z ≤ n → (n : ZMod e) - z ∈ C →
      (n : ℝ) - C₀ * n - θ n < z := by
    filter_upwards [hP.omits, htail] with n hn ht z hz hzn hc
    by_contra hlt
    push Not at hlt
    apply hn
    have hmem : n - z ∈ S n := ht (n - z) (by rw [Nat.cast_sub hzn]; exact hc)
      (by rw [Nat.cast_sub hzn]; linarith)
    have := (S n).add_mem hz hmem
    rwa [Nat.add_sub_cancel' hzn] at this
  refine ⟨fun c hc => ?_, fun r => ?_, fun k w hk hw hwC => ?_, fun k w hk hw hwb => ?_,
    fun k w hk hw hwb hwC => ?_⟩
  · -- The labels `b - C`: a member `z ≤ s n` would have its complement in the tail of `C`.
    have hempty : ∀ᶠ n : ℕ in (U : Filter ℕ), labelMembers (S n) ⌊s * n⌋₊ e (b - c) = ∅ := by
      filter_upwards [hcompl, hb, hθ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 - s - C₀ by
        linarith)), hl (eventually_gt_atTop 0)] with n hcn hbn hθn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [div_lt_iff₀ hn'] at hθn
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨-, hzE⟩ := (mem_labelMembers.mp hz).1
      obtain ⟨hzS, hzr⟩ := (mem_labelMembers.mp hz).2
      have hzs : (z : ℝ) ≤ s * n := (Nat.cast_le.mpr hzE).trans (Nat.floor_le (by positivity))
      have hzn : z ≤ n := by
        have : (z : ℝ) ≤ n := hzs.trans (by nlinarith)
        exact_mod_cast this
      have := hcn z hzS hzn (by rw [hbn, hzr, sub_sub_cancel]; exact hc)
      linarith
    exact tendsto_nhds_unique (hμ (b - c))
      (tendsto_const_nhds.congr' (hempty.mono fun n hn => by simp [hn]))
  · -- (P) The members of label `r` lie in `[x_n, s n]`.
    have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ), (e : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ e r).card ≤
        max 0 ((⌊s * n⌋₊ : ℝ) - leastPositive (S n) + e) := by
      refine Eventually.of_forall fun n => ?_
      have := mul_card_le_of_modEq (F := labelMembers (S n) ⌊s * n⌋₊ e r)
        (A := leastPositive (S n)) (B := ⌊s * n⌋₊)
        (fun z hz => by
          obtain ⟨⟨h1, hzE⟩, hzS, -⟩ := mem_labelMembers.mp hz
          have : leastPositive (S n) ≤ z := Nat.sInf_le ⟨h1, hzS⟩
          exact ⟨by exact_mod_cast this, by exact_mod_cast hzE⟩)
        fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
          ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hz').2.2.symm)
      exact_mod_cast this
    have := le_of_eventually_le_div (hμ r)
      (tendsto_max_div (hconst 0) (tendsto_add_div (tendsto_sub_div hE hP.scale) (hconst e)))
      hbound
    rw [add_zero, max_eq_right (by linarith)] at this
    exact this
  · -- (ii) The sums of members of the word lie above `n - C₀ n`, in one class of `[., k s n]`.
    have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ), ∑ i, (e : ℝ) *
        (labelMembers (S n) ⌊s * n⌋₊ e (w i)).card ≤
        k * ⌊s * n⌋₊ + max (-(n : ℝ)) (C₀ * n + θ n - n) + k * e := by
      filter_upwards [hwords w hw, hcompl, hb] with n hpr hcn hbn
      classical
      have hgrow := sumsetGrowth k (fun i => labelMembers (S n) ⌊s * n⌋₊ e (w i)) hk hpr
      have hne := OpenMathAgents.sumFinset_nonempty _ hpr
      set F := sumFinset (fun i => labelMembers (S n) ⌊s * n⌋₊ e (w i)) with hF
      have hsig (z : ℕ) (hz : z ∈ F) :
          z ∈ S n ∧ z ≤ k * ⌊s * n⌋₊ ∧ (z : ZMod e) = ∑ i, w i := by
        obtain ⟨f, hf, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff _ z).mp hz
        have hmem (i : Fin k) := mem_labelMembers.mp (hf i)
        refine ⟨(S n).sum_mem fun i _ => (hmem i).2.1, ?_, ?_⟩
        · calc ∑ i, f i ≤ ∑ _i : Fin k, ⌊s * n⌋₊ := Finset.sum_le_sum fun i _ => (hmem i).1.2
            _ = k * ⌊s * n⌋₊ := by simp
        · rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun i _ => (hmem i).2.2
      obtain ⟨hmS, hmE, hmlab⟩ := hsig _ (F.min'_mem hne)
      have hcard := mul_card_le_of_modEq (F := F) (A := F.min' hne) (B := k * ⌊s * n⌋₊)
        (fun z hz => ⟨by exact_mod_cast F.min'_le z hz, by exact_mod_cast (hsig z hz).2.1⟩)
        fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
          ((hsig z hz).2.2.trans (hsig z' hz').2.2.symm)
      have hcardR : (e : ℝ) * F.card ≤ max 0 ((k : ℝ) * ⌊s * n⌋₊ - F.min' hne + e) := by
        exact_mod_cast hcard
      have hmER : (F.min' hne : ℝ) ≤ k * ⌊s * n⌋₊ := by exact_mod_cast hmE
      rw [max_eq_right (by positivity)] at hcardR
      -- The least sum is at least `min(n, n - C₀ n - θ n)`.
      have hmlow : -(F.min' hne : ℝ) ≤ max (-(n : ℝ)) (C₀ * n + θ n - n) := by
        rcases le_or_gt (F.min' hne) n with hmn | hmn
        · have := hcn _ hmS hmn (by rw [hbn, hmlab]; exact hwC)
          exact le_max_of_le_right (by linarith)
        · have : (n : ℝ) < F.min' hne := by exact_mod_cast hmn
          exact le_max_of_le_left (by linarith)
      have hgrowR : ∑ i, ((labelMembers (S n) ⌊s * n⌋₊ e (w i)).card : ℝ) + 1 ≤ F.card + k := by
        have : ∑ i, (labelMembers (S n) ⌊s * n⌋₊ e (w i)).card + 1 ≤ F.card + k := by omega
        exact_mod_cast this
      have he' : (0 : ℝ) ≤ e := by positivity
      have := mul_le_mul_of_nonneg_left hgrowR he'
      rw [← Finset.mul_sum]
      linarith
    have := le_of_eventually_le_div (hsumlim w)
      (tendsto_add_div (tendsto_add_div (tendsto_mul_div (k : ℝ) hE)
        (tendsto_max_div ((hlin (-1)).congr fun n => by ring)
          (tendsto_sub_div (tendsto_add_div (hlin C₀) hθ) hone))) (hconst _)) hbound
    have hmax : max (-1) (C₀ + 0 - 1) ≤ C₀ - 1 := max_le (by linarith) (by linarith)
    linarith
  · -- (iii) The receiver inequality with the zero label as receiver, split at `0`.
    have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ),
        (e : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ e 0).card + ∑ i, (e : ℝ) *
          (labelMembers (S n) ⌊s * n⌋₊ e (w i)).card ≤
        max (⌊s * n⌋₊ : ℝ) (max (C₀ * n + θ n) 0 + 1) + max 0 ((k : ℝ) * ⌊s * n⌋₊ - n) + k * e := by
      filter_upwards [hwords w hw, hP.omits, hb, htail] with n hpr hnS hbn htailn
      set K := max ⌊s * n⌋₊ ⌈C₀ * n + θ n⌉₊ with hKdef
      have key := receiverSplit (S n) n ⌊s * n⌋₊ e K k
        (Fin.cons (0 : ZMod e) w : Fin (k + 1) → ZMod e) hk hnS
        (by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add, hwb, hbn])
        (fun i => by simp only [Fin.cons_succ]; exact hpr i) (le_max_left _ _)
        (fun z hKz hzτ hzr => htailn z (by rw [hzr, Fin.cons_zero]; exact h0C) (by
          have h₁ := Nat.le_ceil (C₀ * n + θ n)
          have h₂ : (⌈C₀ * n + θ n⌉₊ : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
          have h₃ : (K : ℝ) < z := by exact_mod_cast hKz
          linarith))
        0 (Nat.zero_le _) (by rw [Fin.cons_zero, Nat.cast_zero]) fun _ _ => Nat.zero_le _
      rw [Fin.sum_univ_succ] at key
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_zero, sub_zero, add_zero] at key
      have keyR : (e : ℝ) * ((labelMembers (S n) ⌊s * n⌋₊ e 0).card +
          ∑ i, ((labelMembers (S n) ⌊s * n⌋₊ e (w i)).card : ℝ)) ≤
          K + max 0 ((k : ℝ) * ⌊s * n⌋₊ - n) + k * e := by
        exact_mod_cast key
      -- `K` is at most `max(s n, max(C₀ n + θ n, 0) + 1)`.
      have hK : (K : ℝ) ≤ max (⌊s * n⌋₊ : ℝ) (max (C₀ * n + θ n) 0 + 1) := by
        rw [hKdef, Nat.cast_max]
        refine max_le_max le_rfl ?_
        rcases le_total (C₀ * n + θ n) 0 with hc | hc
        · rw [Nat.ceil_eq_zero.mpr hc, Nat.cast_zero]
          linarith [le_max_right (C₀ * n + θ n) 0]
        · linarith [Nat.ceil_lt_add_one hc, le_max_left (C₀ * n + θ n) 0]
      rw [← Finset.mul_sum]
      linarith
    have := le_of_eventually_le_div (tendsto_add_div (hμ 0) (hsumlim w))
      (tendsto_add_div (tendsto_add_div
        (tendsto_max_div hE (tendsto_add_div (tendsto_max_div (tendsto_add_div (hlin C₀) hθ)
          (hconst 0)) (hconst 1)))
        (tendsto_max_div (hconst 0) (tendsto_sub_div (tendsto_mul_div (k : ℝ) hE) hone)))
        (hconst _)) hbound
    simp only [add_zero] at this
    have m₁ : max s (max C₀ 0) ≤ s + max 0 (C₀ - s) := by
      refine max_le (by linarith [le_max_left 0 (C₀ - s)]) (max_le ?_ ?_)
      · linarith [le_max_right 0 (C₀ - s)]
      · linarith [le_max_left 0 (C₀ - s)]
    linarith
  · -- (iv) The receiver inequality with a label of `C` as receiver.
    obtain ⟨i₀, hi₀⟩ := hwC
    set σ := Equiv.swap (⟨0, by omega⟩ : Fin k) i₀ with hσ
    calc ∑ i, μ (w i) = ∑ i, μ ((w ∘ σ) i) := (Equiv.sum_comp σ fun i => μ (w i)).symm
      _ ≤ _ := receiverLimit U S P a (fun n => n) 1 e k (w ∘ σ) hk (fun n => ⌊s * n⌋₊) s C₀ μ θ
        hP hP.omits hone he (by
          filter_upwards [hb] with n hbn
          rw [hbn, ← hwb]
          exact Equiv.sum_comp σ w) hE hs hμ (fun i => (hw (σ i)).2) hθ (by
          filter_upwards [htail] with n ht z hz _ hzr
          refine ht z ?_ hz.le
          rw [hzr, Function.comp_apply, hσ, Equiv.swap_apply_left]
          exact hi₀)

/-- **Rank inequality with a general threshold and tail height.** Let the labels of `C ∋ 0` have
full tails from `C₀ n + o(n)` with `C₀ ≥ 0`, and let members of the distinct nonzero labels
`r 1, …, r ν` have normalized limits `lam`, nondecreasing in the rank. Suppose every divisor
`d > 1` of `e` that eventually does not divide `n` has `d ≤ |C mod d| + H d`. Then ranks
`j₁, …, j_k` with `∑ ⌊j_i d / e⌋ ≥ H d` for every such `d` have `∑ lam j_i ≥ 1 - C₀`. The pair
cap takes `H e = (e + 1)/2` and `H d = (d - 1)/2` otherwise (`pairCapRank`); a tail system whose
proper quotients have at least `(d + 3)/2` labels can take `H d = (d - 3)/2`. -/
theorem rankClaim (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a C₀ : ℝ) (e : ℕ)
    (b : ZMod e) (C : Finset (ZMod e)) (θ : ℕ → ℝ) (ν : ℕ) (r : ℕ → ZMod e) (lam : ℕ → ℝ)
    (H : ℕ → ℕ) (hP : StandingProfile U S P a) (he : 0 < e) (hC₀ : 0 ≤ C₀)
    (h0C : (0 : ZMod e) ∈ C) (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → C₀ * n + θ n ≤ z → z ∈ S n)
    (hgrowth : ∀ d : ℕ, 1 < d → d ∣ e → (∀ᶠ n in U, ¬ d ∣ n) →
      d ≤ (C.image (ZMod.cast : ZMod e → ZMod d)).card + H d)
    (hr : ∀ j, 1 ≤ j → j ≤ ν → r j ≠ 0 ∧ ∃ m : ℕ → ℕ,
      (∀ᶠ n in U, m n ∈ S n ∧ (m n : ZMod e) = r j) ∧
        Tendsto (fun n => (m n : ℝ) / n) U (𝓝 (lam j)))
    (hord : ∀ j j', 1 ≤ j → j < j' → j' ≤ ν → r j ≠ r j' ∧ lam j ≤ lam j')
    (k : ℕ) (js : Fin k → ℕ) (hjs : ∀ i, 1 ≤ js i ∧ js i ≤ ν)
    (hdiv : ∀ d : ℕ, 1 < d → d ∣ e → (∀ᶠ n in U, ¬ d ∣ n) → H d ≤ ∑ i, js i * d / e) :
    1 - C₀ ≤ ∑ i, lam (js i) := by
  classical
  have : NeZero e := ⟨he.ne'⟩
  have hl := hP.le_atTop
  -- The sets `A_j = {0, r_1, …, r_j}` have `j + 1` labels.
  obtain ⟨Aj, hAj⟩ : ∃ Aj : ℕ → Finset (ZMod e), ∀ j, Aj j = insert 0 ((Finset.Icc 1 j).image r) :=
    ⟨_, fun _ => rfl⟩
  have hAjcard (j : ℕ) (hj : j ≤ ν) : (Aj j).card = j + 1 := by
    have h0 : (0 : ZMod e) ∉ (Finset.Icc 1 j).image r := fun h0 => by
      obtain ⟨l, hl, hl0⟩ := Finset.mem_image.mp h0
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
      exact (hr l h1 (h2.trans hj)).1 hl0
    have hinj : Set.InjOn r (Finset.Icc 1 j : Set ℕ) := fun l hl l' hl' h => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hl)
      obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hl')
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact (hord l l' h1 h' (h2'.trans hj)).1 h
      · exact (hord l' l h1' h' (h2.trans hj)).1 h.symm
    rw [hAj, Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn hinj, Nat.card_Icc,
      Nat.add_sub_cancel]
  -- The word `C, A_{j_1}, …, A_{j_k}`.
  obtain ⟨A, hA0, hAs⟩ : ∃ A : Fin (k + 1) → Finset (ZMod e), A 0 = C ∧ ∀ i, A i.succ = Aj (js i) :=
    ⟨Fin.cons C (fun i => Aj (js i)), Fin.cons_zero _ _, fun i => Fin.cons_succ _ _ i⟩
  have h0mem (i : Fin (k + 1)) : (0 : ZMod e) ∈ A i := by
    cases i using Fin.cases with
    | zero => rw [hA0]; exact h0C
    | succ i => rw [hAs, hAj]; exact Finset.mem_insert_self _ _
  -- Step (a): the target label lies in the sum of the word.
  have hbmem : b ∈ sumFinset A := by
    by_contra hbA
    obtain ⟨d, hdvd, hd, hiff, -, -, hrank, hDA⟩ :=
      kneserZModQuotient e (k + 1) A (by omega) fun i => ⟨0, h0mem i⟩
    have h0sum : (0 : ZMod e) ∈ sumFinset A :=
      (OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨0, h0mem, by simp⟩
    -- A target divisible by `d` would put `b` in the sum, as `0` is there.
    have hndvd (n : ℕ) (hn : (n : ZMod e) = b) : ¬ d ∣ n := by
      intro hdn
      have hcast : (b.cast : ZMod d) = ((0 : ZMod e).cast : ZMod d) := by
        rw [← hn, ZMod.cast_natCast hdvd, ZMod.cast_zero, ZMod.natCast_eq_zero_iff]
        exact hdn
      exact hbA (by rw [hiff, hcast, ← hiff]; exact h0sum)
    obtain ⟨n₀, hn₀⟩ := hb.exists
    have hd1 : 1 < d := by
      by_contra h
      have hd1 : d = 1 := by omega
      exact hndvd n₀ hn₀ (hd1 ▸ one_dvd n₀)
    have hnd : ∀ᶠ n : ℕ in (U : Filter ℕ), ¬ d ∣ n := hb.mono fun n hn => hndvd n hn
    have hH := hdiv d hd1 hdvd hnd
    have hC := hgrowth d hd1 hdvd hnd
    have hrk := hrank b hbA
    rw [Fin.sum_univ_succ, hA0] at hrk
    simp only [hAs] at hrk
    -- Each `A_j` has at least `1 + ⌊j d / e⌋` labels modulo `d`.
    have hAj' (i : Fin k) :
        js i * d / e + 1 ≤ ((Aj (js i)).image (ZMod.cast : ZMod e → ZMod d)).card := by
      have h₁ := hDA i.succ
      rw [hAs, hAjcard _ (hjs i).2] at h₁
      refine Nat.lt_of_mul_lt_mul_right (a := e) ?_
      calc js i * d / e * e ≤ js i * d := Nat.div_mul_le_self _ _
        _ < (js i + 1) * d := by rw [add_mul, one_mul]; omega
        _ ≤ _ := h₁
    have hsum : ∑ i, (js i * d / e + 1) ≤
        ∑ i, ((Aj (js i)).image (ZMod.cast : ZMod e → ZMod d)).card :=
      Finset.sum_le_sum fun i _ => hAj' i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum
    omega
  -- Step (b): realize the sum by members and compare with the tail of `C`.
  obtain ⟨f, hf, hfsum⟩ := (OpenMathAgents.mem_sumFinset_iff A b).mp hbmem
  rw [Fin.sum_univ_succ] at hfsum
  have hf0 : f 0 ∈ C := hA0 ▸ hf 0
  have hsel (i : Fin k) : ∃ (g : ℕ → ℕ) (ℓ : ℝ),
      (∀ᶠ n : ℕ in (U : Filter ℕ), g n ∈ S n ∧ (g n : ZMod e) = f i.succ) ∧
      Tendsto (fun n => (g n : ℝ) / n) U (𝓝 ℓ) ∧ ℓ ≤ lam (js i) := by
    have hfi : f i.succ ∈ Aj (js i) := hAs i ▸ hf i.succ
    rw [hAj] at hfi
    rcases Finset.mem_insert.mp hfi with h0 | hfi
    · refine ⟨fun _ => 0, 0, Eventually.of_forall fun n => ⟨(S n).zero_mem, by simp [h0]⟩,
        by simp, ?_⟩
      obtain ⟨-, m, -, hmlim⟩ := hr (js i) (hjs i).1 (hjs i).2
      exact ge_of_tendsto hmlim (Eventually.of_forall fun n => by positivity)
    · obtain ⟨l, hl, hlr⟩ := Finset.mem_image.mp hfi
      obtain ⟨hl1, hlj⟩ := Finset.mem_Icc.mp hl
      obtain ⟨-, m, hm, hmlim⟩ := hr l hl1 (hlj.trans (hjs i).2)
      refine ⟨m, lam l, hm.mono fun n hn => ⟨hn.1, hn.2.trans hlr⟩, hmlim, ?_⟩
      rcases hlj.lt_or_eq with h | h
      · exact (hord l (js i) hl1 h (hjs i).2).2
      · rw [h]
  choose g ℓ hg hglim hgle using hsel
  by_contra hlt
  push Not at hlt
  have hM : Tendsto (fun n => (∑ i, (g i n : ℝ)) / n) U (𝓝 (∑ i, ℓ i)) :=
    (tendsto_finsetSum _ fun i _ => hglim i).congr fun n => (Finset.sum_div _ _ _).symm
  have hL : ∑ i, ℓ i < 1 - C₀ := lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hgle i) hlt
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ ∑ i, ℓ i < 1 - C₀ - η :=
    ⟨(1 - C₀ - ∑ i, ℓ i) / 2, by linarith, by linarith⟩
  -- Eventually the sum `M` of the members has `n - M` in the tail of `f 0 ∈ C`.
  have hfalse : ∀ᶠ n : ℕ in (U : Filter ℕ), False := by
    filter_upwards [eventually_all.mpr hg, hM.eventually (gt_mem_nhds hη),
      hθ.eventually (gt_mem_nhds hη0), hl (eventually_gt_atTop 0), hP.omits, hb, htail]
      with n hgn hMn hθn hn0 hnS hbn htailn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn'] at hMn hθn
    have hMS : ∑ i, g i n ∈ S n := (S n).sum_mem fun i _ => (hgn i).1
    have hMR : ((∑ i, g i n : ℕ) : ℝ) = ∑ i, (g i n : ℝ) := by push_cast; rfl
    have hMn' : ∑ i, g i n ≤ n := by
      have h₁ := mul_le_mul_of_nonneg_right (show 1 - C₀ - η ≤ 1 by linarith) hn'.le
      have : ((∑ i, g i n : ℕ) : ℝ) ≤ n := by rw [hMR]; linarith
      exact_mod_cast this
    apply hnS
    have hcompl := htailn (n - ∑ i, g i n)
      (by
        rw [Nat.cast_sub hMn', hbn, ← hfsum, Nat.cast_sum,
          Finset.sum_congr rfl fun i _ => (hgn i).2, add_sub_cancel_right]
        exact hf0)
      (by rw [Nat.cast_sub hMn', hMR]; linarith)
    have := (S n).add_mem hMS hcompl
    rwa [Nat.add_sub_cancel' hMn'] at this
  obtain ⟨_, h⟩ := hfalse.exists
  exact h

/-- **The rank inequality.** -/
theorem pairCapRank : PairCapRank := by
  intro U S P a s e b C θ ν r lam hP he _ h0C hCcard hθ hb htail hr hord k js hjs hdiv
  have hl := hP.le_atTop
  -- The scale is at most `1/2`: otherwise the tail of label `0` starts at `o(n)`.
  have ha : a ≤ 1 / 2 := by
    by_contra h
    push Not at h
    have hlow : ∀ᶠ n : ℕ in (U : Filter ℕ), (leastPositive (S n) : ℝ) ≤ e * (|θ n| + 1) := by
      filter_upwards [htail] with n htailn
      have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he.pos
      have hfl := Nat.lt_floor_add_one |θ n|
      have hz : e * (⌊|θ n|⌋₊ + 1) ∈ S n := htailn _
        (by push_cast; rw [ZMod.natCast_self, zero_mul]; exact h0C) (by
          push_cast
          have h₁ := mul_le_mul_of_nonneg_right he1 (by positivity : (0 : ℝ) ≤ ⌊|θ n|⌋₊ + 1)
          have h₂ : (1 / 2 - a) * n ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n)
          linarith [le_abs_self (θ n)])
      have h₁ : leastPositive (S n) ≤ e * (⌊|θ n|⌋₊ + 1) :=
        Nat.sInf_le ⟨Nat.mul_pos he.pos (Nat.succ_pos _), hz⟩
      have h₂ : ((e * (⌊|θ n|⌋₊ + 1) : ℕ) : ℝ) ≤ e * (|θ n| + 1) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le (abs_nonneg (θ n))])
          (by positivity)
      exact (Nat.cast_le.mpr h₁).trans h₂
    have habs : Tendsto (fun n => |θ n| / n) U (𝓝 0) := by
      have := hθ.abs
      rw [abs_zero] at this
      exact this.congr fun n => by rw [abs_div, Nat.abs_cast]
    have := le_of_eventually_le_div hP.scale (tendsto_mul_div (e : ℝ) (tendsto_add_div habs
      ((tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hl))) hlow
    simp only [add_zero, mul_zero] at this
    linarith
  -- Each proper quotient keeps at least `(d + 1)/2` labels of `C`, and `ZMod e` keeps `(e - 1)/2`.
  have hgrowth (d : ℕ) (hd1 : 1 < d) (hdvd : d ∣ e) (_ : ∀ᶠ n in (U : Filter ℕ), ¬ d ∣ n) :
      d ≤ (C.image (ZMod.cast : ZMod e → ZMod d)).card +
        if d = e then (e + 1) / 2 else (d - 1) / 2 := by
    have : NeZero e := ⟨he.pos.ne'⟩
    have : NeZero d := ⟨by omega⟩
    have hfib := card_mul_card_le_card_image_mul (ZMod.castHom hdvd (ZMod d)).toAddMonoidHom
      (ZMod.castHom_surjective hdvd) C
    simp only [ZMod.card] at hfib
    change C.card * d ≤ (C.image (ZMod.cast : ZMod e → ZMod d)).card * e at hfib
    by_cases hde : d = e
    · rw [ite_eq_left hde]
      have hfib' : C.card * e ≤ (C.image (ZMod.cast : ZMod e → ZMod d)).card * e :=
        calc C.card * e = C.card * d := by rw [hde]
          _ ≤ _ := hfib
      have := Nat.le_of_mul_le_mul_right hfib' he.pos
      omega
    · rw [ite_eq_right hde]
      have hdlt : d < e := lt_of_le_of_ne (Nat.le_of_dvd he.pos hdvd) hde
      obtain ⟨t, ht⟩ := Odd.of_dvd_nat he hdvd
      have hCπ : d + 1 ≤ 2 * (C.image (ZMod.cast : ZMod e → ZMod d)).card := by
        by_contra h
        have h₁ := Nat.mul_le_mul_right e
          (show 2 * (C.image (ZMod.cast : ZMod e → ZMod d)).card + 1 ≤ d by omega)
        have h₂ : d * e = 2 * (C.card * d) + d :=
          calc d * e = d * (2 * C.card + 1) := by rw [hCcard]
            _ = 2 * (C.card * d) + d := by ring
        nlinarith
      omega
  have := rankClaim U S P a (1 / 2 - a) e b C θ ν r lam
    (fun d => if d = e then (e + 1) / 2 else (d - 1) / 2) hP he.pos (by linarith) h0C hθ hb
    htail hgrowth
    (fun j hj hjν => ⟨(hr j hj hjν).1, (hr j hj hjν).2.imp fun m hm =>
      ⟨hm.1.mono fun n hn => (mem_labelMembers.mp hn).2, hm.2⟩⟩)
    hord k js hjs hdiv
  linarith

end Erdos361.Shared
