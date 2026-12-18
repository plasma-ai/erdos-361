module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Anchor A1 with two windows: the mixed projection

On `6/55 ≤ a ≤ 153/1100` the prefix through `c n`, `c = 67/220`, meets two windows of width
`x_n`, of masses `z_0 = Z_a(c)` and `z_1 = Z_a(c - a) = P(c - a)`. The word
`(R_0, R_0, R_0, R_1)` of their residue sets misses the target since `4c - a ≤ 1 + a`. Its
stabilizer quotient has index `e`, labels `C ⊇ D ∋ 0` and Kneser's bound `3|C| + |D| ≤ e + 2`.
Either the index is unbounded, or it is eventually constant with fixed labels; the capacities
`e z_0 ≤ a|C|` and `e z_1 ≤ a|D|` then give `3 z_0 + z_1 ≤ a` whenever `3|C| + |D| ≤ e`.
Otherwise the label count gives `e P(c) ≤ a|C| + (c - 2a)|D|`, which is below `μ e` except at
`(e, |C|, |D|) = (8, 3, 1)` and `(9, 3, 2)`. Those two cases improve the count of a label: at
order eight by reflecting the doubles of a label about the target, at order nine since a label
`r` with `2r` outside `C` has no members below `c n / 2`. -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)
open scoped Pointwise

namespace Erdos361.A1

open Shared

/-- The four-slot word `A 0, A 0, A 0, A 3` modulo `m` missing a target `n`. With `e` the index
of the stabilizer of its sum, the label of `n` misses the sum of the labels, Kneser gives
`3|A 0'| + |A 3'| ≤ e + 2`, and each slot has at most `|labels| m / e` residues. -/
theorem exists_mixedIndex (m n : ℕ) (A : Fin 4 → Finset (ZMod m)) :
    ∃ e : ℕ, 0 < m → (∀ i, (A i).Nonempty) → A 1 = A 0 → A 2 = A 0 →
      (n : ZMod m) ∉ sumFinset A →
      e ∣ m ∧ 0 < e ∧
      (n : ZMod e) ∉ (A 0).image (ZMod.cast : ZMod m → ZMod e) +
          (A 0).image (ZMod.cast : ZMod m → ZMod e) +
        ((A 0).image (ZMod.cast : ZMod m → ZMod e) + (A 3).image (ZMod.cast : ZMod m → ZMod e)) ∧
      3 * ((A 0).image (ZMod.cast : ZMod m → ZMod e)).card +
          ((A 3).image (ZMod.cast : ZMod m → ZMod e)).card ≤ e + 2 ∧
      ∀ i, (A i).card * e ≤ ((A i).image (ZMod.cast : ZMod m → ZMod e)).card * m := by
  by_cases hc : 0 < m ∧ ∀ i, (A i).Nonempty
  swap
  · exact ⟨0, fun hm hA => absurd ⟨hm, hA⟩ hc⟩
  have : NeZero m := ⟨hc.1.ne'⟩
  obtain ⟨e, hdvd, he, hiff, -, -, hlast, hDA⟩ := kneserZModQuotient m 4 A (by norm_num) hc.2
  refine ⟨e, fun _ _ h1 h2 hn => ⟨hdvd, he, fun h => hn ?_, ?_, hDA⟩⟩
  · rw [hiff, ZMod.cast_natCast hdvd, sumFinset_four, h1, h2]
    exact h
  · have := hlast _ hn
    rw [Fin.sum_univ_four, h1, h2] at this
    omega

/-- **The mixed projection.** On `6/55 ≤ a`, either `3 z_0 + z_1 ≤ a`, or the stabilizer
quotient of the word `(R_0, R_0, R_0, R_1)` has a fixed index `e` with labels `C ⊇ D ∋ 0` and
target label `b ∉ 3C + D`, Kneser's bound `3|C| + |D| ≤ e + 2`, the capacities `e z_0 ≤ a|C|`,
`e z_1 ≤ a|D|`, and cutoffs `T₀ n ~ c n`, `T₁ n ~ (c - a) n` below which every member of `S_n`
has its label in `C`, respectively `D`. -/
theorem mixed_projection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 6 / 55 ≤ a) (ha' : a ≤ 67 / 220) :
    3 * windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) ≤ a ∨
    ∃ (e : ℕ) (b : ZMod e) (C D : Finset (ZMod e)) (T₀ T₁ : ℕ → ℕ), 0 < e ∧
      b ∉ (C + C) + (C + D) ∧ D ⊆ C ∧ (0 : ZMod e) ∈ D ∧ 3 * C.card + D.card ≤ e + 2 ∧
      e * windowMass P a (67 / 220) ≤ C.card * a ∧
      e * windowMass P a (67 / 220 - a) ≤ D.card * a ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      Tendsto (fun n => (T₀ n : ℝ) / n) U (𝓝 (67 / 220)) ∧
      Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 (67 / 220 - a)) ∧
      (∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T₀ n → (z : ZMod e) ∈ C) ∧
      (∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T₁ n → (z : ZMod e) ∈ D) := by
  classical
  have hl := hP.le_atTop
  have ha0 : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha0
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set y : ℕ → ℕ := fun n => leastPositive (S n) with hydef
  -- The word `c, c, c, c - a` within the budget `1 + a`.
  obtain ⟨T, -, hTlim, hbudget, hnest, hDlim⟩ := inwardTrim U S P y a (fun n => n) 1 4
    ![67 / 220, 67 / 220, 67 / 220, 67 / 220 - a] hP.toIsProfile hy hone (by linarith)
    (fun i => by fin_cases i <;> simp <;> linarith)
    (by rw [Fin.sum_univ_four]; simp; linarith)
  have hT1 (n : ℕ) : T 1 n = T 0 n := le_antisymm (hnest 1 0 (by simp) n) (hnest 0 1 (by simp) n)
  have hT2 (n : ℕ) : T 2 n = T 0 n := le_antisymm (hnest 2 0 (by simp) n) (hnest 0 2 (by simp) n)
  have hT3 (n : ℕ) : T 3 n ≤ T 0 n := hnest 3 0 (by simp; linarith) n
  have hz₀ : Tendsto (fun n => ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) / n) U
      (𝓝 (windowMass P a (67 / 220))) := hDlim 0
  have hz₁ : Tendsto (fun n => ((rowResidues (S n) (y n) (T 3 n)).card : ℝ) / n) U
      (𝓝 (windowMass P a (67 / 220 - a))) := hDlim 3
  -- The good targets and the index at each.
  have hgood : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ 0 < y n ∧ y n ∈ S n ∧
      (n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) := by
    filter_upwards [hl (eventually_gt_atTop 0), hy.tendsto.eventually (lt_mem_nhds hy.pos),
      hy.mem, hP.omits, hbudget] with n hn hyn hyS hnS hb
    have hy0 : 0 < y n := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    exact ⟨hn, hy0, hyS, wordOmission (S n) n (y n) 4 (fun i => T i n) hnS hyS hy0 hb⟩
  choose E hE using fun n =>
    exists_mixedIndex (y n) n (fun i => rowResidues (S n) (y n) (T i n))
  have hE' (n : ℕ) (hy0 : 0 < y n)
      (hmn : (n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n))) :=
    hE n hy0 (fun i => ⟨0, zero_mem_rowResidues _ _ _⟩) (by simp only [hT1 n])
      (by simp only [hT2 n]) hmn
  -- Per target, `(3|R_0| + |R_1|) E ≤ (E + 2) y`.
  have hineq : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (3 * ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) + (rowResidues (S n) (y n) (T 3 n)).card) *
        E n ≤ (E n + 2) * y n := by
    filter_upwards [hgood] with n hn
    obtain ⟨-, hy0, -, hmn⟩ := hn
    obtain ⟨-, -, -, hK, hDA⟩ := hE' n hy0 hmn
    have h₀ := (Nat.cast_le (α := ℝ)).mpr (hDA 0)
    have h₃ := (Nat.cast_le (α := ℝ)).mpr (hDA 3)
    have hK' := (Nat.cast_le (α := ℝ)).mpr hK
    push_cast at h₀ h₃ hK'
    have := mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg (α := ℝ) (y n))
    nlinarith
  by_cases hbd : ∃ M : ℕ, ∀ᶠ n : ℕ in (U : Filter ℕ), E n ≤ M
  swap
  · -- An unbounded index: `3 z_0 + z_1 ≤ a + 2a/M` for every `M`.
    left
    by_contra hgt
    push Not at hgt
    obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * a / (3 * windowMass P a (67 / 220) +
        windowMass P a (67 / 220 - a) - a) < M := exists_nat_gt _
    have hgap : 0 < 3 * windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) - a := by
      linarith
    have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    have hEM : ∀ᶠ n : ℕ in (U : Filter ℕ), M < E n := by
      have := not_exists.mp hbd M
      rw [← Ultrafilter.eventually_not] at this
      exact this.mono fun n hn => by omega
    have hle := le_of_tendsto_of_tendsto ((hz₀.const_mul 3).add hz₁)
      (hy.tendsto.const_mul (1 + 2 / (M : ℝ))) (by
        filter_upwards [hineq, hEM, hl (eventually_gt_atTop 0)] with n hn hEn hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hE0 : (M : ℝ) < E n := by exact_mod_cast hEn
        have hEpos : (0 : ℝ) < E n := hMpos.trans hE0
        have h₁ : 2 * (y n : ℝ) ≤ 2 * y n * E n / M := by
          rw [le_div_iff₀ hMpos]
          nlinarith [Nat.cast_nonneg (α := ℝ) (y n)]
        have h₂ : ((E n : ℝ) + 2) * y n ≤ (1 + 2 / (M : ℝ)) * y n * E n := by
          rw [show (1 + 2 / (M : ℝ)) * y n * E n = y n * E n + 2 * y n * E n / M by ring]
          linarith
        have h₃ : 3 * ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) +
            (rowResidues (S n) (y n) (T 3 n)).card ≤ (1 + 2 / (M : ℝ)) * y n :=
          le_of_mul_le_mul_right (by linarith) hEpos
        calc 3 * (((rowResidues (S n) (y n) (T 0 n)).card : ℝ) / n) +
              ((rowResidues (S n) (y n) (T 3 n)).card : ℝ) / n
            = (3 * ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) +
              (rowResidues (S n) (y n) (T 3 n)).card) / n := by ring
          _ ≤ (1 + 2 / (M : ℝ)) * y n / n := div_le_div_of_nonneg_right h₃ hn'.le
          _ = (1 + 2 / (M : ℝ)) * ((y n : ℝ) / n) := by ring)
    have h₁ : 2 * a / M < 3 * windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) - a := by
      rw [div_lt_iff₀ hgap] at hM
      rw [div_lt_iff₀ hMpos]
      linarith
    have h₂ : (1 + 2 / (M : ℝ)) * a = a + 2 * a / M := by ring
    linarith
  -- A bounded index is eventually constant, with fixed labels and target label.
  right
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨e, -, hEc⟩ := boundedEventuallyConst U E M hM
  have he0 : 0 < e := by
    obtain ⟨n, hn, hEn⟩ := (hgood.and hEc).exists
    exact hEn ▸ (hE' n hn.2.1 hn.2.2.2).2.1
  have : NeZero e := ⟨he0.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  obtain ⟨r, -, hrc⟩ := boundedEventuallyConst U (fun n => n % e) e
    (Eventually.of_forall fun n => (Nat.mod_lt _ he0).le)
  obtain ⟨b, hbdef⟩ : ∃ b : ZMod e, (r : ZMod e) = b := ⟨_, rfl⟩
  have hb : ∀ᶠ n : ℕ in (U : Filter ℕ), (n : ZMod e) = b := by
    filter_upwards [hrc] with n hrn
    rw [← hbdef, ← ZMod.natCast_mod n e]
    exact congrArg Nat.cast hrn
  obtain ⟨C, hC⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (y n) (T 0 n)).image (ZMod.cast : ZMod (y n) → ZMod e))
  obtain ⟨D, hD⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (y n) (T 3 n)).image (ZMod.cast : ZMod (y n) → ZMod e))
  have hfacts : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ e ∣ y n ∧ (n : ZMod e) = b ∧
      b ∉ (C + C) + (C + D) ∧ 3 * C.card + D.card ≤ e + 2 ∧
      (rowResidues (S n) (y n) (T 0 n)).card * e ≤ C.card * y n ∧
      (rowResidues (S n) (y n) (T 3 n)).card * e ≤ D.card * y n ∧
      (rowResidues (S n) (y n) (T 0 n)).image (ZMod.cast : ZMod (y n) → ZMod e) = C ∧
      (rowResidues (S n) (y n) (T 3 n)).image (ZMod.cast : ZMod (y n) → ZMod e) = D := by
    filter_upwards [hgood, hEc, hb, hC, hD] with n hn hEn hbn hCn hDn
    obtain ⟨hn0, hy0, -, hmn⟩ := hn
    obtain ⟨hdvd, -, hmissK, hK, hDA⟩ := hE' n hy0 hmn
    rw [hEn] at hdvd hmissK hK hDA
    have hD0 := hDA 0
    have hD3 := hDA 3
    simp only [hCn, hDn, hbn] at hmissK hK hD0 hD3
    exact ⟨hn0, hdvd, hbn, hmissK, hK, hD0, hD3, hCn, hDn⟩
  obtain ⟨n₀, hn₀⟩ := hfacts.exists
  obtain ⟨-, -, -, hbC, hK, -, -, hCn₀, hDn₀⟩ := hn₀
  have h0D : (0 : ZMod e) ∈ D := by
    rw [← hDn₀]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hDC : D ⊆ C := by
    rw [← hCn₀, ← hDn₀]
    exact Finset.image_subset_image (rowResidues_mono _ _ (hT3 n₀))
  -- The capacities.
  have hcap (i : Fin 4) (A : Finset (ZMod e)) (hAi : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (rowResidues (S n) (y n) (T i n)).card * e ≤ A.card * y n) :
      e * windowMass P a (![67 / 220, 67 / 220, 67 / 220, 67 / 220 - a] i) ≤ A.card * a := by
    have := le_of_tendsto_of_tendsto (hDlim i)
      ((hy.tendsto.const_mul (A.card : ℝ)).div_const (e : ℝ)) (by
        filter_upwards [hAi, hl (eventually_gt_atTop 0)] with n hn hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        rw [show (A.card : ℝ) * ((y n : ℝ) / n) / e = A.card * y n / e / n by ring]
        refine div_le_div_of_nonneg_right ((le_div_iff₀ he').mpr ?_) hn'.le
        exact_mod_cast hn)
    rw [le_div_iff₀ he'] at this
    linarith
  -- Members below the cutoffs have their labels in `C` and `D`.
  have hmem (i : Fin 4) (A : Finset (ZMod e)) (hA : ∀ᶠ n : ℕ in (U : Filter ℕ), e ∣ y n ∧
      (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e) = A) :
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T i n → (z : ZMod e) ∈ A := by
    filter_upwards [hA] with n hn z hz hzT
    rw [← hn.2, ← ZMod.cast_natCast hn.1]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  exact ⟨e, b, C, D, T 0, T 3, he0, hbC, hDC, h0D, hK,
    hcap 0 C (hfacts.mono fun n hn => hn.2.2.2.2.2.1),
    hcap 3 D (hfacts.mono fun n hn => hn.2.2.2.2.2.2.1), hb, hTlim 0, hTlim 3,
    hmem 0 C (hfacts.mono fun n hn => ⟨hn.2.1, hn.2.2.2.2.2.2.2.1⟩),
    hmem 3 D (hfacts.mono fun n hn => ⟨hn.2.1, hn.2.2.2.2.2.2.2.2⟩)⟩

/-- **The order-eight reflection count.** Let `n ∉ S` be even with label `4q` modulo `8`,
`2 T₀ ≤ n`, and let label `q` have no members through `T₁`. On `[n/2 - T₀, T₀]` the doubles of
the members of label `q` lie in the class `2q` of `[n - 2T₀, 2T₀]`, which reflection about `n`
preserves, and they avoid their reflections; Cauchy–Davenport then halves the count. -/
theorem eight_label_count {S : AddSubmonoid ℕ} {n T₀ T₁ : ℕ} {q : ZMod 8} (hnS : n ∉ S)
    (hn2 : 2 ∣ n) (hnq : (n : ZMod 8) = 4 * q) (hT : 2 * T₀ ≤ n)
    (hlow : ∀ z ∈ S, 1 ≤ z → z ≤ T₁ → (z : ZMod 8) ≠ q) :
    (8 : ℝ) * (labelMembers S T₀ 8 q).card ≤
      max 0 ((n : ℝ) / 2 - T₀ - T₁ + 7) + 1 / 4 * max 0 (4 * (T₀ : ℝ) - n + 8) + 4 := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, 2 * L + 2 * T₀ = n := ⟨n / 2 - T₀, by omega⟩
  have hLr : (L : ℝ) = n / 2 - T₀ := by
    have : ((2 * L + 2 * T₀ : ℕ) : ℝ) = n := by rw [hL]
    push_cast at this
    linarith
  set M := labelMembers S T₀ 8 q with hM
  set X := M.filter (fun z => L ≤ z) with hX
  -- The members below `L` lie above `T₁`.
  have hY : (8 : ℝ) * (M.filter (fun z => ¬L ≤ z)).card ≤ max 0 ((n : ℝ) / 2 - T₀ - T₁ + 7) := by
    have hsub : M.filter (fun z => ¬L ≤ z) ⊆ labelMembers S L 8 q := fun z hz => by
      obtain ⟨hzM, hzL⟩ := Finset.mem_filter.mp hz
      obtain ⟨⟨h1, -⟩, hzS, hzq⟩ := mem_labelMembers.mp hzM
      exact mem_labelMembers.mpr ⟨⟨h1, by omega⟩, hzS, hzq⟩
    have h₁ := mul_card_labelMembers_le (S := S) (E := L) (e := 8) (r := q) ((T₁ : ℝ) + 1)
      fun z hzS h1 hzq => by
        by_contra hlt
        push Not at hlt
        have hzT : z ≤ T₁ := Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
        exact hlow z hzS h1 hzT hzq
    have h₂ : ((M.filter (fun z => ¬L ≤ z)).card : ℝ) ≤ (labelMembers S L 8 q).card := by
      exact_mod_cast Finset.card_le_card hsub
    rw [hLr] at h₁
    push_cast at h₁
    rw [show (n : ℝ) / 2 - T₀ - (T₁ + 1) + 8 = n / 2 - T₀ - T₁ + 7 by ring] at h₁
    linarith
  -- The doubles of `X` and their reflections lie in the class `2q` of `[n - 2T₀, 2T₀]`.
  have hXX : ∀ v ∈ X + X, v ∈ S ∧ n - 2 * T₀ ≤ v ∧ v ≤ 2 * T₀ ∧ (v : ZMod 8) = 2 * q := by
    intro v hv
    obtain ⟨x, hx, x', hx', rfl⟩ := Finset.mem_add.mp hv
    obtain ⟨hxM, hxL⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx'M, hx'L⟩ := Finset.mem_filter.mp hx'
    obtain ⟨⟨-, hxT⟩, hxS, hxq⟩ := mem_labelMembers.mp hxM
    obtain ⟨⟨-, hx'T⟩, hx'S, hx'q⟩ := mem_labelMembers.mp hx'M
    refine ⟨S.add_mem hxS hx'S, by omega, by omega, ?_⟩
    push_cast
    rw [hxq, hx'q]
    ring
  set K := (Finset.Icc (n - 2 * T₀) (2 * T₀)).filter (fun v : ℕ => (v : ZMod 8) = 2 * q) with hK
  have hXK : X + X ⊆ K := fun v hv => by
    obtain ⟨-, hlo, hhi, hvq⟩ := hXX v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hvq⟩
  have hRK : (X + X).image (fun v => n - v) ⊆ K := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨-, hlo, hhi, hvq⟩ := hXX v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.cast_sub (by omega), hnq, hvq]
    ring
  have hdisj : Disjoint (X + X) ((X + X).image (fun v => n - v)) :=
    Finset.disjoint_left.mpr fun w hw hw' => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw'
      obtain ⟨hvS, -, hvT, -⟩ := hXX v hv
      have := S.add_mem hvS (hXX _ hw).1
      rw [show v + (n - v) = n by omega] at this
      exact hnS this
  have hcardR : ((X + X).image (fun v => n - v)).card = (X + X).card :=
    Finset.card_image_of_injOn fun v hv w hw h => by
      have := (hXX v hv).2.2.1
      have := (hXX w hw).2.2.1
      omega
  have h2K : 2 * (X + X).card ≤ K.card := by
    have := Finset.card_le_card (Finset.union_subset hXK hRK)
    rw [Finset.card_union_of_disjoint hdisj, hcardR] at this
    omega
  have hK8 : (8 : ℝ) * K.card ≤ max 0 (4 * (T₀ : ℝ) - n + 8) := by
    have := mul_card_le_of_modEq (F := K) (A := ((n - 2 * T₀ : ℕ) : ℤ)) (B := ((2 * T₀ : ℕ) : ℤ))
      (e := 8) (fun v hv => by
        obtain ⟨hvI, -⟩ := Finset.mem_filter.mp hv
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hvI
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩)
      fun v hv w hw => (ZMod.natCast_eq_natCast_iff v w 8).mp
        ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm)
    have h₁ : ((((8 : ℕ) : ℤ) * K.card : ℤ) : ℝ) ≤
        ((max 0 (((2 * T₀ : ℕ) : ℤ) - ((n - 2 * T₀ : ℕ) : ℤ) + (8 : ℕ)) : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast [Nat.cast_sub hT] at h₁
    rw [show 2 * (T₀ : ℝ) - (n - 2 * T₀) + 8 = 4 * T₀ - n + 8 by ring] at h₁
    exact h₁
  -- Cauchy–Davenport.
  have hCD : 2 * X.card ≤ (X + X).card + 1 := by
    rcases X.eq_empty_or_nonempty with h | h
    · simp [h]
    · have := cauchy_davenport_add_of_linearOrder_isCancelAdd h h
      omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := M) (fun z => L ≤ z)
  have hsplit' : (M.card : ℝ) = X.card + (M.filter (fun z => ¬L ≤ z)).card := by
    exact_mod_cast hsplit.symm
  have hCD' : 2 * (X.card : ℝ) ≤ (X + X).card + 1 := by exact_mod_cast hCD
  have h2K' : 2 * ((X + X).card : ℝ) ≤ K.card := by exact_mod_cast h2K
  rw [hsplit']
  linarith

/-- **The mixed claim.** On `6/55 ≤ a ≤ 153/1100` with `420 ∣ n`, if `μ < P(c)` then
`3 z_0 + z_1 ≤ a`. -/
theorem two_mixed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha : 6 / 55 ≤ a)
    (ha' : a ≤ 153 / 1100) (hlt : 3 / 55 < P (67 / 220)) :
    3 * windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) ≤ a := by
  classical
  rcases mixed_projection hP ha (by linarith) with h | ⟨e, b, C, D, T₀, T₁, he0, hbC, hDC, h0D,
    hK, hcapC, hcapD, hb, hT₀, hT₁, hmemC, hmemD⟩
  · exact h
  have : NeZero e := ⟨he0.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  have hl := hP.le_atTop
  have hconst (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hl
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have hlowx (n z : ℕ) (hz : z ∈ S n) (h1 : 1 ≤ z) : (leastPositive (S n) : ℝ) ≤ z := by
    exact_mod_cast (Nat.sInf_le ⟨h1, hz⟩ : leastPositive (S n) ≤ z)
  have hk1 : 1 ≤ D.card := Finset.card_pos.mpr ⟨0, h0D⟩
  have hkj : D.card ≤ C.card := Finset.card_le_card hDC
  -- Few labels: the capacities.
  by_cases h3 : 3 * C.card + D.card ≤ e
  · have h3' : (3 * C.card + D.card : ℝ) ≤ e := by exact_mod_cast h3
    have := mul_le_mul_of_nonneg_left h3' (show (0 : ℝ) ≤ a by linarith)
    refine le_of_mul_le_mul_left ?_ he'
    linarith
  exfalso
  -- The target label is not zero, so `e ∤ 420`.
  have h0C := hDC h0D
  have h0mem : (0 : ZMod e) ∈ (C + C) + (C + D) := by
    simpa using Finset.add_mem_add (Finset.add_mem_add h0C h0C) (Finset.add_mem_add h0C h0D)
  have hb0 : b ≠ 0 := fun h => hbC (h ▸ h0mem)
  obtain ⟨n₀, hbn₀, h420n₀⟩ := (hb.and h420).exists
  have hndvd : ¬e ∣ 420 := fun hd => hb0 (by
    rw [← hbn₀, (ZMod.natCast_eq_zero_iff n₀ e).mpr (hd.trans h420n₀)])
  -- The label count: `e P(c) ≤ a|C| + (c - 2a)|D|`.
  have hp : P (67 / 220 - a) * e ≤ D.card * (67 / 220 - 2 * a) := by
    have := prefix_le_of_labels hP T₁ hT₁ D (hmemD.mono fun n hn z hz _ hzT => hn z hz hzT)
      (fun _ n => (leastPositive (S n) : ℝ)) (fun _ => a) (fun _ => hP.scale)
      fun _ => Eventually.of_forall fun n z hz h1 _ => hlowx n z hz h1
    rwa [Finset.sum_const, nsmul_eq_mul, show 67 / 220 - a - a = 67 / 220 - 2 * a by ring,
      max_eq_right (by linarith)] at this
  have hmass : P (67 / 220) * e ≤ C.card * a + D.card * (67 / 220 - 2 * a) := by
    unfold windowMass at hcapC
    linarith
  have hlt' := mul_lt_mul_of_pos_right hlt he'
  -- Large indices: the cone bound.
  rcases Nat.lt_or_ge e 18 with he18 | he18
  swap
  · have he18' : (18 : ℝ) ≤ e := by exact_mod_cast he18
    have hK' : (3 * C.card + D.card : ℝ) ≤ e + 2 := by exact_mod_cast hK
    have hkj' : (D.card : ℝ) ≤ C.card := by exact_mod_cast hkj
    have p₁ := mul_nonneg (show (0 : ℝ) ≤ 153 / 1100 - a by linarith)
      (show (0 : ℝ) ≤ C.card - D.card by linarith)
    have p₂ := mul_nonneg (show (0 : ℝ) ≤ a - 6 / 55 by linarith) (Nat.cast_nonneg (α := ℝ) D.card)
    linarith
  -- Small indices: all but two triples by the label count.
  by_cases hex : (e = 8 ∧ C.card = 3 ∧ D.card = 1) ∨ (e = 9 ∧ C.card = 3 ∧ D.card = 2)
  swap
  · have key : ∀ e j k : ℕ, 0 < e → e < 18 → ¬e ∣ 420 → 1 ≤ k → k ≤ j → e < 3 * j + k →
        3 * j + k ≤ e + 2 → ¬((e = 8 ∧ j = 3 ∧ k = 1) ∨ (e = 9 ∧ j = 3 ∧ k = 2)) →
        (j : ℝ) * a + k * (67 / 220 - 2 * a) ≤ 3 / 55 * e := by
      intro e j k he0 he18 hndvd hk1 hkj h3 hK hex
      have hj6 : j ≤ 6 := by omega
      have hk6 : k ≤ 6 := by omega
      interval_cases e <;> (try exact absurd (by decide) hndvd) <;> interval_cases j <;>
        interval_cases k <;> first | omega | (push_cast; linarith)
    have := key e C.card D.card he0 he18 hndvd hk1 hkj (by omega) hK hex
    linarith
  rcases hex with ⟨rfl, hj, hk⟩ | ⟨rfl, hj, hk⟩
  · -- Order eight: `b = 4`, `D = {0}`, and the two nonzero labels are odd.
    obtain ⟨m, rfl⟩ := (by norm_num : 4 ∣ 420).trans h420n₀
    have hb4 : b = 4 := by
      have key : ∀ t : ZMod 8, 4 * t ≠ 0 → 4 * t = 4 := by decide
      push_cast at hbn₀
      rw [← hbn₀] at hb0 ⊢
      exact key _ hb0
    have hD0 (q : ZMod 8) (hq : q ∈ D) : q = 0 :=
      Finset.card_le_one.mp hk.le q hq 0 h0D
    have hodd (q : ZMod 8) (hq : q ∈ C) (hq0 : q ≠ 0) : 4 * q = 4 := by
      have key : ∀ q : ZMod 8, q ≠ 0 → q ≠ 4 → q + q ≠ 4 → 4 * q = 4 := by decide
      refine key q hq0 (fun h => hbC ?_) (fun h => hbC ?_)
      · rw [hb4, ← h]
        simpa using Finset.add_mem_add (Finset.add_mem_add hq h0C) (Finset.add_mem_add h0C h0D)
      · rw [hb4, ← h]
        simpa using Finset.add_mem_add (Finset.add_mem_add hq hq) (Finset.add_mem_add h0C h0D)
    have hT2 : ∀ᶠ n : ℕ in (U : Filter ℕ), 2 * T₀ n ≤ n := by
      filter_upwards [hT₀.eventually (gt_mem_nhds (show (67 : ℝ) / 220 < 1 / 2 by norm_num)),
        hl (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [div_lt_iff₀ hn'] at hn
      exact_mod_cast (show (2 * T₀ n : ℝ) ≤ n by linarith)
    have hhalf : Tendsto (fun n : ℕ => (n : ℝ) / 2 / n) U (𝓝 (1 / 2)) :=
      tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by
        rw [show (n : ℝ) / 2 - 1 / 2 * n = 0 by ring]
        simp)
    have hcount := prefix_le_of_counts hP T₀ hT₀ C (hmemC.mono fun n hn z hz _ hzT => hn z hz hzT)
      (fun q n => if q = 0 then max 0 ((T₀ n : ℝ) - leastPositive (S n) + 8) else
        max 0 ((n : ℝ) / 2 - T₀ n - T₁ n + 7) + 1 / 4 * max 0 (4 * (T₀ n : ℝ) - n + 8) + 4)
      (fun q => if q = 0 then 67 / 220 - a else a + 1 / 4 - 67 / 220)
      (fun q _ => by
        by_cases hq : q = 0
        · simp only [hq, ↓reduceIte]
          have := tendsto_max_div (hconst 0) (tendsto_add_div (tendsto_sub_div hT₀ hP.scale)
            (hconst 8))
          rwa [add_zero, max_eq_right (by linarith)] at this
        · simp only [hq, ↓reduceIte]
          have := tendsto_add_div (tendsto_add_div (tendsto_max_div (hconst 0)
            (tendsto_add_div (tendsto_sub_div (tendsto_sub_div hhalf hT₀) hT₁) (hconst 7)))
            (tendsto_mul_div (1 / 4) (tendsto_max_div (hconst 0)
              (tendsto_add_div (tendsto_sub_div (tendsto_mul_div 4 hT₀) hone) (hconst 8)))))
            (hconst 4)
          rwa [add_zero, add_zero, add_zero, max_eq_right (by linarith),
            max_eq_right (by norm_num), show 1 / 2 - 67 / 220 - (67 / 220 - a) +
              1 / 4 * (4 * (67 / 220) - 1) = a + 1 / 4 - 67 / 220 by ring] at this)
      fun q hq => by
        by_cases hq0 : q = 0
        · subst hq0
          refine Eventually.of_forall fun n => ?_
          have := mul_card_labelMembers_le (S := S n) (E := T₀ n) (e := 8) (r := 0)
            (leastPositive (S n) : ℝ) fun z hz h1 _ => hlowx n z hz h1
          rw [ite_eq_left rfl]
          push_cast at this ⊢
          exact this
        · filter_upwards [hP.omits, h420, hb, hT2, hmemD] with n hnS h420n hbn hTn hDn
          have := eight_label_count (q := q) hnS ((by norm_num : 2 ∣ 420).trans h420n)
            (by rw [hbn, hb4, hodd q hq hq0]) hTn
            fun z hz h1 hzT hzq => hq0 (hzq ▸ hD0 _ (hDn z hz hzT))
          rw [ite_eq_right hq0]
          push_cast at this ⊢
          exact this
    have herase : ∑ q ∈ C.erase 0, (if q = 0 then 67 / 220 - a else a + 1 / 4 - 67 / 220) =
        ∑ q ∈ C.erase 0, (a + 1 / 4 - 67 / 220) :=
      Finset.sum_congr rfl fun q hq => ite_eq_right (Finset.ne_of_mem_erase hq)
    rw [← Finset.add_sum_erase C _ h0C, herase, Finset.sum_const, Finset.card_erase_of_mem h0C, hj,
      nsmul_eq_mul, ite_eq_left rfl] at hcount
    push_cast at hcount hlt'
    linarith
  · -- Order nine: `b ∈ {3, 6}`, `D = {0, r}`, and `2r ∉ C`.
    obtain ⟨m, rfl⟩ := (by norm_num : 3 ∣ 420).trans h420n₀
    have hb36 : b = 3 ∨ b = 6 := by
      have key : ∀ t : ZMod 9, 3 * t ≠ 0 → 3 * t = 3 ∨ 3 * t = 6 := by decide
      push_cast at hbn₀
      rw [← hbn₀] at hb0 ⊢
      exact key _ hb0
    obtain ⟨r, hrD, hr0⟩ := Finset.exists_mem_ne (show 1 < D.card by omega) 0
    obtain ⟨s, hsC, hsD⟩ := Finset.exists_mem_notMem_of_card_lt_card (show D.card < C.card by omega)
    have hrC := hDC hrD
    have h2r : r + r ∉ C := fun h2 => hbC (by
      have key : ∀ b r : ZMod 9, (b = 3 ∨ b = 6) → r ≠ 0 → b = r ∨ b = 2 * r ∨ b = 3 * r ∨
          b = 4 * r ∨ b = 5 * r ∨ b = 6 * r ∨ b = 7 * r := by decide
      have hmem (w x y z : ZMod 9) (hw : w ∈ C) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ D) :
          (w + x) + (y + z) ∈ (C + C) + (C + D) :=
        Finset.add_mem_add (Finset.add_mem_add hw hx) (Finset.add_mem_add hy hz)
      rcases key b r hb36 hr0 with h | h | h | h | h | h | h <;> rw [h]
      · simpa using hmem 0 0 0 r h0C h0C h0C hrD
      · simpa [two_mul] using hmem r r 0 0 hrC hrC h0C h0D
      · convert hmem r r r 0 hrC hrC hrC h0D using 1
        ring
      · convert hmem (r + r) (r + r) 0 0 h2 h2 h0C h0D using 1
        ring
      · convert hmem (r + r) (r + r) r 0 h2 h2 hrC h0D using 1
        ring
      · convert hmem (r + r) (r + r) (r + r) 0 h2 h2 h2 h0D using 1
        ring
      · convert hmem (r + r) (r + r) (r + r) r h2 h2 h2 hrD using 1
        ring)
    have h0r : (0 : ZMod 9) ≠ r := hr0.symm
    have h0s : (0 : ZMod 9) ≠ s := fun h => hsD (h ▸ h0D)
    have hsr : s ≠ r := fun h => hsD (h ▸ hrD)
    have hC : C = {0, r, s} := (Finset.eq_of_subset_of_card_le (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      exacts [h0C, hrC, hsC]) (by rw [hj, Finset.card_eq_three.mpr ⟨0, r, s, h0r, h0s, hsr.symm,
        rfl⟩])).symm
    have hhalf : Tendsto (fun n => (T₀ n : ℝ) / 2 / n) U (𝓝 (67 / 220 / 2)) :=
      (hT₀.div_const 2).congr fun n => by ring
    have hcount := prefix_le_of_labels hP T₀ hT₀ C
      (hmemC.mono fun n hn z hz _ hzT => hn z hz hzT)
      (fun q n => if q = r then max (leastPositive (S n) : ℝ) ((T₀ n : ℝ) / 2) else
        if q = s then max (leastPositive (S n) : ℝ) (T₁ n) else leastPositive (S n))
      (fun q => if q = r then 67 / 220 / 2 else if q = s then 67 / 220 - a else a)
      (fun q => by
        by_cases hqr : q = r
        · simp only [hqr, ↓reduceIte]
          have := tendsto_max_div hP.scale hhalf
          rwa [max_eq_right (by linarith)] at this
        by_cases hqs : q = s
        · simp only [hqs, hsr, ↓reduceIte]
          have := tendsto_max_div hP.scale hT₁
          rwa [max_eq_right (by linarith)] at this
        simp only [hqr, hqs, ↓reduceIte]
        exact hP.scale)
      fun q => by
        filter_upwards [hmemC, hmemD] with n hCn hDn z hz h1 hzq
        by_cases hqr : q = r
        · simp only [hqr, ↓reduceIte]
          refine max_le (hlowx n z hz h1) ?_
          by_contra hlt
          push Not at hlt
          have h2z : z + z ≤ T₀ n := by exact_mod_cast (show ((z + z : ℕ) : ℝ) ≤ T₀ n by
            push_cast
            linarith)
          have := hCn (z + z) ((S n).add_mem hz hz) h2z
          push_cast at this
          rw [hzq, hqr] at this
          exact h2r this
        by_cases hqs : q = s
        · simp only [hqs, hsr, ↓reduceIte]
          refine max_le (hlowx n z hz h1) ?_
          by_contra hlt
          push Not at hlt
          have hzT : z ≤ T₁ n := by exact_mod_cast hlt.le
          rw [← hqs, ← hzq] at hsD
          exact hsD (hDn z hz hzT)
        simp only [hqr, hqs, ↓reduceIte]
        exact hlowx n z hz h1
    rw [hC, Finset.sum_insert (by simp [h0r, h0s]), Finset.sum_pair hsr.symm] at hcount
    simp only [h0r, h0s, hsr, ↓reduceIte] at hcount
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      at hcount
    push_cast at hcount hlt'
    linarith

end Erdos361.A1
