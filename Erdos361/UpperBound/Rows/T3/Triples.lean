module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Budgeted triples on a general class

The shared saturated, pure and repeated-slot triple lemmas are stated
on multiples of `420`, which they use only to bound the stabilizer index: the target label is
nonzero, so the index `e` does not divide `n`, and `420 ∣ n` leaves `e ≥ 8`. Rows 14 and 18 work
on multiples of `30` and `210`. Here the class is a parameter `d`, and part (a) of the saturated
triple concludes `e ∤ d`.

Order four is excluded separately. On an even class the target label is `2`; nesting then
forces the two shorter supports to be `{0}`, so they carry at most `Y/4` each, while two
copies of the longest cutoff fit the budget and carry at most `Y/2`. That leaves `e ≥ 8` on
multiples of `210` and `e ≥ 7` on multiples of `30`, and the repeated-slot bound takes the
least admissible index `m` in place of `8`. -/

@[expose] public section

open Filter Topology

open scoped Pointwise

namespace Erdos361.T3

open Shared
open OpenMathAgents (sumFinset)

/-- **Saturated triples on multiples of `d`**. The conclusion is that of
`Shared.SaturatedTriple` with part (a) `b ≠ 0`, `e ∤ d`, and `e ≠ 4` when `d` is even and
every cutoff satisfies `0 ≤ t i` and `2 t i ≤ 1 + Y`. -/
def SaturatedTripleOn (d : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y δ : ℝ)
    (t : Fin 3 → ℝ) (T : Fin 3 → ℕ → ℕ),
    StandingProfile U S P a → (∀ᶠ n in U, d ∣ n) → IsActualPeriod U S y Y →
    (∀ i, Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (t i))) →
    (∀ᶠ n in U, ∑ i, T i n + 1 ≤ n + y n) → (∀ i j, t i ≤ t j → ∀ᶠ n in U, T i n ≤ T j n) →
    ∑ i, windowMass P Y (t i) = Y + δ → 0 < δ →
    ∃ (e : ℕ) (b : ZMod e) (A : Fin 3 → Finset (ZMod e)) (θ : ℕ → ℝ),
      0 < e ∧ (e : ℝ) ≤ Y / δ ∧ Tendsto (fun n => θ n / n) U (𝓝 0) ∧
      (∀ᶠ n in U, e ∣ y n ∧ (n : ZMod e) = b ∧
        (∀ i, (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e) =
          A i) ∧
        ∀ x : ZMod (y n), x ∈ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) ↔
          (x.cast : ZMod e) ≠ b) ∧
      (b ≠ 0 ∧ ¬ e ∣ d ∧ (2 ∣ d → (∀ i, 0 ≤ t i ∧ 2 * t i ≤ 1 + Y) → e ≠ 4)) ∧
      ((∀ i, (0 : ZMod e) ∈ A i) ∧ ∑ i, (A i).card = e + 1 ∧
        (∀ x, x ∈ sumFinset A ↔ x ≠ b) ∧ ∀ i j, t i ≤ t j → A i ⊆ A j) ∧
      (Tendsto (fun n => (∑ i, ∑ α ∈ A i, (windowHoles (S n) (y n) e (T i n) α : ℝ)) / n) U
          (𝓝 (Y / e - δ)) ∧
        ∀ i, windowMass P Y (t i) ≤ (A i).card * Y / e) ∧
      (∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ≠ b →
        (∑ i, t i - 2 * Y - e * δ) * n + θ n ≤ z → z ∈ S n) ∧
      ∀ᶠ n in U, ∀ z ∈ S n, z ≤ n → (z : ZMod e) ≠ 0 →
        (1 - ∑ i, t i + 2 * Y + e * δ) * n - θ n < z

/-- **Pure triples on multiples of `d`**. -/
def PureTripleOn (d : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y t : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, d ∣ n) → IsActualPeriod U S y Y →
    Y ≤ t → 3 * t ≤ 1 + Y → Y ≤ 6 * (1 - 4 * t + 3 * Y) → windowMass P Y t ≤ Y / 3

/-- **Repeated-slot triples on multiples of `d`** with index bound `m`. The condition
`2t ≤ 1 + Y` when `j = 1` excludes order four. -/
def RepeatedSlotTripleOn (d m : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y t T : ℝ)
    (j : ℕ), StandingProfile U S P a → (∀ᶠ n in U, d ∣ n) → IsActualPeriod U S y Y →
    (j = 1 ∨ j = 2) → a ≤ t → t ≤ 1 → 0 ≤ T → j * t + (3 - j) * T ≤ 1 + Y →
    (j = 2 → 2 * T ≤ 1 + Y) → (j = 1 → 2 * t ≤ 1 + Y) →
    (3 - j) * windowMass P Y T + j * windowMass P Y t ≤
      Y + max 0 (((1 - 2 * j) * Y + j * min Y (t - a) +
        j * (t - (1 - j * t - (3 - j) * T + 2 * Y))) / (j + 1)) / m

/-- **Order four is excluded**. Take nested supports modulo `4`
containing `0` whose sums miss `2`. Every support below the longest is `{0}`: a label `2` would
hit `2` with zeros, and an odd label `c` would hit `2 = c + c` with its copy in the longest
support. So masses bounded by `|A i| Y / 4`, with the longest at most `Y / 2`, total at most
`Y`. -/
theorem orderFour_excluded {Y : ℝ} {t Z : Fin 3 → ℝ} (A : Fin 3 → Finset (ZMod 4))
    (hA0 : ∀ i, (0 : ZMod 4) ∈ A i) (hsum : (2 : ZMod 4) ∉ sumFinset A)
    (hnest : ∀ i j, t i ≤ t j → A i ⊆ A j) (hZA : ∀ i, Z i ≤ (A i).card * Y / 4)
    (hZ2 : ∀ i, 2 * Z i ≤ Y) (hY : 0 ≤ Y) : ∑ i, Z i ≤ Y := by
  classical
  obtain ⟨k, hk⟩ := Finite.exists_max t
  -- Every support other than the longest is `{0}`.
  have hsmall (i : Fin 3) (hik : i ≠ k) : (A i).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun c hc c' hc' => ?_
    have hzero (c : ZMod 4) (hc : c ∈ A i) : c = 0 := by
      by_contra hc0
      apply hsum
      rw [OpenMathAgents.mem_sumFinset_iff]
      have hcases : ∀ c : ZMod 4, c ≠ 0 → c = 2 ∨ c + c = 2 := by decide
      rcases hcases c hc0 with rfl | h2
      · refine ⟨Pi.single i 2, fun m => ?_, by simp⟩
        rcases eq_or_ne m i with rfl | hm
        · simpa using hc
        · simpa [hm] using hA0 m
      · refine ⟨Pi.single i c + Pi.single k c, fun m => ?_, ?_⟩
        · rcases eq_or_ne m i with rfl | hm
          · simpa [hik] using hc
          rcases eq_or_ne m k with rfl | hmk
          · simpa [hm] using hnest i m (hk i) hc
          · simpa [hm, hmk] using hA0 m
        · simpa [Finset.sum_add_distrib] using h2
    rw [hzero c hc, hzero c' hc']
  have hZ (i : Fin 3) : Z i ≤ if i = k then Y / 2 else Y / 4 := by
    split_ifs with hik
    · linarith [hZ2 i]
    · have : ((A i).card : ℝ) ≤ 1 := by exact_mod_cast hsmall i hik
      calc Z i ≤ (A i).card * Y / 4 := hZA i
        _ ≤ 1 * Y / 4 := by gcongr
        _ = Y / 4 := by ring
  calc ∑ i, Z i ≤ ∑ i : Fin 3, if i = k then Y / 2 else Y / 4 := Finset.sum_le_sum fun i _ => hZ i
    _ = Y := by fin_cases k <;> simp [Fin.sum_univ_three] <;> ring

/-- **Saturated triples on multiples of `d`.** -/
theorem saturatedTriple (d : ℕ) : SaturatedTripleOn d := by
  intro U S P a y Y δ t T hP hd hy hT hbudget hnest hsum hδ
  have hl := hP.le_atTop
  have hY := hy.pos
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  -- The good targets.
  have hgood : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ 0 < y n ∧ y n ∈ S n ∧ n ∉ S n ∧ d ∣ n ∧
      ∑ i, T i n + 1 ≤ n + y n := by
    filter_upwards [hl (eventually_gt_atTop 0), hy.tendsto.eventually (lt_mem_nhds hY), hy.mem,
      hP.omits, hd, hbudget] with n hn hyn hyS hnS hdn hb
    refine ⟨hn, Nat.pos_of_ne_zero fun h0 => ?_, hyS, hnS, hdn, hb⟩
    rw [h0, Nat.cast_zero, zero_div] at hyn
    exact lt_irrefl 0 hyn
  -- The projected prefixes and their total.
  have hDlim (i : Fin 3) := projectedPrefixLimit U S P y Y hP.toIsProfile hy (T i) (t i) (hT i)
  have hDsum : Tendsto (fun n => (∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ)) / n) U
      (𝓝 (Y + δ)) := by
    rw [← hsum]
    simp only [Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => hDlim i
  -- Word omission at each good target.
  have hmiss : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) := by
    filter_upwards [hgood] with n hn
    obtain ⟨-, hy0, hyS, hnS, -, hb⟩ := hn
    exact wordOmission (S n) n (y n) 3 (fun i => T i n) hnS hyS hy0 hb
  -- Kneser's theorem in the stabilizer quotient at each target.
  have hK : ∀ n, ∃ e' : ℕ, 0 < y n → e' ∣ y n ∧ 0 < e' ∧
      (∀ x : ZMod (y n), x ∈ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) ↔
        (x.cast : ZMod e') ∈ sumFinset (fun i =>
          (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e'))) ∧
      ∑ i, ((rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e')).card ≤
        (sumFinset (fun i =>
          (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e'))).card +
          2 ∧
      ((n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) →
        ∑ i, ((rowResidues (S n) (y n) (T i n)).image
          (ZMod.cast : ZMod (y n) → ZMod e')).card + 2 ≤ e' + 3) ∧
      ∀ i, (rowResidues (S n) (y n) (T i n)).card * e' ≤
        ((rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e')).card *
          y n := by
    intro n
    by_cases hy0 : 0 < y n
    · have : NeZero (y n) := ⟨hy0.ne'⟩
      obtain ⟨e', hdvd, he', hiff, -, hgrow, hmissK, hDA⟩ := kneserZModQuotient (y n) 3
        (fun i => rowResidues (S n) (y n) (T i n)) (by norm_num)
        (fun i => ⟨0, zero_mem_rowResidues _ _ _⟩)
      exact ⟨e', fun _ => ⟨hdvd, he', hiff, (hgrow 3 le_rfl (by norm_num)).2, hmissK _, hDA⟩⟩
    · exact ⟨0, fun h => absurd h hy0⟩
  choose E hE using hK
  -- The index is bounded, so eventually constant.
  have hEineq : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (E n : ℝ) * ∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ) ≤ (E n + 1) * y n := by
    filter_upwards [hgood, hmiss] with n hn hmn
    obtain ⟨-, -, -, -, hmissK, hDA⟩ := hE n hn.2.1
    have h₁ : (∑ i, (rowResidues (S n) (y n) (T i n)).card) * E n ≤ (E n + 1) * y n := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun i _ => hDA i).trans ?_
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (by have := hmissK hmn; omega)
    have h₂ : ((∑ i, (rowResidues (S n) (y n) (T i n)).card : ℕ) : ℝ) * E n ≤ (E n + 1) * y n :=
      by exact_mod_cast h₁
    push_cast at h₂
    linarith
  have hEbound : ∀ᶠ n : ℕ in (U : Filter ℕ), E n ≤ ⌈4 * Y / δ + 1⌉₊ := by
    filter_upwards [hEineq, hDsum.eventually (lt_mem_nhds (by linarith : Y + δ / 2 < Y + δ)),
      hy.tendsto.eventually (gt_mem_nhds (by linarith : Y < Y + δ / 4)), hgood]
      with n hEn hDn hyn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
    rw [lt_div_iff₀ hn'] at hDn
    rw [div_lt_iff₀ hn'] at hyn
    have h₀ : (E n : ℝ) * (δ / 4 * n) ≤
        E n * (∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ) - y n) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h₁ : (E n : ℝ) * (δ / 4) * n ≤ (Y + δ / 4) * n := by
      rw [mul_assoc]
      linarith
    have h₂ := le_of_mul_le_mul_right h₁ hn'
    have h₃ : (E n : ℝ) ≤ 4 * Y / δ + 1 := by
      rw [div_add_one hδ.ne', le_div_iff₀ hδ]
      linarith
    exact Nat.cast_le.mp (h₃.trans (Nat.le_ceil _))
  obtain ⟨e, -, hEc⟩ := boundedEventuallyConst U E _ hEbound
  have he0 : 0 < e := by
    obtain ⟨n, hn, hEn⟩ := (hgood.and hEc).exists
    exact hEn ▸ (hE n hn.2.1).2.1
  have : NeZero e := ⟨he0.ne'⟩
  have heδ : (e : ℝ) * δ ≤ Y := by
    have := le_of_tendsto_of_tendsto (hDsum.const_mul (e : ℝ))
      (hy.tendsto.const_mul ((e : ℝ) + 1)) (by
        filter_upwards [hEineq, hEc, hgood] with n hEn hEn' hn
        rw [hEn'] at hEn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
        rw [mul_div_assoc', mul_div_assoc']
        exact div_le_div_of_nonneg_right hEn hn'.le)
    linarith
  -- The target label is eventually constant.
  obtain ⟨r, -, hrc⟩ := boundedEventuallyConst U (fun n => n % e) e
    (Eventually.of_forall fun n => (Nat.mod_lt _ he0).le)
  obtain ⟨b, hbdef⟩ : ∃ b : ZMod e, (r : ZMod e) = b := ⟨_, rfl⟩
  have hb : ∀ᶠ n : ℕ in (U : Filter ℕ), (n : ZMod e) = b := by
    filter_upwards [hrc] with n hrn
    rw [← hbdef, ← ZMod.natCast_mod n e]
    exact congrArg Nat.cast hrn
  -- So are the label supports.
  have hAex (i : Fin 3) : ∃ A : Finset (ZMod e), ∀ᶠ n : ℕ in (U : Filter ℕ),
      (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e) = A :=
    exists_eventually_eq_of_finite U _
  choose A hA using hAex
  -- The facts at the targets where the index, the label and the supports are constant.
  have hfacts : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ 0 < y n ∧ y n ∈ S n ∧ n ∉ S n ∧ d ∣ n ∧
      e ∣ y n ∧ (n : ZMod e) = b ∧
      (∀ x : ZMod (y n), x ∈ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) ↔
        (x.cast : ZMod e) ∈ sumFinset A) ∧
      ∑ i, (A i).card ≤ (sumFinset A).card + 2 ∧ ∑ i, (A i).card + 2 ≤ e + 3 ∧
      (∀ i, (rowResidues (S n) (y n) (T i n)).card * e ≤ (A i).card * y n) ∧
      (∀ i, (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e) = A i) ∧
      (n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) := by
    filter_upwards [hgood, hmiss, hEc, hb, eventually_all.mpr hA] with n hn hmn hEn hbn hAn
    obtain ⟨hn0, hy0, hyS, hnS, hdn, -⟩ := hn
    obtain ⟨hdvd, -, hiff, hgrow, hmissK, hDA⟩ := hE n hy0
    rw [hEn] at hdvd hiff hgrow hmissK hDA
    simp only [hAn] at hiff hgrow hmissK hDA
    exact ⟨hn0, hy0, hyS, hnS, hdn, hdvd, hbn, hiff, hgrow, hmissK hmn, hDA, hAn, hmn⟩
  obtain ⟨n₀, hn₀⟩ := hfacts.exists
  obtain ⟨-, -, -, -, hd₀, hdvd₀, hb₀, hiff₀, hgrow₀, hle₀, -, hAn₀, hmn₀⟩ := hn₀
  -- (b) The supports sum to every label but the target's.
  have hbA : b ∉ sumFinset A := by
    intro hbA
    apply hmn₀
    rw [hiff₀, ZMod.cast_natCast hdvd₀, hb₀]
    exact hbA
  have hA0 (i : Fin 3) : (0 : ZMod e) ∈ A i := by
    rw [← hAn₀ i]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hbA ((OpenMathAgents.mem_sumFinset_iff A 0).mpr ⟨fun _ => 0, hA0, by simp⟩)
  have hAcard : ∑ i, (A i).card = e + 1 := by
    refine le_antisymm (by omega) (Nat.not_lt.mp fun hlt => ?_)
    have := le_of_tendsto_of_tendsto hDsum hy.tendsto (by
      filter_upwards [hfacts] with n hn
      obtain ⟨hn0, -, -, -, -, -, -, -, -, -, hDA, -⟩ := hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      refine div_le_div_of_nonneg_right ?_ hn'.le
      have h₁ : (∑ i, (rowResidues (S n) (y n) (T i n)).card) * e ≤ y n * e := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum fun i _ => hDA i).trans ?_
        rw [← Finset.sum_mul, Nat.mul_comm (y n)]
        exact Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast Nat.le_of_mul_le_mul_right h₁ he0)
    linarith
  have hsumA (x : ZMod e) : x ∈ sumFinset A ↔ x ≠ b := by
    have hsub : sumFinset A ⊆ Finset.univ.erase b := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hbA (h ▸ hx), Finset.mem_univ x⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, ZMod.card]
      omega)
    rw [heq, Finset.mem_erase]
    simp
  have hnestA (i j : Fin 3) (hij : t i ≤ t j) : A i ⊆ A j := by
    obtain ⟨n, hn, hTij⟩ := (hfacts.and (hnest i j hij)).exists
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hAn, -⟩ := hn
    rw [← hAn i, ← hAn j]
    exact Finset.image_subset_image (rowResidues_mono _ _ hTij)
  -- (a) The order of the target label.
  have hed : ¬ e ∣ d := fun hed => hb0 (by
    rw [← hb₀]
    exact (CharP.cast_eq_zero_iff (ZMod e) e n₀).mpr (hed.trans hd₀))
  -- (c) The deficit.
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ → ℝ,
      (fun n => ∑ i, ∑ α ∈ A i, (windowHoles (S n) (y n) e (T i n) α : ℝ)) = H := ⟨_, rfl⟩
  have hHeq : ∀ᶠ n : ℕ in (U : Filter ℕ), H n =
      (e + 1) * ((y n : ℝ) / e) - ∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ) := by
    filter_upwards [hfacts] with n hn
    obtain ⟨-, hy0, hyS, -, -, hdvd, -, -, -, -, -, hAn, -⟩ := hn
    rw [← hHdef]
    dsimp only
    have h (i : Fin 3) := sum_windowHoles (T := T i n) hyS hy0 he0 hdvd
    simp only [hAn] at h
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, hAcard, Nat.cast_div hdvd (by exact_mod_cast he0.ne')]
    push_cast
    ring
  have hHlim : Tendsto (fun n => H n / n) U (𝓝 (Y / e - δ)) := by
    have hlim := ((hy.tendsto.div_const (e : ℝ)).const_mul ((e : ℝ) + 1)).sub hDsum
    have hval : ((e : ℝ) + 1) * (Y / e) - (Y + δ) = Y / e - δ := by
      field_simp
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hHeq] with n hn
    rw [hn]
    ring
  have hZA (i : Fin 3) : windowMass P Y (t i) ≤ (A i).card * Y / e := by
    refine le_of_tendsto_of_tendsto (hDlim i)
      ((hy.tendsto.const_mul ((A i).card : ℝ)).div_const (e : ℝ)) ?_
    filter_upwards [hfacts] with n hn
    obtain ⟨hn0, -, -, -, -, -, -, -, -, -, hDA, -⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have he' : (0 : ℝ) < e := by exact_mod_cast he0
    rw [show ((A i).card : ℝ) * ((y n : ℝ) / n) / e = (A i).card * y n / e / n by ring]
    refine div_le_div_of_nonneg_right ((le_div_iff₀ he').mpr ?_) hn'.le
    exact_mod_cast hDA i
  -- (a) Order four: the target label is `2`, which `orderFour_excluded` rules out.
  have he4 : 2 ∣ d → (∀ i, 0 ≤ t i ∧ 2 * t i ≤ 1 + Y) → e ≠ 4 := by
    rintro h2 ht rfl
    have hb2 : b = 2 := by
      have h2n : 2 ∣ n₀ := h2.trans hd₀
      have hmod : ((n₀ % 4 : ℕ) : ZMod 4) = b := by rw [ZMod.natCast_mod, hb₀]
      have : n₀ % 4 = 0 ∨ n₀ % 4 = 2 := by omega
      rcases this with h | h <;> rw [h] at hmod
      · exact absurd (by simpa using hmod.symm) hb0
      · simpa using hmod.symm
    have hle := orderFour_excluded (t := t) A hA0 (by rw [hsumA, hb2]; simp) hnestA
      (fun i => by simpa using hZA i)
      (fun i => by
        have := twoSlots U S P a y Y hP hy (t i) (t i) (ht i).1 (ht i).1 (by linarith [ht i])
        linarith) hY.le
    rw [hsum] at hle
    linarith
  -- (d) Filled tails, from the height `∑ T i - 3y + 3e + e H`.
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℕ → ℝ, (fun n => ∑ i, (T i n : ℝ) - 3 * y n + 3 * e + e * H n -
      (∑ i, t i - 2 * Y - e * δ) * n) = θ := ⟨_, rfl⟩
  have hθlim : Tendsto (fun n => θ n / n) U (𝓝 0) := by
    have hTsum : Tendsto (fun n => (∑ i, (T i n : ℝ)) / n) U (𝓝 (∑ i, t i)) := by
      simp only [Finset.sum_div]
      exact tendsto_finsetSum _ fun i _ => hT i
    have hlim := ((((hTsum.sub (hy.tendsto.const_mul 3)).add (h1n.const_mul (3 * (e : ℝ)))).add
      (hHlim.const_mul (e : ℝ))).sub_const (∑ i, t i - 2 * Y - e * δ))
    have hval : ∑ i, t i - 3 * Y + 3 * e * 0 + e * (Y / e - δ) - (∑ i, t i - 2 * Y - e * δ) =
        0 := by
      field_simp
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [← hθdef]
    field_simp
  have hHφ : ∀ᶠ n : ℕ in (U : Filter ℕ), H n + 1 ≤ (y n : ℝ) / e := by
    have he' : (0 : ℝ) < e := by exact_mod_cast he0
    filter_upwards [(hHlim.add h1n).eventually
        (gt_mem_nhds (by linarith : Y / e - δ + 0 < Y / e - δ / 2)),
      (hy.tendsto.div_const (e : ℝ)).eventually
        (lt_mem_nhds (by linarith : Y / e - δ / 2 < Y / e)),
      hl (eventually_gt_atTop 0)] with n h₁ h₂ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h₃ : (H n + 1) / n < (y n : ℝ) / e / n := by
      rw [add_div, show (y n : ℝ) / e / n = y n / n / e by ring]
      linarith
    exact ((div_lt_div_iff_of_pos_right hn').mp h₃).le
  have hfill : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ z : ℕ, (z : ZMod e) ≠ b →
      (∑ i, t i - 2 * Y - e * δ) * n + θ n ≤ z → z ∈ S n := by
    filter_upwards [hfacts, hHφ] with n hn hHn z hz hzθ
    obtain ⟨-, hy0, hyS, -, -, hdvd, -⟩ := hn
    obtain ⟨α, hα, hαsum⟩ := (OpenMathAgents.mem_sumFinset_iff A _).mp ((hsumA _).mpr hz)
    choose w hw using fun i => exists_windowStart he0 (T i n) (y n) (α i)
    have hsel : (∑ i, (windowHoles (S n) (y n) e (T i n) (α i) : ℝ)) ≤ H n := by
      rw [← hHdef]
      exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
        (f := fun β => (windowHoles (S n) (y n) e (T i n) β : ℝ))
        (fun β _ => Nat.cast_nonneg _) (hα i)
    have hφ : ((y n / e : ℕ) : ℝ) = y n / e := Nat.cast_div hdvd (by exact_mod_cast he0.ne')
    refine filledTails (S n) (y n) e 3 (fun i => T i n) α w hyS he0 hdvd (Or.inr rfl) hw ?_ z
      hαsum.symm ?_
    · rw [ite_eq_right (by decide)]
      have : (∑ i, (windowHoles (S n) (y n) e (T i n) (α i) : ℝ)) + 1 ≤ ((y n / e : ℕ) : ℝ) := by
        rw [hφ]
        linarith
      exact_mod_cast this
    · have hwle : (∑ i, (w i : ℝ)) ≤ ∑ i, ((T i n : ℝ) - y n + e) :=
        Finset.sum_le_sum fun i _ => by exact_mod_cast (hw i).2.2
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hwle
      have he' : (0 : ℝ) ≤ e := Nat.cast_nonneg e
      have hsel' := mul_le_mul_of_nonneg_left hsel he'
      rw [← hθdef] at hzθ
      have key : (∑ i, (w i : ℝ)) +
          e * ∑ i, (windowHoles (S n) (y n) e (T i n) (α i) : ℝ) ≤ z := by
        linarith
      exact_mod_cast key
  -- (e) Purity.
  have hpure : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ z ∈ S n, z ≤ n → (z : ZMod e) ≠ 0 →
      (1 - ∑ i, t i + 2 * Y + e * δ) * n - θ n < z := by
    filter_upwards [hfacts, hfill] with n hn hfn z hzS hzn hz0
    obtain ⟨-, -, -, hnS, -, -, hbn, -⟩ := hn
    by_contra hle
    rw [not_lt] at hle
    apply hnS
    have hlab : ((n - z : ℕ) : ZMod e) ≠ b := by
      rw [Nat.cast_sub hzn, hbn]
      intro h
      exact hz0 (sub_eq_self.mp h)
    have hmem := hfn (n - z) hlab (by
      rw [Nat.cast_sub hzn]
      linarith)
    have := (S n).add_mem hzS hmem
    rwa [Nat.add_sub_cancel' hzn] at this
  refine ⟨e, b, A, θ, he0, (le_div_iff₀ hδ).mpr heδ, hθlim, ?_, ⟨hb0, hed, he4⟩,
    ⟨hA0, hAcard, hsumA, hnestA⟩, ⟨?_, hZA⟩, hfill, hpure⟩
  · filter_upwards [hfacts] with n hn
    obtain ⟨-, -, -, -, -, hdvd, hbn, hiff, -, -, -, hAn, -⟩ := hn
    exact ⟨hdvd, hbn, hAn, fun x => (hiff x).trans (hsumA _)⟩
  · rw [← hHdef] at hHlim
    exact hHlim

/-- **Pure triples on multiples of `d`.** A class divisible by `10` excludes the indices
`2` and `5`, the only ones below `8` with `3 ∣ e + 1`. -/
theorem pureTriple {d : ℕ} (hd10 : 10 ∣ d) : PureTripleOn d := by
  intro U S P a y Y t hP hd hy hYt h3t h6
  have hl := hP.le_atTop
  have hY := hy.pos
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, 3 * windowMass P Y t - Y = Δ := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by linarith
  have hsum3 : ∑ _i : Fin 3, t = 3 * t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  -- Equal integer cutoffs within the budget.
  obtain ⟨T, hTle, hTlim, hbudget, hnestT, -⟩ := inwardTrim U S P y Y (fun n => n) 1 3
    (fun _ => t) hP.toIsProfile hy hone (by linarith) (fun _ => by linarith)
    (by rw [hsum3]; linarith)
  have hTeq (i : Fin 3) (n : ℕ) : T i n = T 0 n :=
    le_antisymm (hnestT i 0 le_rfl n) (hnestT 0 i le_rfl n)
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, hed, -⟩, ⟨hA0, hAcard, -, hnestA⟩, ⟨hholes, -⟩, -,
      hpure⟩ := saturatedTriple d U S P a y Y Δ (fun _ => t) T hP hd hy hTlim hbudget
    (fun i j hij => Eventually.of_forall (hnestT i j hij))
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linarith) hΔ0
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  have he2 : e ≠ 2 := fun h => hed (by subst h; exact (by norm_num : 2 ∣ 10).trans hd10)
  have he5 : e ≠ 5 := fun h => hed (by subst h; exact (by norm_num : 5 ∣ 10).trans hd10)
  -- The supports coincide and have at least two nonzero labels.
  have hA (i : Fin 3) : A i = A 0 := (hnestA i 0 le_rfl).antisymm (hnestA 0 i le_rfl)
  have hcard3 : 3 * (A 0).card = e + 1 := by
    rw [Fin.sum_univ_three, hA 1, hA 2] at hAcard
    omega
  have h2 : 1 < ((A 0).erase 0).card := by
    rw [Finset.card_erase_of_mem (hA0 0)]
    omega
  obtain ⟨α₁, hα₁, α₂, hα₂, hne⟩ := Finset.one_lt_card.mp h2
  obtain ⟨hα₁0, hα₁A⟩ := Finset.mem_erase.mp hα₁
  obtain ⟨hα₂0, hα₂A⟩ := Finset.mem_erase.mp hα₂
  -- Each nonzero label lies above the purity height, so it has many holes.
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ → ℝ, (fun n => (1 - 3 * t + 2 * Y + e * Δ) * n - θ n) = L :=
    ⟨_, rfl⟩
  have hholes6 : ∀ᶠ n : ℕ in (U : Filter ℕ),
      6 * (min ((y n / e : ℕ) : ℝ) ((L n - T 0 n + y n) / e - 1) - 1) ≤
        ∑ i, ∑ α ∈ A i, (windowHoles (S n) (y n) e (T i n) α : ℝ) := by
    filter_upwards [hev, hpure] with n hevn hpn
    have hT0n : T 0 n ≤ n := by
      have h₁ := hTle 0 n
      have h₂ : t * n ≤ n := by
        have : t ≤ 1 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast h₁.trans h₂
    have hbound (α : ZMod e) (hα : α ≠ 0) :
        min ((y n / e : ℕ) : ℝ) ((L n - T 0 n + y n) / e - 1) - 1 ≤
          (windowHoles (S n) (y n) e (T 0 n) α : ℝ) := by
      refine le_windowHoles he0 hevn.1 fun z hzS hzT hzα => Or.inr ?_
      have := hpn z hzS (hzT.trans hT0n) (by rw [hzα]; exact hα)
      rw [hsum3] at this
      rw [← hLdef]
      linarith
    have hpair : (windowHoles (S n) (y n) e (T 0 n) α₁ : ℝ) +
        windowHoles (S n) (y n) e (T 0 n) α₂ ≤
          ∑ α ∈ A 0, (windowHoles (S n) (y n) e (T 0 n) α : ℝ) := by
      rw [← Finset.sum_pair (f := fun α => (windowHoles (S n) (y n) e (T 0 n) α : ℝ)) hne]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
        fun _ _ _ => Nat.cast_nonneg _
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hα₁A
      · rw [Finset.mem_singleton.mp hx]
        exact hα₂A
    rw [Fin.sum_univ_three, hA 1, hA 2, hTeq 1, hTeq 2]
    linarith [hbound α₁ hα₁0, hbound α₂ hα₂0]
  -- Normalize and pass to the limit.
  have hφlim : Tendsto (fun n => ((y n / e : ℕ) : ℝ) / n) U (𝓝 (Y / e)) := by
    refine (hy.tendsto.div_const (e : ℝ)).congr' ?_
    filter_upwards [hev] with n hevn
    rw [Nat.cast_div hevn.1 he'.ne']
    ring
  have hBlim : Tendsto (fun n => ((L n - T 0 n + y n) / e - 1) / n) U
      (𝓝 (((1 - 3 * t + 2 * Y + e * Δ) - 0 - t + Y) / e - 0)) := by
    refine (((((tendsto_const_nhds.sub hθ).sub (hTlim 0)).add hy.tendsto).div_const
      (e : ℝ)).sub h1n).congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [← hLdef]
    field_simp
  have hlim := le_of_tendsto_of_tendsto (((hφlim.min hBlim).sub h1n).const_mul 6) hholes (by
    filter_upwards [hholes6, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [min_div_div_right hn'.le, ← sub_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hn hn'.le)
  rw [sub_zero, sub_zero, sub_zero, min_div_div_right he'.le] at hlim
  have key := mul_le_mul_of_nonneg_left hlim he'.le
  rw [show (e : ℝ) * (6 * (min Y (1 - 3 * t + 2 * Y + e * Δ - t + Y) / e)) =
      6 * min Y (1 - 3 * t + 2 * Y + e * Δ - t + Y) by field_simp,
    show (e : ℝ) * (Y / e - Δ) = Y - e * Δ by field_simp] at key
  have heΔ : 0 < (e : ℝ) * Δ := by positivity
  rcases min_cases Y (1 - 3 * t + 2 * Y + e * Δ - t + Y) with ⟨hmin, -⟩ | ⟨hmin, -⟩ <;>
    rw [hmin] at key <;> linarith

/-- **Repeated-slot triples on multiples of `d`.** The class is even, and `m ≥ 4` bounds every
index other than `4` that does not divide `d`. -/
theorem repeatedSlotTriple {d m : ℕ} (hd2 : 2 ∣ d) (hm4 : 4 ≤ m)
    (hm : ∀ e : ℕ, 0 < e → ¬ e ∣ d → e ≠ 4 → m ≤ e) : RepeatedSlotTripleOn d m := by
  intro U S P a y Y t T j hP hd hy hj hat ht1 hT0 hbudget hj2 hj1t
  have hl := hP.le_atTop
  have hY := hy.pos
  have ha0 : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun n => by positivity)
  have hj1 : (1 : ℝ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
  have hj2' : (j : ℝ) ≤ 2 := by rcases hj with rfl | rfl <;> norm_num
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨δ, hδ⟩ : ∃ δ, (3 - j) * windowMass P Y T + j * windowMass P Y t - Y = δ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    have := le_max_left 0 (((1 - 2 * j) * Y + j * min Y (t - a) +
      j * (t - (1 - j * t - (3 - j) * T + 2 * Y))) / (j + 1))
    have := div_nonneg this (Nat.cast_nonneg (α := ℝ) m)
    linarith
  -- The triple: `j` copies of `t` and `3 - j` copies of `T`.
  obtain ⟨tv, htv0, htv1, htv12, htvc, htvsum, htvmass⟩ : ∃ tv : Fin 3 → ℝ, tv 0 = t ∧
      (j = 2 → tv 1 = t) ∧ (j = 1 → tv 1 = T ∧ tv 2 = T) ∧ (∀ i, tv i = t ∨ tv i = T) ∧
      ∑ i, tv i = j * t + (3 - j) * T ∧
      ∑ i, windowMass P Y (tv i) = (3 - j) * windowMass P Y T + j * windowMass P Y t := by
    rcases hj with rfl | rfl
    · refine ⟨![t, T, T], rfl, by norm_num, fun _ => ⟨rfl, rfl⟩,
        fun i => by fin_cases i <;> simp, ?_, ?_⟩ <;> simp [Fin.sum_univ_three] <;> ring
    · refine ⟨![t, t, T], rfl, fun _ => rfl, by norm_num,
        fun i => by fin_cases i <;> simp, ?_, ?_⟩ <;> simp [Fin.sum_univ_three] <;> ring
  have ht0 : 0 ≤ t := by linarith
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  obtain ⟨T', hT'le, hT'lim, hbudget', hnest', -⟩ := inwardTrim U S P y Y (fun n => n) 1 3 tv
    hP.toIsProfile hy hone (by linarith)
    (fun i => by rcases htvc i with h | h <;> rw [h] <;> assumption)
    (by rw [htvsum]; linarith)
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, hed, he4⟩, ⟨hA0, hAcard, hsumA, hnestA⟩, ⟨hholes, hZA⟩,
      -, hpure⟩ := saturatedTriple d U S P a y Y δ tv T' hP hd hy hT'lim hbudget'
    (fun i k hik => Eventually.of_forall (hnest' i k hik)) (by rw [htvmass]; linarith) hδ0
  have : NeZero e := ⟨he0.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  have hme : m ≤ e := hm e he0 hed (he4 hd2 fun i => by
    rcases htvc i with h | h <;> rw [h]
    · refine ⟨ht0, ?_⟩
      rcases hj with rfl | rfl
      · exact hj1t rfl
      · push_cast at hbudget
        linarith
    · refine ⟨hT0, ?_⟩
      rcases hj with rfl | rfl
      · push_cast at hbudget
        linarith
      · exact hj2 rfl)
  have hme' : (m : ℝ) ≤ e := by exact_mod_cast hme
  have hm0' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm4' : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hAeq (i k : Fin 3) (h : tv i = tv k) : A i = A k :=
    (hnestA i k h.le).antisymm (hnestA k i h.ge)
  have hTeq (i k : Fin 3) (h : tv i = tv k) (n : ℕ) : T' i n = T' k n :=
    le_antisymm (hnest' i k h.le n) (hnest' k i h.ge n)
  -- The slot `t` has a nonzero label.
  have hα : ∃ α ∈ A 0, α ≠ 0 := by
    by_contra hno
    push Not at hno
    have hA0card : (A 0).card ≤ 1 := Finset.card_le_one.mpr fun x hx x' hx' => by
      rw [hno x hx, hno x' hx']
    rcases hj with rfl | rfl
    · obtain ⟨h1T, h2T⟩ := htv12 rfl
      have hA12 : A 1 = A 2 := hAeq 1 2 (by rw [h1T, h2T])
      have hA0c : (A 0).card = 1 := le_antisymm hA0card (Finset.card_pos.mpr ⟨0, hA0 0⟩)
      rw [Fin.sum_univ_three, hA0c, ← hA12] at hAcard
      have hbC : b ∉ A 1 + A 1 := by
        intro hb
        obtain ⟨c₁, hc₁, c₂, hc₂, hc⟩ := Finset.mem_add.mp hb
        have : b ∈ sumFinset A := (OpenMathAgents.mem_sumFinset_iff A b).mpr
          ⟨![0, c₁, c₂], fun i => by fin_cases i; exacts [hA0 0, hc₁, hA12 ▸ hc₂],
            by simp [Fin.sum_univ_three, hc]⟩
        exact (hsumA b).mp this rfl
      obtain ⟨n, hn, hdn⟩ := (hev.and hd).exists
      have := (halfWordZMod e n (A 1) (by rw [hn.2.1]; exact hbC)).2 ⟨(A 1).card, by omega⟩
        (even_iff_two_dvd.mpr (hd2.trans hdn))
      omega
    · have hZt : windowMass P Y t ≤ Y / e := by
        have := hZA 0
        rw [htv0] at this
        refine this.trans (div_le_div_of_nonneg_right ?_ he'.le)
        have : ((A 0).card : ℝ) ≤ 1 := by exact_mod_cast hA0card
        nlinarith
      have hTT := twoSlots U S P a y Y hP hy T T hT0 hT0 (by linarith [hj2 rfl])
      have : Y / e ≤ Y / m := div_le_div_of_nonneg_left hY.le hm0' hme'
      have : Y / m ≤ Y / 4 := div_le_div_of_nonneg_left hY.le (by norm_num) hm4'
      norm_num at hδ
      linarith
  obtain ⟨α, hαA, hα0⟩ := hα
  -- Hole counts for the labels `0` and `α` of the `t` slots.
  have hT0n (n : ℕ) : T' 0 n ≤ n := by
    have h₁ := hT'le 0 n
    rw [htv0] at h₁
    have h₂ : t * n ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast h₁.trans h₂
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, 1 - (j * t + (3 - j) * T) + 2 * Y + e * δ = c := ⟨_, rfl⟩
  have hjholes : ∀ᶠ n : ℕ in (U : Filter ℕ),
      j * (max 0 (min ((y n / e : ℕ) : ℝ)
          (((leastPositive (S n) : ℝ) - 1 - T' 0 n + y n) / e - 1) - 1) +
        (min ((y n / e : ℕ) : ℝ) ((c * n - θ n - T' 0 n + y n) / e - 1) - 1)) ≤
        ∑ i, ∑ β ∈ A i, (windowHoles (S n) (y n) e (T' i n) β : ℝ) := by
    filter_upwards [hev, hpure] with n hevn hpn
    have h₀ : max 0 (min ((y n / e : ℕ) : ℝ)
        (((leastPositive (S n) : ℝ) - 1 - T' 0 n + y n) / e - 1) - 1) ≤
          (windowHoles (S n) (y n) e (T' 0 n) 0 : ℝ) := by
      refine max_le (Nat.cast_nonneg _) (le_windowHoles he0 hevn.1 fun z hzS _ _ => ?_)
      by_cases hz : z = 0
      · exact Or.inl hz
      · refine Or.inr ?_
        have : leastPositive (S n) ≤ z := Nat.sInf_le ⟨Nat.pos_of_ne_zero hz, hzS⟩
        have : (leastPositive (S n) : ℝ) ≤ z := by exact_mod_cast this
        linarith
    have h₁ : min ((y n / e : ℕ) : ℝ) ((c * n - θ n - T' 0 n + y n) / e - 1) - 1 ≤
        (windowHoles (S n) (y n) e (T' 0 n) α : ℝ) := by
      refine le_windowHoles he0 hevn.1 fun z hzS hzT hzα => Or.inr ?_
      have := hpn z hzS (hzT.trans (hT0n n)) (by rw [hzα]; exact hα0)
      rw [htvsum, hcdef] at this
      linarith
    have hpair : (windowHoles (S n) (y n) e (T' 0 n) 0 : ℝ) +
        windowHoles (S n) (y n) e (T' 0 n) α ≤
          ∑ β ∈ A 0, (windowHoles (S n) (y n) e (T' 0 n) β : ℝ) := by
      rw [← Finset.sum_pair (f := fun β => (windowHoles (S n) (y n) e (T' 0 n) β : ℝ))
        hα0.symm]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
        fun _ _ _ => Nat.cast_nonneg _
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hA0 0
      · rw [Finset.mem_singleton.mp hx]
        exact hαA
    have hnn (i : Fin 3) : 0 ≤ ∑ β ∈ A i, (windowHoles (S n) (y n) e (T' i n) β : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hslots : (j : ℝ) * ∑ β ∈ A 0, (windowHoles (S n) (y n) e (T' 0 n) β : ℝ) ≤
        ∑ i, ∑ β ∈ A i, (windowHoles (S n) (y n) e (T' i n) β : ℝ) := by
      rw [Fin.sum_univ_three]
      rcases hj with rfl | rfl
      · push_cast
        linarith [hnn 1, hnn 2]
      · rw [hAeq 1 0 (by rw [htv1 rfl, htv0]), hTeq 1 0 (by rw [htv1 rfl, htv0])]
        push_cast
        linarith [hnn 2]
    have hj0 : (0 : ℝ) ≤ j := by linarith
    nlinarith
  -- Pass to the limit.
  have hφlim : Tendsto (fun n => ((y n / e : ℕ) : ℝ) / n) U (𝓝 (Y / e)) := by
    refine (hy.tendsto.div_const (e : ℝ)).congr' ?_
    filter_upwards [hev] with n hevn
    rw [Nat.cast_div hevn.1 he'.ne']
    ring
  have hB₀lim : Tendsto (fun n => (((leastPositive (S n) : ℝ) - 1 - T' 0 n + y n) / e - 1) / n)
      U (𝓝 ((a - 0 - t + Y) / e - 0)) := by
    have hT0lim := hT'lim 0
    rw [htv0] at hT0lim
    refine ((((hP.scale.sub h1n).sub hT0lim).add hy.tendsto).div_const (e : ℝ)).sub h1n
      |>.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hBαlim : Tendsto (fun n => ((c * n - θ n - T' 0 n + y n) / e - 1) / n)
      U (𝓝 ((c - 0 - t + Y) / e - 0)) := by
    have hT0lim := hT'lim 0
    rw [htv0] at hT0lim
    refine ((((tendsto_const_nhds.sub hθ).sub hT0lim).add hy.tendsto).div_const (e : ℝ)).sub h1n
      |>.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hlim := le_of_tendsto_of_tendsto
    ((((tendsto_const_nhds (x := (0 : ℝ))).max ((hφlim.min hB₀lim).sub h1n)).add
      ((hφlim.min hBαlim).sub h1n)).const_mul (j : ℝ)) hholes (by
    filter_upwards [hjholes, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [min_div_div_right hn'.le, min_div_div_right hn'.le, ← sub_div, ← sub_div,
      show (0 : ℝ) = 0 / n by simp, max_div_div_right hn'.le, ← add_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hn hn'.le)
  simp only [sub_zero] at hlim
  rw [min_div_div_right he'.le, min_div_div_right he'.le,
    show (0 : ℝ) = 0 / e by simp, max_div_div_right he'.le, ← add_div, mul_div_assoc',
    div_le_iff₀ he', sub_mul, div_mul_cancel₀ _ he'.ne'] at hlim
  -- The label `0` contributes `Y - min(Y, t - a)`.
  have hM₀ : max 0 (min Y (a - t + Y)) = Y - min Y (t - a) := by
    rcases le_total Y (t - a) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  rw [hM₀] at hlim
  have hW : min Y (t - a) ≤ Y := min_le_left _ _
  have hj0 : (0 : ℝ) ≤ j := by linarith
  rcases min_cases Y (c - t + Y) with ⟨hmin, -⟩ | ⟨hmin, hle⟩ <;> rw [hmin] at hlim
  · have : (j : ℝ) * Y ≤ j * (Y - min Y (t - a) + Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hj0
    have : (0 : ℝ) < e * δ := by positivity
    nlinarith
  · have hR : (e : ℝ) * δ ≤ ((1 - 2 * j) * Y + j * min Y (t - a) +
        j * (t - (1 - j * t - (3 - j) * T + 2 * Y))) / (j + 1) := by
      rw [le_div_iff₀ (by linarith), ← hcdef] at *
      rw [← hcdef] at hlim
      linarith
    have := le_max_right 0 (((1 - 2 * j) * Y + j * min Y (t - a) +
      j * (t - (1 - j * t - (3 - j) * T + 2 * Y))) / (j + 1))
    have : (m : ℝ) * δ ≤ e * δ := mul_le_mul_of_nonneg_right hme' hδ0.le
    have : δ ≤ max 0 (((1 - 2 * j) * Y + j * min Y (t - a) +
        j * (t - (1 - j * t - (3 - j) * T + 2 * Y))) / (j + 1)) / m := by
      rw [le_div_iff₀ hm0']
      linarith
    linarith

/-- On multiples of `210` every index other than `4` that does not divide the class is at
least `8`. -/
theorem eight_le_of_not_dvd_210 {e : ℕ} (he : 0 < e) (hd : ¬ e ∣ 210) (h4 : e ≠ 4) : 8 ≤ e := by
  by_contra h
  interval_cases e <;> omega

/-- On multiples of `30` every index other than `4` that does not divide the class is at
least `7`. -/
theorem seven_le_of_not_dvd_30 {e : ℕ} (he : 0 < e) (hd : ¬ e ∣ 30) (h4 : e ≠ 4) : 7 ≤ e := by
  by_contra h
  interval_cases e <;> omega

end Erdos361.T3
