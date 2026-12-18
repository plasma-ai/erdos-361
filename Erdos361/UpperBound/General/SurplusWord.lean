module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Words of any length with positive surplus

`Shared.saturatedTriple` fixes the stabilizer index of a budgeted triple whose window masses
exceed the period scale. The same argument works for a word of `h ≥ 2` cutoffs: if the masses
sum to more than `Y`, Kneser's theorem in the stabilizer quotient gives `e (Σ - Y) ≤ (h - 2) Y`
at each target, so along the ultrafilter the index, the target label and the label supports are
eventually constant. The supports contain zero, nest with the cutoffs, have aperiodic sum
missing the target label, and total rank at most `e + h - 2`; the window masses are at most
`|Γ_i| Y / e`. The five-slot word uses this bound. -/

@[expose] public section

open Filter Topology

open scoped Pointwise

namespace Erdos361

open Shared
open OpenMathAgents (sumFinset)

/-- **Words with positive surplus.** On eventual multiples of 420, take an actual period `y`
of scale `Y` and `h ≥ 2` cutoffs `T i n / n → t i` within the budget `Σ T i n + 1 ≤ n + y n`,
nested with their limits. If `Σ Z_Y(t i) > Y`, there are an order `e ≥ 8`, a nonzero target
label `b` and supports `Γ i ∋ 0` modulo `e` that are eventually the label supports of the
rows, with `e ∣ y n` and `n ≡ b`. Their sum is aperiodic and misses `b`, their ranks total at
most `e + h - 2`, they nest with the cutoffs, and `Z_Y(t i) ≤ |Γ i| Y / e`. -/
theorem surplusWord {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {y : ℕ → ℕ} {Y : ℝ}
    (hy : IsActualPeriod U S y Y) {h : ℕ} (hh : 2 ≤ h) {t : Fin h → ℝ} {T : Fin h → ℕ → ℕ}
    (hT : ∀ i, Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (t i)))
    (hbudget : ∀ᶠ n in U, ∑ i, T i n + 1 ≤ n + y n)
    (hnest : ∀ i j, t i ≤ t j → ∀ᶠ n in U, T i n ≤ T j n)
    (hsum : Y < ∑ i, windowMass P Y (t i)) :
    ∃ (e : ℕ) (b : ZMod e) (A : Fin h → Finset (ZMod e)), 8 ≤ e ∧ b ≠ 0 ∧
      (∀ᶠ n in U, e ∣ y n ∧ (n : ZMod e) = b ∧
        ∀ i, (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e) =
          A i) ∧
      (∀ i, (0 : ZMod e) ∈ A i) ∧ b ∉ sumFinset A ∧ Aperiodic (sumFinset A) ∧
      ∑ i, (A i).card + 2 ≤ e + h ∧ (∀ i j, t i ≤ t j → A i ⊆ A j) ∧
      ∀ i, windowMass P Y (t i) ≤ (A i).card * Y / e := by
  classical
  have hl := hP.le_atTop
  have hY := hy.pos
  set δ := ∑ i, windowMass P Y (t i) - Y with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  -- The good targets.
  have hgood : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ 0 < y n ∧ y n ∈ S n ∧ n ∉ S n ∧ 420 ∣ n ∧
      ∑ i, T i n + 1 ≤ n + y n := by
    filter_upwards [hl (eventually_gt_atTop 0), hy.tendsto.eventually (lt_mem_nhds hY), hy.mem,
      hP.omits, h420, hbudget] with n hn hyn hyS hnS h420n hb
    refine ⟨hn, Nat.pos_of_ne_zero fun h0 => ?_, hyS, hnS, h420n, hb⟩
    rw [h0, Nat.cast_zero, zero_div] at hyn
    exact lt_irrefl 0 hyn
  -- The projected prefixes and their total.
  have hDlim (i : Fin h) := projectedPrefixLimit U S P y Y hP.toIsProfile hy (T i) (t i) (hT i)
  have hDsum : Tendsto (fun n => (∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ)) / n) U
      (𝓝 (Y + δ)) := by
    rw [show Y + δ = ∑ i, windowMass P Y (t i) by simp only [δ]; ring]
    simp only [Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => hDlim i
  -- Word omission at each good target.
  have hmiss : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) := by
    filter_upwards [hgood] with n hn
    obtain ⟨-, hy0, hyS, hnS, -, hb⟩ := hn
    exact wordOmission (S n) n (y n) h (fun i => T i n) hnS hyS hy0 hb
  -- Kneser's theorem in the stabilizer quotient at each target.
  have hK : ∀ n, ∃ e' : ℕ, 0 < y n → e' ∣ y n ∧ 0 < e' ∧
      (∀ x : ZMod (y n), x ∈ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) ↔
        (x.cast : ZMod e') ∈ sumFinset (fun i =>
          (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e'))) ∧
      Aperiodic (sumFinset (fun i =>
          (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e'))) ∧
      ((n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) →
        ∑ i, ((rowResidues (S n) (y n) (T i n)).image
          (ZMod.cast : ZMod (y n) → ZMod e')).card + 2 ≤ e' + h) ∧
      ∀ i, (rowResidues (S n) (y n) (T i n)).card * e' ≤
        ((rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e')).card *
          y n := by
    intro n
    by_cases hy0 : 0 < y n
    · have : NeZero (y n) := ⟨hy0.ne'⟩
      obtain ⟨e', hdvd, he', hiff, hap, -, hmissK, hDA⟩ := kneserZModQuotient (y n) h
        (fun i => rowResidues (S n) (y n) (T i n)) (by omega)
        (fun i => ⟨0, zero_mem_rowResidues _ _ _⟩)
      exact ⟨e', fun _ => ⟨hdvd, he', hiff, hap, hmissK _, hDA⟩⟩
    · exact ⟨0, fun h => absurd h hy0⟩
  choose E hE using hK
  -- The index is bounded, so eventually constant.
  have hEineq : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (E n : ℝ) * ∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ) ≤
        (E n + (h - 2 : ℕ)) * y n := by
    filter_upwards [hgood, hmiss] with n hn hmn
    obtain ⟨-, -, -, -, hmissK, hDA⟩ := hE n hn.2.1
    have h₁ : (∑ i, (rowResidues (S n) (y n) (T i n)).card) * E n ≤ (E n + (h - 2)) * y n := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun i _ => hDA i).trans ?_
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (by have := hmissK hmn; omega)
    have h₂ : ((∑ i, (rowResidues (S n) (y n) (T i n)).card : ℕ) : ℝ) * E n ≤
        (E n + (h - 2 : ℕ)) * y n := by exact_mod_cast h₁
    push_cast at h₂
    linarith
  have hEbound : ∀ᶠ n : ℕ in (U : Filter ℕ),
      E n ≤ ⌈4 * (h - 2 : ℕ) * (Y + δ / 4) / δ⌉₊ := by
    filter_upwards [hEineq, hDsum.eventually (lt_mem_nhds (by linarith : Y + δ / 2 < Y + δ)),
      hy.tendsto.eventually (gt_mem_nhds (by linarith : Y < Y + δ / 4)), hgood]
      with n hEn hDn hyn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
    rw [lt_div_iff₀ hn'] at hDn
    rw [div_lt_iff₀ hn'] at hyn
    have hh0 : (0 : ℝ) ≤ (h - 2 : ℕ) := Nat.cast_nonneg _
    have h₀ : (E n : ℝ) * (δ / 4 * n) ≤
        E n * (∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ) - y n) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h₁ : (E n : ℝ) * (δ / 4) * n ≤ (h - 2 : ℕ) * (Y + δ / 4) * n := by
      have : ((h - 2 : ℕ) : ℝ) * y n ≤ (h - 2 : ℕ) * ((Y + δ / 4) * n) :=
        mul_le_mul_of_nonneg_left hyn.le hh0
      nlinarith
    have h₂ := le_of_mul_le_mul_right h₁ hn'
    have h₃ : (E n : ℝ) ≤ 4 * (h - 2 : ℕ) * (Y + δ / 4) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    exact Nat.cast_le.mp (h₃.trans (Nat.le_ceil _))
  obtain ⟨e, -, hEc⟩ := boundedEventuallyConst U E _ hEbound
  have he0 : 0 < e := by
    obtain ⟨n, hn, hEn⟩ := (hgood.and hEc).exists
    exact hEn ▸ (hE n hn.2.1).2.1
  have : NeZero e := ⟨he0.ne'⟩
  -- The target label is eventually constant.
  obtain ⟨r, -, hrc⟩ := boundedEventuallyConst U (fun n => n % e) e
    (Eventually.of_forall fun n => (Nat.mod_lt _ he0).le)
  obtain ⟨b, hbdef⟩ : ∃ b : ZMod e, (r : ZMod e) = b := ⟨_, rfl⟩
  have hb : ∀ᶠ n : ℕ in (U : Filter ℕ), (n : ZMod e) = b := by
    filter_upwards [hrc] with n hrn
    rw [← hbdef, ← ZMod.natCast_mod n e]
    exact congrArg Nat.cast hrn
  -- So are the label supports.
  have hAex (i : Fin h) : ∃ A : Finset (ZMod e), ∀ᶠ n : ℕ in (U : Filter ℕ),
      (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e) = A :=
    Shared.exists_eventually_eq_of_finite U _
  choose A hA using hAex
  -- The facts at the targets where the index, the label and the supports are constant.
  have hfacts : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ 0 < y n ∧ 420 ∣ n ∧
      e ∣ y n ∧ (n : ZMod e) = b ∧
      (∀ x : ZMod (y n), x ∈ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) ↔
        (x.cast : ZMod e) ∈ sumFinset A) ∧
      Aperiodic (sumFinset A) ∧ ∑ i, (A i).card + 2 ≤ e + h ∧
      (∀ i, (rowResidues (S n) (y n) (T i n)).card * e ≤ (A i).card * y n) ∧
      (∀ i, (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e) = A i) ∧
      (n : ZMod (y n)) ∉ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) := by
    filter_upwards [hgood, hmiss, hEc, hb, eventually_all.mpr hA] with n hn hmn hEn hbn hAn
    obtain ⟨hn0, hy0, -, -, h420n, -⟩ := hn
    obtain ⟨hdvd, -, hiff, hap, hmissK, hDA⟩ := hE n hy0
    rw [hEn] at hdvd hiff hap hmissK hDA
    simp only [hAn] at hiff hap hmissK hDA
    exact ⟨hn0, hy0, h420n, hdvd, hbn, hiff, hap, hmissK hmn, hDA, hAn, hmn⟩
  obtain ⟨n₀, hn₀⟩ := hfacts.exists
  obtain ⟨-, -, h420₀, hdvd₀, hb₀, hiff₀, hap₀, hle₀, -, hAn₀, hmn₀⟩ := hn₀
  have hbA : b ∉ sumFinset A := by
    intro hbA
    apply hmn₀
    rw [hiff₀, ZMod.cast_natCast hdvd₀, hb₀]
    exact hbA
  have hA0 (i : Fin h) : (0 : ZMod e) ∈ A i := by
    rw [← hAn₀ i]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hbA ((OpenMathAgents.mem_sumFinset_iff A 0).mpr ⟨fun _ => 0, hA0, by simp⟩)
  have hnestA (i j : Fin h) (hij : t i ≤ t j) : A i ⊆ A j := by
    obtain ⟨n, hn, hTij⟩ := (hfacts.and (hnest i j hij)).exists
    obtain ⟨-, -, -, -, -, -, -, -, -, hAn, -⟩ := hn
    rw [← hAn i, ← hAn j]
    exact Finset.image_subset_image (rowResidues_mono _ _ hTij)
  have he8 : 8 ≤ e := by
    by_contra h8
    have key : ∀ m < 8, 0 < m → m ∣ 420 := by decide
    apply hb0
    rw [← hb₀]
    exact (CharP.cast_eq_zero_iff (ZMod e) e n₀).mpr
      ((key e (by omega) he0).trans h420₀)
  have hZA (i : Fin h) : windowMass P Y (t i) ≤ (A i).card * Y / e := by
    refine le_of_tendsto_of_tendsto (hDlim i)
      ((hy.tendsto.const_mul ((A i).card : ℝ)).div_const (e : ℝ)) ?_
    filter_upwards [hfacts] with n hn
    obtain ⟨hn0, -, -, -, -, -, -, -, hDA, -⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have he' : (0 : ℝ) < e := by exact_mod_cast he0
    rw [show ((A i).card : ℝ) * ((y n : ℝ) / n) / e = (A i).card * y n / e / n by ring]
    refine div_le_div_of_nonneg_right ((le_div_iff₀ he').mpr ?_) hn'.le
    exact_mod_cast hDA i
  refine ⟨e, b, A, he8, hb0, ?_, hA0, hbA, hap₀, hle₀, hnestA, hZA⟩
  filter_upwards [hfacts] with n hn
  exact ⟨hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.1⟩

end Erdos361
