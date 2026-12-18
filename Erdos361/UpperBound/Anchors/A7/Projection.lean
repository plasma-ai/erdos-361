module

public import Erdos361.UpperBound.Rows.Row13.LargeFinite
public import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.T3.Reflect
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # The projection modulo twice the least member

For anchor A7 on `s/3 ≤ a ≤ 3s/8`, the positive prefix through `E` projects to `ℤ/(2x)`. Its
triple misses the target, so Kneser's theorem gives a quotient of order `e` dividing `2x` and
missing `n`, whose support `C` has `3|C| ≤ e + 1`. Physical counting charges each label of `C`
once per step `e` in `[x, E]`. At order five the support is `{0, r}`, and the class `r` pairs
its double sumset by reflection in `n`. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.A7

/-- The residue modulo `e ∣ y` of a member through `E` lies in the projected support. -/
theorem mem_largeSupport {S : AddSubmonoid ℕ} {y E e z : ℕ} (he : e ∣ y) (hz : z ∈ S)
    (hzE : z ≤ E) : (z : ZMod e) ∈ Row13.largeSupport S y E e :=
  Finset.mem_image.mpr ⟨(z : ZMod y), natCast_mem_rowResidues hz hzE, ZMod.cast_natCast he z⟩

/-- **Triple projection modulo `2x`.** If `3E < n + 2x`, the stabilizer quotient of the triple
of the projected prefix has an order `e ∣ 2x` missing `n`, the target misses the triple of the
support `C`, and `3|C| ≤ e + 1`. The projected prefix has at most `|C| (2x) / e` residues. -/
theorem triple_projection {S : AddSubmonoid ℕ} {n x E : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hn : n ∉ S) (hbudget : 3 * E < n + 2 * x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ 2 * x ∧ ¬ e ∣ n ∧ (0 : ZMod e) ∈ Row13.largeSupport S (2 * x) E e ∧
      (n : ZMod e) ∉ Row13.largeSupport S (2 * x) E e + Row13.largeSupport S (2 * x) E e +
        Row13.largeSupport S (2 * x) E e ∧
      3 * (Row13.largeSupport S (2 * x) E e).card ≤ e + 1 ∧
      (rowResidues S (2 * x) E).card * e ≤
        (Row13.largeSupport S (2 * x) E e).card * (2 * x) := by
  classical
  have h2x : 0 < 2 * x := by omega
  have : NeZero (2 * x) := ⟨h2x.ne'⟩
  have h2S : 2 * x ∈ S := by
    rw [two_mul]
    exact S.add_mem hxS hxS
  let T : Fin 3 → ℕ := ![E, E, E]
  let D (i : Fin 3) := rowResidues S (2 * x) (T i)
  have hT : ∑ i, T i + 1 ≤ n + 2 * x := by
    simp only [T, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    omega
  have hmiss : (n : ZMod (2 * x)) ∉ OpenMathAgents.sumFinset D :=
    Shared.wordOmission S n (2 * x) 3 T hn h2S h2x hT
  obtain ⟨e, hex, hep, hiff, -, -, hrank, hcap⟩ :=
    Shared.kneserZModQuotient (2 * x) 3 D (by decide) fun _ => ⟨0, zero_mem_rowResidues _ _ _⟩
  let C := Row13.largeSupport S (2 * x) E e
  have hfun : (fun i => (D i).image (ZMod.cast : ZMod (2 * x) → ZMod e)) = ![C, C, C] := by
    funext i; fin_cases i <;> rfl
  have hmiss' := hmiss
  rw [hiff, ZMod.cast_natCast hex n, hfun] at hmiss'
  change (n : ZMod e) ∉ ((0 + C) + C) + C at hmiss'
  rw [zero_add] at hmiss'
  have hC0 : (0 : ZMod e) ∈ C := by
    simpa using mem_largeSupport (E := E) hex S.zero_mem (Nat.zero_le E)
  have hent : ¬ e ∣ n := by
    intro h
    apply hmiss'
    rw [(ZMod.natCast_eq_zero_iff n e).mpr h]
    simpa using Finset.add_mem_add (Finset.add_mem_add hC0 hC0) hC0
  have hr := hrank n hmiss
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hr
  change C.card + (C.card + C.card) + 2 ≤ e + 3 at hr
  have h3 : 3 * C.card ≤ e + 1 := by omega
  exact ⟨e, hep, hex, hent, hC0, hmiss', h3, hcap 0⟩

/-- **Physical count.** Each label of the support has at most one member per step `e` in
`[x, E]`, where `x` is the least positive member. -/
theorem prefix_card_mul_le {S : AddSubmonoid ℕ} {y E e : ℕ} (he : 0 < e) (hey : e ∣ y) :
    semigroupPrefixCard S E * e ≤
      (Row13.largeSupport S y E e).card * (E - leastPositive S + e) := by
  classical
  let C := Row13.largeSupport S y E e
  let X := prefixMembers S E
  have hX : ∀ z ∈ X, (z : ZMod e) ∈ C := fun z hz =>
    mem_largeSupport hey (mem_prefixMembers.mp hz).2 (mem_prefixMembers.mp hz).1.2
  rw [← card_prefixMembers]
  change X.card * e ≤ C.card * _
  rw [Finset.card_eq_sum_card_fiberwise hX, Finset.sum_mul]
  have hf (r : ZMod e) (_ : r ∈ C) :
      (X.filter (fun z : ℕ => (z : ZMod e) = r)).card * e ≤ E - leastPositive S + e := by
    rw [Nat.mul_comm]
    apply card_mul_le_of_same_label he _ r
    intro z hz
    obtain ⟨hzX, hzr⟩ := Finset.mem_filter.mp hz
    exact ⟨leastPositive_le_of_mem_prefixMembers hzX, (mem_prefixMembers.mp hzX).1.2, hzr⟩
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_sum hf

/-- Two labels modulo five whose triples miss a nonzero class leave it at four times the
nonzero label. -/
private theorem orderFive_target (r m : ZMod 5) (hr : r ≠ 0) (h0 : m ≠ 0) (h1 : m ≠ r)
    (h2 : m ≠ r + r) (h3 : m ≠ r + r + r) : m = (r + r) + (r + r) := by
  have key : ∀ r m : ZMod 5, r = 0 ∨ m = 0 ∨ m = r ∨ m = r + r ∨ m = r + r + r ∨
      m = (r + r) + (r + r) := by decide
  rcases key r m with h | h | h | h | h | h
  exacts [absurd h hr, absurd h h0, absurd h h1, absurd h h2, absurd h h3, h]

/-- **Order five.** If the support modulo five has at most two labels, contains `0`, and its
triple misses `n`, then the zero class costs its width and the other class pairs its double
sumset by reflection in `n`: `20 |X| + min(2x, n - 2E) ≤ 4(E - x + 5) + max(2E, n - 2x) + 15`. -/
theorem orderFive_bound {S : AddSubmonoid ℕ} {n E : ℕ} (hn : n ∉ S)
    (hxE : leastPositive S ≤ E) (h2E : 2 * E ≤ n) (C : Finset (ZMod 5))
    (hC : ∀ z ∈ prefixMembers S E, (z : ZMod 5) ∈ C) (h0 : (0 : ZMod 5) ∈ C)
    (hcard : C.card ≤ 2) (hmiss : (n : ZMod 5) ∉ C + C + C) :
    20 * semigroupPrefixCard S E + min (2 * leastPositive S) (n - 2 * E) ≤
      4 * (E - leastPositive S + 5) + max (2 * E) (n - 2 * leastPositive S) + 15 := by
  classical
  let X := prefixMembers S E
  let P₀ := X.filter (fun z : ℕ => (z : ZMod 5) = 0)
  have hP₀ : 5 * P₀.card ≤ E - leastPositive S + 5 := card_mul_le_of_same_label (by norm_num) P₀ 0
    (fun z hz => ⟨leastPositive_le_of_mem_prefixMembers (Finset.mem_filter.mp hz).1,
      (mem_prefixMembers.mp (Finset.mem_filter.mp hz).1).1.2, (Finset.mem_filter.mp hz).2⟩)
  have hcardX : semigroupPrefixCard S E = X.card := (card_prefixMembers S E).symm
  have hminmax : min (2 * leastPositive S) (n - 2 * E) ≤ max (2 * E) (n - 2 * leastPositive S) :=
    (min_le_left _ _).trans ((by omega : 2 * leastPositive S ≤ 2 * E).trans (le_max_left _ _))
  by_cases hr : ∃ r ∈ C, r ≠ 0
  · obtain ⟨r, hrC, hr0⟩ := hr
    have hCsub (c : ZMod 5) (hc : c ∈ C) : c = 0 ∨ c = r := by
      by_contra! h
      have h3 : ({0, r, c} : Finset (ZMod 5)).card = 3 :=
        Finset.card_eq_three.mpr ⟨0, r, c, Ne.symm hr0, Ne.symm h.1, fun h' => h.2 h'.symm, rfl⟩
      have hsub : ({0, r, c} : Finset (ZMod 5)) ⊆ C := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      omega
    have hn4 : (n : ZMod 5) = (r + r) + (r + r) := by
      apply orderFive_target r _ hr0 <;> intro h <;> apply hmiss <;> rw [h]
      · simpa using Finset.add_mem_add (Finset.add_mem_add h0 h0) h0
      · simpa using Finset.add_mem_add (Finset.add_mem_add hrC h0) h0
      · simpa using Finset.add_mem_add (Finset.add_mem_add hrC hrC) h0
      · exact Finset.add_mem_add (Finset.add_mem_add hrC hrC) hrC
    let Pr := X.filter (fun z : ℕ => (z : ZMod 5) = r)
    have hsplit : X.card ≤ P₀.card + Pr.card := by
      refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_union_le P₀ Pr)
      rcases hCsub _ (hC z hz) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h⟩)
    rcases Pr.eq_empty_or_nonempty with hPr | hPr
    · rw [hPr, Finset.card_empty] at hsplit
      omega
    have hgrowth := Shared.sumsetGrowth 2 ![Pr, Pr] (by norm_num) fun i => by
      fin_cases i <;> exact hPr
    rw [Fin.sum_univ_two] at hgrowth
    change Pr.card + Pr.card ≤ (0 + Pr + Pr).card + 1 at hgrowth
    rw [zero_add] at hgrowth
    have hrefl := card_le_of_reflect (e := 5) (c := r + r) (u := 2 * leastPositive S) (v := 2 * E)
      (by norm_num) hn (by omega) h2E hn4 (Pr + Pr) (by
        intro z hz
        obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
        obtain ⟨hpX, hpr⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqX, hqr⟩ := Finset.mem_filter.mp hq
        have hp₁ := leastPositive_le_of_mem_prefixMembers hpX
        have hq₁ := leastPositive_le_of_mem_prefixMembers hqX
        have hp₂ := (mem_prefixMembers.mp hpX).1.2
        have hq₂ := (mem_prefixMembers.mp hqX).1.2
        refine ⟨S.add_mem (mem_prefixMembers.mp hpX).2 (mem_prefixMembers.mp hqX).2, by omega,
          by omega, ?_⟩
        rw [Nat.cast_add, hpr, hqr])
    omega
  · push Not at hr
    have hsub : X ⊆ P₀ := fun z hz => Finset.mem_filter.mpr ⟨hz, hr _ (hC z hz)⟩
    have := Finset.card_le_card hsub
    omega

end Erdos361.A7
