module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Ranks of the Hall route's mixed word -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

open OpenMathAgents (sumFinset)

/-- The iterated sumset of a family is its finite sum. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- Kneser's bound for the sum of two families with an aperiodic total. -/
private theorem sum_card_append {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {j k : ℕ} (A : Fin j → Finset G) (B : Fin k → Finset G) (hjk : 1 ≤ j + k)
    (hA : ∀ i, (A i).Nonempty) (hB : ∀ i, (B i).Nonempty)
    (hap : Aperiodic ((∑ i, A i) + ∑ i, B i)) :
    (∑ i, (A i).card) + ∑ i, (B i).card ≤ ((∑ i, A i) + ∑ i, B i).card + (j + k - 1) := by
  have hsum : sumFinset (Fin.append A B) = (∑ i, A i) + ∑ i, B i := by
    simp only [sumFinset_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hne (i : Fin (j + k)) : (Fin.append A B i).Nonempty := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using hA i
    · simpa only [Fin.append_right] using hB i
  have h := Shared.sum_card_le_of_aperiodic hjk (Fin.append A B) hne (by simpa [hsum] using hap)
  simpa only [hsum, Fin.sum_univ_add, Fin.append_left, Fin.append_right] using h

/-- Kneser's bound for two sets with an aperiodic sumset. -/
private theorem card_add_card_le_of_aperiodic {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : Aperiodic (A + B)) :
    A.card + B.card ≤ (A + B).card + 1 := by
  simpa using sum_card_append (fun _ : Fin 1 => A) (fun _ : Fin 1 => B) (by omega)
    (fun _ => hA) (fun _ => hB) (by simpa using h)

/-- Every multiple of a set containing zero contains zero. -/
private theorem zero_mem_nsmul {G : Type} [AddCommGroup G] [DecidableEq G]
    {C : Finset G} (hC : (0 : G) ∈ C) (m : ℕ) : (0 : G) ∈ m • C := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul]
    exact Finset.mem_add.mpr ⟨0, ih, 0, hC, zero_add 0⟩

/-- A set whose double sumset omits an even target fills at most half the group. -/
private theorem reflection_card {e n : ℕ} [NeZero e] (hn : Even n) {X : Finset (ZMod e)}
    (hmiss : (n : ZMod e) ∉ X + X) : 2 * X.card + (2 - e % 2) ≤ e := by
  obtain ⟨hodd, heven⟩ := Shared.halfWordZMod e n X hmiss
  rcases Nat.even_or_odd e with he | ho
  · have h := heven he hn
    have hmod : e % 2 = 0 := Nat.even_iff.mp he
    omega
  · have h := hodd ho
    have hmod : e % 2 = 1 := Nat.odd_iff.mp ho
    omega

/-- Ordinary Kneser and reflection give the mixed ranks in the actual quotient.
Equality in the ordinary Kneser bound also forces minimal doubling of the full support. -/
theorem mixed_ranks {e n h : ℕ} [NeZero e] {C₀ Cⱼ : Finset (ZMod e)} (hn : Even n)
    (hzero : 0 ∈ Cⱼ) (hsub : Cⱼ ⊆ C₀)
    (hap : Aperiodic ((4 : ℕ) • C₀ + h • Cⱼ))
    (hmiss : (n : ZMod e) ∉ (4 : ℕ) • C₀ + h • Cⱼ) :
    Aperiodic (C₀ + C₀) ∧ Cⱼ.card ≤ C₀.card ∧
      4 * C₀.card + h * Cⱼ.card ≤ e + h + 2 ∧
      4 * C₀.card + (2 - e % 2) ≤ e + 2 ∧
      (Even h → 4 * C₀.card + h * Cⱼ.card + (2 - e % 2) ≤ e + h + 2) ∧
      (4 * C₀.card + h * Cⱼ.card = e + h + 2 → (C₀ + C₀).card = 2 * C₀.card - 1) := by
  classical
  let D := C₀ + C₀
  let W := (4 : ℕ) • C₀ + h • Cⱼ
  have hz₀ : 0 ∈ C₀ := hsub hzero
  have hne₀ : C₀.Nonempty := ⟨0, hz₀⟩
  have hnej : Cⱼ.Nonempty := ⟨0, hzero⟩
  have hneD : D.Nonempty := hne₀.add hne₀
  have hfour : (4 : ℕ) • C₀ = D + D := by
    change (2 + 2 : ℕ) • C₀ = D + D
    rw [add_nsmul, two_nsmul]
  have hapD : Aperiodic D := by
    rw [hfour, add_assoc] at hap
    exact Shared.Aperiodic.of_add hap
  have hD := card_add_card_le_of_aperiodic hne₀ hne₀ hapD
  have hDcard : (C₀ + C₀).card = D.card := rfl
  have hDW : (n : ZMod e) ∉ D + D := by
    intro hmem
    apply hmiss
    rw [hfour]
    exact Finset.mem_add.mpr ⟨_, hmem, 0, zero_mem_nsmul hzero h, add_zero _⟩
  have hreflect := reflection_card hn hDW
  have hWcard : W.card + 1 ≤ e := by
    have hss : W ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq => hmiss (by
        change (n : ZMod e) ∈ W
        rw [heq]
        exact Finset.mem_univ _)⟩
    have hc := Finset.card_lt_card hss
    rwa [Finset.card_univ, ZMod.card] at hc
  have hK : 4 * C₀.card + h * Cⱼ.card ≤ W.card + (h + 3) := by
    have happ := sum_card_append (fun _ : Fin 4 => C₀) (fun _ : Fin h => Cⱼ) (by omega)
      (fun _ => hne₀) (fun _ => hnej) (by simpa using hap)
    simpa [W, show 4 + h - 1 = h + 3 by omega, Nat.add_comm 3 h] using happ
  refine ⟨hapD, Finset.card_le_card hsub, by omega, by omega, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    let H := D + k • Cⱼ
    have heq : W = H + H := by
      dsimp [W, H]
      rw [hfour, hk, add_nsmul]
      ac_rfl
    have hapH : Aperiodic H := Shared.Aperiodic.of_add (Y := H) (by rw [← heq]; exact hap)
    have hreflectH := reflection_card hn (X := H) (by rw [← heq]; exact hmiss)
    have hhalf : 2 * C₀.card + k * Cⱼ.card ≤ H.card + (k + 1) := by
      have happ := sum_card_append (fun _ : Fin 2 => C₀) (fun _ : Fin k => Cⱼ) (by omega)
        (fun _ => hne₀) (fun _ => hnej) (by simpa [H, D, two_nsmul] using hapH)
      simpa [H, D, two_nsmul, show 2 + k - 1 = k + 1 by omega, Nat.add_comm 1 k] using happ
    rw [hk, Nat.add_mul]
    omega
  · intro hequality
    let A : Fin 3 → Finset (ZMod e) := ![D, C₀, C₀]
    have hsum : ∑ i, A i = (4 : ℕ) • C₀ := by
      rw [hfour]
      simp [A, Fin.sum_univ_three, D, add_assoc]
    have hA : ∀ i, (A i).Nonempty := by
      intro i
      fin_cases i <;> first | exact hneD | exact hne₀
    have hK' : D.card + 2 * C₀.card + h * Cⱼ.card ≤ W.card + (h + 2) := by
      have happ := sum_card_append A (fun _ : Fin h => Cⱼ) (by omega) hA (fun _ => hnej)
        (by simpa [hsum] using hap)
      simpa [hsum, A, Fin.sum_univ_three, two_mul, add_assoc, W, show 3 + h - 1 = h + 2 by omega,
        Nat.add_comm 2 h] using happ
    change D.card = _
    omega

/-- At order at least `256`, individual rank packing and the ordinary mixed rank bound
give the uniform high-order arm of the mixed row. -/
theorem mixed_large_order {e h r₀ rⱼ : ℕ} {p₀ pⱼ u : ℝ}
    (he : 256 ≤ e) (hu : 0 ≤ u) (hrank : 4 * r₀ + h * rⱼ ≤ e + h + 2)
    (hp₀ : p₀ ≤ (r₀ : ℝ) / e * u) (hpⱼ : pⱼ ≤ (rⱼ : ℝ) / e * u) :
    4 * p₀ + h * pⱼ ≤ (1 + ((h : ℝ) + 2) / 256) * u := by
  have he' : (256 : ℝ) ≤ e := by exact_mod_cast he
  have he₀ : 0 < (e : ℝ) := by linarith
  have hrank' : (4 : ℝ) * r₀ + h * rⱼ ≤ e + h + 2 := by exact_mod_cast hrank
  have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  calc
    _ ≤ 4 * ((r₀ : ℝ) / e * u) + h * ((rⱼ : ℝ) / e * u) :=
      add_le_add (mul_le_mul_of_nonneg_left hp₀ (by norm_num)) (mul_le_mul_of_nonneg_left hpⱼ hh)
    _ = ((4 * (r₀ : ℝ) + h * rⱼ) / e) * u := by ring
    _ ≤ (((e : ℝ) + h + 2) / e) * u :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrank' he₀.le) hu
    _ = (1 + ((h : ℝ) + 2) / e) * u := by
      field_simp
      ring
    _ ≤ _ := by
      have hfrac : ((h : ℝ) + 2) / e ≤ ((h : ℝ) + 2) / 256 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) he'
      exact mul_le_mul_of_nonneg_right (by linarith) hu

end Erdos361.Row0
