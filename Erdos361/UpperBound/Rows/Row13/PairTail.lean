module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The physical tail of a saturated reverse pair -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361

open OpenMathAgents (sumFinset)

/-- The four slots of a doubled pair may alternate the two inputs. -/
private theorem sumFinset_four_pair {G : Type} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) : sumFinset ![A, B, A, B] = (A + B) + (A + B) := by
  change ((0 + A) + B) + A + B = _
  rw [zero_add, add_assoc (A + B)]

/-- The order and filled tail of a pair of projected prefixes with more than half a period
of combined mass. The statement counts repeated slots independently. -/
theorem row13_finite_pair_tail {S : AddSubmonoid ℕ} {n y u v : ℕ} (hy : y ∈ S) (hy0 : 0 < y)
    (hn : n ∉ S) (hn30 : 30 ∣ n) (hbudget : 2 * (u + v) + 1 ≤ n + y)
    (hexcess : y < 2 * ((rowResidues S y u).card + (rowResidues S y v).card)) :
    ∃ (e : ℕ) (C : Finset (ZMod e)), e ∣ y ∧ Odd e ∧ ¬ e ∣ n ∧ 0 ∈ C ∧
      2 * C.card + 1 = e ∧ (n : ZMod e) ∉ C + C ∧
      (e : ℝ) * (2 * ((rowResidues S y u).card + (rowResidues S y v).card) - y) ≤ y ∧
      ∀ z : ℕ, (z : ZMod e) ∈ C → (u : ℝ) + v - 3 * y / 2 + 2 * e ≤ z → z ∈ S := by
  classical
  have : NeZero y := ⟨hy0.ne'⟩
  let T : Fin 4 → ℕ := ![u, v, u, v]
  let D (i : Fin 4) := rowResidues S y (T i)
  have hT : ∑ i, T i + 1 ≤ n + y := by
    simp only [T, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    omega
  have hmiss : (n : ZMod y) ∉ sumFinset D := Shared.wordOmission S n y 4 T hn hy hy0 hT
  obtain ⟨e, hey, he, hiff, -, hgrow, -, hcap⟩ :=
    Shared.kneserZModQuotient y 4 D (by decide) (fun _ => ⟨0, zero_mem_rowResidues _ _ _⟩)
  have : NeZero e := ⟨he.ne'⟩
  let A := (rowResidues S y u).image (ZMod.cast : ZMod y → ZMod e)
  let B := (rowResidues S y v).image (ZMod.cast : ZMod y → ZMod e)
  let C := A + B
  have hD : (fun i => (D i).image (ZMod.cast : ZMod y → ZMod e)) = ![A, B, A, B] := by
    funext i
    fin_cases i <;> rfl
  have hmissC : (n : ZMod e) ∉ C + C := by
    rw [hiff, ZMod.cast_natCast hey n, hD, sumFinset_four_pair] at hmiss
    exact hmiss
  have hA0 : (0 : ZMod e) ∈ A :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hB0 : (0 : ZMod e) ∈ B :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hC0 : (0 : ZMod e) ∈ C := by
    simpa using Finset.add_mem_add hA0 hB0
  have hen : ¬ e ∣ n := by
    intro h
    apply hmissC
    rw [(ZMod.natCast_eq_zero_iff n e).mpr h]
    simpa using Finset.add_mem_add hC0 hC0
  have hAB : A.card + B.card ≤ C.card + 1 := by
    have h := (hgrow 2 (by decide) (by decide)).2
    have hfun : (fun i : Fin 2 => (D (Fin.castLE (by decide) i)).image
        (ZMod.cast : ZMod y → ZMod e)) = ![A, B] := by
      funext i
      fin_cases i <;> rfl
    rw [hfun, Fin.sum_univ_two] at h
    change A.card + B.card ≤ ((0 + A) + B).card + 1 at h
    simpa [C] using h
  have hAu : (rowResidues S y u).card * e ≤ A.card * y := hcap 0
  have hBv : (rowResidues S y v).card * e ≤ B.card * y := hcap 1
  let M := (rowResidues S y u).card + (rowResidues S y v).card
  have hM : 0 < (2 : ℝ) * M - y := by
    have h : y < 2 * M := hexcess
    exact sub_pos.mpr (by exact_mod_cast h)
  have hcapR : (e : ℝ) * M ≤ ((A.card : ℝ) + B.card) * y := by
    have h : M * e ≤ (A.card + B.card) * y := by
      dsimp [M]
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add hAu hBv
    exact_mod_cast (Nat.mul_comm e M ▸ h)
  have hrank : e < 2 * (A.card + B.card) := by
    by_contra! h
    have hpositive := mul_pos (show (0 : ℝ) < e by exact_mod_cast he) hM
    have hc : (2 : ℝ) * ((A.card : ℝ) + B.card) ≤ e := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg (α := ℝ) y)]
  have h2n : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 30).trans hn30)
  obtain ⟨hodd, heven⟩ := Shared.halfWordZMod e n C hmissC
  have hOdd : Odd e := by
    rcases Nat.even_or_odd e with h | h
    · have := heven h h2n
      omega
    · exact h
  have hC : 2 * C.card + 1 = e := by
    have := hodd hOdd
    omega
  have hABe : 2 * (A.card + B.card) = e + 1 := by omega
  have hABeR : (2 : ℝ) * ((A.card : ℝ) + B.card) = e + 1 := by exact_mod_cast hABe
  have hidx : (e : ℝ) * (2 * (M : ℝ) - y) ≤ y := by
    nlinarith [congrArg (· * (y : ℝ)) hABeR]
  refine ⟨e, C, hey, hOdd, hen, hC0, hC, hmissC, ?_, ?_⟩
  · simpa [M, Nat.cast_add] using hidx
  intro z hz hzbound
  obtain ⟨α, hα, β, hβ, hab⟩ := Finset.mem_add.mp hz
  let F₀ := windowHoles S y e u α
  let F₁ := windowHoles S y e v β
  have hF₀ := Shared.sum_windowHoles (T := u) hy hy0 he hey
  have hF₁ := Shared.sum_windowHoles (T := v) hy hy0 he hey
  have hsingle₀ : (F₀ : ℝ) ≤ (A.card : ℝ) * (y / e : ℕ) - (rowResidues S y u).card := by
    rw [← hF₀]
    exact Finset.single_le_sum (f := fun r => (windowHoles S y e u r : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hα
  have hsingle₁ : (F₁ : ℝ) ≤ (B.card : ℝ) * (y / e : ℕ) - (rowResidues S y v).card := by
    rw [← hF₁]
    exact Finset.single_le_sum (f := fun r => (windowHoles S y e v r : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hβ
  have hφ : (e : ℝ) * (y / e : ℕ) = y := by exact_mod_cast (Nat.mul_div_cancel' hey)
  have hholes : (2 : ℝ) * ((F₀ : ℝ) + F₁) < (y / e : ℕ) := by
    push_cast [M] at hM
    nlinarith [congrArg (· * ((y / e : ℕ) : ℝ)) hABeR]
  have hholes' : 2 * (F₀ + F₁) + 1 ≤ y / e := by
    have h : 2 * (F₀ + F₁) < y / e := by exact_mod_cast hholes
    omega
  obtain ⟨w₀, hw₀⟩ := Shared.exists_windowStart he u y α
  obtain ⟨w₁, hw₁⟩ := Shared.exists_windowStart he v y β
  let T' : Fin 2 → ℕ := ![u, v]
  let L : Fin 2 → ZMod e := ![α, β]
  let w : Fin 2 → ℤ := ![w₀, w₁]
  have hw (i : Fin 2) :
      ((w i : ℤ) : ZMod e) = L i ∧ (T' i : ℤ) - y < w i ∧ w i ≤ (T' i : ℤ) - y + e := by
    fin_cases i
    · exact hw₀
    · exact hw₁
  have hbelow : w₀ + w₁ + e * ((F₀ : ℤ) + F₁) ≤ z := by
    have hw₀' : (w₀ : ℝ) ≤ (u : ℝ) - y + e := by exact_mod_cast hw₀.2.2
    have hw₁' : (w₁ : ℝ) ≤ (v : ℝ) - y + e := by exact_mod_cast hw₁.2.2
    have hm := mul_le_mul_of_nonneg_left hholes.le (Nat.cast_nonneg (α := ℝ) e)
    exact_mod_cast (show (w₀ : ℝ) + w₁ + e * ((F₀ : ℝ) + F₁) ≤ z by nlinarith)
  refine Shared.filledTails S y e 2 T' L w hy he hey (Or.inl rfl) hw ?_ z ?_ ?_
  · simpa [T', L, Fin.sum_univ_two, F₀, F₁] using hholes'
  · simpa [L, Fin.sum_univ_two] using hab.symm
  · simpa [T', L, w, Fin.sum_univ_two, F₀, F₁] using hbelow

end Erdos361
