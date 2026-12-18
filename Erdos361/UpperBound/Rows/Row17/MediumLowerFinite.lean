module

public import Erdos361.UpperBound.Rows.Row17.MediumWindows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Quotient support ranks for the three lower middle-minimum windows -/

@[expose] public section

open scoped BigOperators Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row17

open A10 (mixedLabels)

/-- The fourfold middle-window support ranks at an omitted target. -/
def LowerFourRanks (S : AddSubmonoid ℕ) (n x T f : ℕ) : Prop :=
  f ∣ x ∧ 0 < f ∧ ¬ f ∣ n ∧
    4 * (mixedLabels S x T f).card ≤ f + 2 ∧
    (rowResidues S x T).card * f ≤ (mixedLabels S x T f).card * x

/-- The fourfold support is extracted with its actual stabilizer quotient. -/
theorem exists_lowerFourRanks {S : AddSubmonoid ℕ} {n x T : ℕ} (hn : n ∉ S) (hxS : x ∈ S)
    (hx : 0 < x) (hb : 4 * T < n + x) : ∃ f, LowerFourRanks S n x T f := by
  obtain ⟨f, hfx, hf, hfn, _, _, hsum, hcap⟩ :=
    kneser_windows (fun _ : Fin 4 => T) hn hxS hx (by decide) (by simpa [nsmul_eq_mul] using hb)
  have h : 4 * (mixedLabels S x T f).card + 2 ≤ f + 4 := by
    simpa [nsmul_eq_mul] using hsum
  exact ⟨f, hfx, hf, hfn, by omega, hcap 0⟩

/-- The mixed word of two top slots and one middle slot, in its stabilizer quotient. -/
def LowerMixedRanks (S : AddSubmonoid ℕ) (n x T₀ T₁ e : ℕ) : Prop :=
  e ∣ x ∧ 0 < e ∧ ¬ e ∣ n ∧
    let k₀ := (mixedLabels S x T₀ e).card
    let k₁ := (mixedLabels S x T₁ e).card
    k₀ ≤ (e - 1) / 2 ∧ 2 * k₀ + k₁ ≤ e + 1 ∧
    (rowResidues S x T₀).card * e ≤ k₀ * x ∧
    (rowResidues S x T₁).card * e ≤ k₁ * x

/-- Kneser's inequality for the mixed triple and the complement bound for its two top slots. -/
theorem exists_lowerMixedRanks {S : AddSubmonoid ℕ} {n x T₀ T₁ : ℕ} (hn : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (heven : Even n) (hb : 2 * T₀ + T₁ < n + x) :
    ∃ e, LowerMixedRanks S n x T₀ T₁ e := by
  let T : Fin 3 → ℕ := ![T₀, T₀, T₁]
  have hbudget : (∑ i, T i) < n + x := by
    rw [Fin.sum_univ_three]
    change T₀ + T₀ + T₁ < n + x
    omega
  obtain ⟨e, hex, he, hen, hmiss, _, hsum, hcap⟩ := kneser_windows T hn hxS hx (by decide) hbudget
  let _ : NeZero e := ⟨he.ne'⟩
  let A := mixedLabels S x T₀ e
  let B := mixedLabels S x T₁ e
  have hp : (n : ZMod e) ∉ A + A := by
    intro hhit
    obtain ⟨z, hz, w, hw, hzw⟩ := Finset.mem_add.mp hhit
    apply hmiss
    refine (mem_sumFinset_iff _ _).mpr ⟨![z,w,0], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hz
      · exact hw
      · exact zero_mem_windowLabels S x e T₁ hx
    · simpa [Fin.sum_univ_three] using hzw
  have hK : 2 * A.card + B.card + 2 ≤ e + 3 := by
    rw [Fin.sum_univ_three] at hsum
    change A.card + A.card + B.card + 2 ≤ e + 3 at hsum
    omega
  have hhalf : 2 * A.card + 1 ≤ e := by
    obtain ⟨hodd, hev⟩ := Shared.halfWordZMod e n A hp
    rcases Nat.even_or_odd e with h | h
    · have := hev h heven
      omega
    · exact hodd h
  refine ⟨e, hex, he, hen, ?_, ?_, hcap 0, hcap 2⟩
  · change A.card ≤ (e - 1) / 2
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  · change 2 * A.card + B.card ≤ e + 1
    omega

/-- The support and half-word ranks for the two outer slots counted twice. -/
def LowerOuterRanks (S : AddSubmonoid ℕ) (n x T₀ T₂ e : ℕ) : Prop :=
  e ∣ x ∧ 0 < e ∧ ¬ e ∣ n ∧
    let k₀ := (mixedLabels S x T₀ e).card
    let k₂ := (mixedLabels S x T₂ e).card
    2 * (k₀ + k₂) ≤ e + 1 ∧ (Even e → 2 * (k₀ + k₂) ≤ e) ∧
    (rowResidues S x T₀).card * e ≤ k₀ * x ∧
    (rowResidues S x T₂).card * e ≤ k₂ * x

/-- The complement involution improves the outer rank by one half at every even order. -/
theorem exists_lowerOuterRanks {S : AddSubmonoid ℕ} {n x T₀ T₂ : ℕ} (hn : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (h2 : 2 ∣ n) (hb : 2 * (T₀ + T₂) < n + x) :
    ∃ e, LowerOuterRanks S n x T₀ T₂ e := by
  let T : Fin 4 → ℕ := ![T₀, T₂, T₀, T₂]
  let R (i : Fin 4) := rowResidues S x (T i)
  have hbudget : (∑ i, T i) + 1 ≤ n + x := by
    rw [Fin.sum_univ_four]
    change T₀ + T₂ + T₀ + T₂ + 1 ≤ n + x
    omega
  have hmiss : (n : ZMod x) ∉ sumFinset R := Shared.wordOmission S n x 4 T hn hxS hx hbudget
  obtain ⟨e, hE⟩ := Shared.exists_fourSlotIndex x n R
  obtain ⟨hex, he, hnot, hsum, hhalf, hcap⟩ :=
    hE hx (fun _ => ⟨0, zero_mem_rowResidues S x _⟩) rfl rfl h2 hmiss
  let _ : NeZero e := ⟨he.ne'⟩
  let A := mixedLabels S x T₀ e
  let B := mixedLabels S x T₂ e
  have hnot' : (n : ZMod e) ∉ (A + B) + (A + B) := hnot
  have hns : ¬ e ∣ n := by
    intro hd
    apply hnot'
    rw [(ZMod.natCast_eq_zero_iff n e).mpr hd]
    have h0 : (0 : ZMod e) ∈ A + B := by
      simpa only [zero_add] using Finset.add_mem_add
        (zero_mem_windowLabels S x e T₀ hx) (zero_mem_windowLabels S x e T₂ hx)
    simpa only [zero_add] using Finset.add_mem_add h0 h0
  have hev : Even e → 2 * (A.card + B.card) ≤ e := by
    intro h
    have hs := (Shared.halfWordZMod e n (A + B) hnot').2 h (even_iff_two_dvd.mpr h2)
    change A.card + B.card ≤ (A + B).card + 1 at hsum
    omega
  exact ⟨e, hex, he, hns, hhalf, hev, hcap 0, hcap 1⟩

end Erdos361.Row17
