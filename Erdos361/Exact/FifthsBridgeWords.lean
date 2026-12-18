module

public import Erdos361.UpperBound.Anchors.A4.UpperRanks
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public import Erdos361.Exact.FifthsBridgeRanks
public import Erdos361.Exact.FifthsBridgeUpper
import all Erdos361.UpperBound.Anchors.A4.UpperWords

/-! # Projected words in the upper three-window range -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)
open scoped BigOperators

namespace Erdos361.Reciprocal

open A4

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem fifths_bridge_wordBounds : FifthsBridgeWordBounds := by
  constructor
  · intro U S P a b hP h420 ha₁ ha₂ hblo hb _ hbudget hm hL hR hsurplus
    have ha : 0 < a := by linarith
    set t : Fin 5 → ℝ := ![b - a, b - 2 * a, b - 2 * a, b - 2 * a, b - 2 * a]
    have ht (i : Fin 5) : 0 ≤ t i := by fin_cases i <;> simp [t] <;> linarith
    have hbud : ∑ i, t i ≤ 1 + a := by
      simp only [Fin.sum_univ_five, t]
      norm_num
      linarith
    have hsum : a < ∑ i, windowMass P a (t i) := by
      simp only [Fin.sum_univ_five, t]
      norm_num
      simp only [leastWindow, leastWindowTop, Nat.cast_one, Nat.cast_ofNat, one_mul] at hsurplus
      linarith
    obtain ⟨e, β, A, he, hb₀, hbn, h₀, hmiss, hrank, hnest, hZ, hV⟩ :=
      pieceU_wordData hP h420 ha (by norm_num) ht hbud hsum 1 (by simp [t]; linarith)
        (by simp [t]; linarith)
    have hA₂ : A 2 = A 1 := Finset.Subset.antisymm (hnest 2 1 (by simp [t]))
      (hnest 1 2 (by simp [t]))
    have hA₃ : A 3 = A 1 := Finset.Subset.antisymm (hnest 3 1 (by simp [t]))
      (hnest 1 3 (by simp [t]))
    have hA₄ : A 4 = A 1 := Finset.Subset.antisymm (hnest 4 1 (by simp [t]))
      (hnest 1 4 (by simp [t]))
    have hA₀ : A 1 ⊆ A 0 := hnest 1 0 (by simp [t]; linarith)
    have h₈ (h : e = 8) : (A 1).card ≤ 1 := by
      subst e
      refine pieceU_orderEightShort h420 hb₀ hbn (h₀ 1) fun c₁ c₂ c₃ c₄ h₁ h₂ h₃ h₄ hhit => ?_
      apply hmiss
      refine (OpenMathAgents.mem_sumFinset_iff A β).mpr ⟨![0, c₁, c₂, c₃, c₄], ?_, ?_⟩
      · intro i
        fin_cases i
        · exact h₀ 0
        · exact h₁
        · exact hA₂ ▸ h₂
        · exact hA₃ ▸ h₃
        · exact hA₄ ▸ h₄
      · simpa [Fin.sum_univ_five] using hhit
    obtain ⟨-, -, hsum'⟩ := threeLeastWindows hP ha.le (s := b) (by linarith)
    refine fifths_bridge_not_fiveRanks ha₁ ha₂ hblo hb (hm.trans_eq hsum') hL hR he
      (not_dvd_of_label hb₀ hbn h420) (Finset.card_le_card hA₀) ?_ h₈ ?_ ?_
    · rw [Fin.sum_univ_five, hA₂, hA₃, hA₄] at hrank
      omega
    · simpa [leastWindow, leastWindowTop, t] using hZ 0
    · have heq : b - 2 * a - a = b - 3 * a := by ring
      simpa [leastWindow, leastWindowTop, t, heq] using hV
  · intro U S P a b hP h420 ha₁ ha₂ hblo hb hbudget hsplit hm hL hR hsurplus
    have ha : 0 < a := by linarith
    set g := max 0 (4 * b - 1 - 6 * a) with hgdef
    have hg : 0 ≤ g := le_max_left _ _
    have hga : g ≤ a := max_le ha.le (by linarith)
    set t : Fin 4 → ℝ := ![b - g, b - a, b - 2 * a, b - 2 * a]
    have ht (i : Fin 4) : 0 ≤ t i := by fin_cases i <;> simp [t] <;> linarith
    have hbud : ∑ i, t i ≤ 1 + a := by
      simp only [Fin.sum_univ_four, t]
      norm_num
      linarith
    have hsum : a < ∑ i, windowMass P a (t i) := by
      simp only [Fin.sum_univ_four, t]
      norm_num
      simp only [leastWindow, leastWindowTop, Nat.cast_one, Nat.cast_ofNat, one_mul] at hsurplus
      linarith
    obtain ⟨e, β, A, he, hb₀, hbn, h₀, hmiss, hrank, hnest, hZ, hV⟩ :=
      pieceU_wordData hP h420 ha (by norm_num) ht hbud hsum 2 (by simp [t]; linarith)
        (by simp [t]; linarith)
    have hA₃ : A 3 = A 2 := Finset.Subset.antisymm (hnest 3 2 (by simp [t]))
      (hnest 2 3 (by simp [t]))
    have hA₁ : A 2 ⊆ A 1 := hnest 2 1 (by simp [t]; linarith)
    have hA₀ : A 1 ⊆ A 0 := hnest 1 0 (by simp [t]; linarith)
    have h₈ (h : e = 8) : (A 2).card ≤ 1 := by
      subst e
      refine pieceU_orderEightShort h420 hb₀ hbn (h₀ 2) fun c₁ c₂ c₃ c₄ h₁ h₂ h₃ h₄ hhit => ?_
      apply hmiss
      refine (OpenMathAgents.mem_sumFinset_iff A β).mpr ⟨![c₁, c₂, c₃, c₄], ?_, ?_⟩
      · intro i
        fin_cases i
        · exact hA₀ (hA₁ h₁)
        · exact hA₁ h₂
        · exact h₃
        · exact hA₃ ▸ h₄
      · simpa [Fin.sum_univ_four] using hhit
    obtain ⟨-, -, hsum'⟩ := threeLeastWindows hP ha.le (s := b) (by linarith)
    refine fifths_bridge_not_fourRanks ha₁ ha₂ hblo hb (hm.trans_eq hsum') hL hR hsplit he
      (not_dvd_of_label hb₀ hbn h420) (Finset.card_le_card hA₁) (Finset.card_le_card hA₀) ?_ h₈ ?_ ?_ ?_
    · rw [Fin.sum_univ_four, hA₃] at hrank
      omega
    · have he' : (0 : ℝ) ≤ e := Nat.cast_nonneg e
      have hsite := profile_sub_le hP.toIsProfile (show b - g ≤ b by linarith)
      have hmono := profile_monotone hP.toIsProfile (show b - g - a ≤ b - a by linarith)
      have htrim : leastWindow P b a 0 - g ≤ windowMass P a (b - g) := by
        simp only [leastWindow, leastWindowTop, Nat.cast_zero, zero_mul, sub_zero, windowMass]
        linarith
      have hmul := mul_le_mul_of_nonneg_left htrim he'
      have htop : e * windowMass P a (b - g) ≤ (A 0).card * a := by simpa [t] using hZ 0
      exact hmul.trans htop
    · simpa [leastWindow, leastWindowTop, t] using hZ 1
    · have heq : b - 2 * a - a = b - 3 * a := by ring
      simpa [leastWindow, leastWindowTop, t, heq] using hV

/-- Piece U on multiples of 420, with the cap at the least period. -/
theorem fifths_bridge_words (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 7 / 60) :
    P (59 / 140) < 1 / 10 :=
  fifths_bridge_of_words fifths_bridge_wordBounds hP h420 hcap ha₁ ha₂

end Erdos361.Reciprocal
