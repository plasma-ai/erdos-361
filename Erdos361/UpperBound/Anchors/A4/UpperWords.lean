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

/-! # A4, piece U

The inward-trimmed words give a bounded quotient with support ranks by the surplus-word
lemma. The shortest slot's representatives pack only above the least positive element.
-/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)
open scoped BigOperators

namespace Erdos361.A4

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A surplus word with one specified short slot, packed above the least positive member. -/
private theorem pieceU_wordData (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) {h : ℕ} (hh : 2 ≤ h) {t : Fin h → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hbudget : ∑ j, t j ≤ 1 + a) (hsurplus : a < ∑ j, windowMass P a (t j))
    (i : Fin h) (hi₁ : a ≤ t i) (hi₂ : t i ≤ 2 * a) :
    ∃ (e : ℕ) (β : ZMod e) (A : Fin h → Finset (ZMod e)), 8 ≤ e ∧ β ≠ 0 ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = β) ∧ (∀ j, (0 : ZMod e) ∈ A j) ∧
      β ∉ sumFinset A ∧ ∑ j, (A j).card + 2 ≤ e + h ∧ (∀ j k, t j ≤ t k → A j ⊆ A k) ∧
      (∀ j, e * windowMass P a (t j) ≤ (A j).card * a) ∧
      e * windowMass P a (t i) ≤ (A i).card * (t i - a) := by
  set y := fun n => leastPositive (S n)
  have hy : IsActualPeriod U S y a := leastPositive_actualPeriod hP ha
  obtain ⟨T, -, hT, hbud, hnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 h t
    hP.toIsProfile hy (tendsto_natCast_div_self hP.le_atTop) (by linarith) ht
    (by simpa using hbudget)
  obtain ⟨e, β, A, he, hb₀, hev, h₀, hmiss, -, hrank, hsub, hZ⟩ :=
    surplusWord hP h420 hy hh hT hbud (fun j k hk => Eventually.of_forall (hnest j k hk)) hsurplus
  have he₀ : 0 < e := by omega
  have he' : (0 : ℝ) < e := by exact_mod_cast he₀
  have hZ' (j : Fin h) : e * windowMass P a (t j) ≤ (A j).card * a := by
    have hj := (le_div_iff₀ he').mp (hZ j)
    linarith
  have hpack := mul_profile_le_of_labels hP he₀ (h₀ i) (T := T i) (t := t i)
    (η := a) (θ := fun n => |(y n : ℝ) - a * n| + 1) (hT i) (by
      have h₁ : Tendsto (fun n : ℕ => |(y n : ℝ) / n - a| + 1 / (n : ℝ)) U
          (𝓝 (|a - a| + 0)) :=
        ((hy.tendsto.sub tendsto_const_nhds).abs).add
          ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop)
      simp only [sub_self, abs_zero, add_zero] at h₁
      refine h₁.congr' ?_
      filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [show (y n : ℝ) / n - a = ((y n : ℝ) - a * n) / n by field_simp, abs_div,
        abs_of_pos hn']
      field_simp) (by
        filter_upwards [hev] with n hn z hz _ hzT
        have : ZMod.cast (z : ZMod (y n)) ∈ A i := by
          rw [← hn.2.2 i]
          exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
        rwa [ZMod.cast_natCast hn.1] at this) (Eventually.of_forall fun n z hz hz₀ _ _ => by
          have hyz : (y n : ℝ) ≤ z := by exact_mod_cast (Nat.sInf_le ⟨hz₀, hz⟩ : y n ≤ z)
          linarith [neg_abs_le ((y n : ℝ) - a * n)])
  rw [max_eq_right (by linarith)] at hpack
  have hshort : P (t i - a) = 0 := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)
  refine ⟨e, β, A, he, hb₀, hev.mono (fun _ hn => hn.2.1), h₀, hmiss, hrank, hsub, hZ', ?_⟩
  rw [windowMass, hshort, sub_zero]
  calc
    (e : ℝ) * P (t i) ≤ (t i - a) + ((A i).card - 1 : ℝ) * (t i - a) := hpack
    _ = (A i).card * (t i - a) := by ring

/-- On the order-eight class, four copies of a nonzero short label reach the target
after padding with zero. -/
private theorem pieceU_orderEightShort (h420 : ∀ᶠ n in U, 420 ∣ n)
    {β : ZMod 8} {A : Finset (ZMod 8)} (hβ : β ≠ 0) (hbn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = β)
    (h₀ : (0 : ZMod 8) ∈ A)
    (hmiss : ∀ c₁ c₂ c₃ c₄, c₁ ∈ A → c₂ ∈ A → c₃ ∈ A → c₄ ∈ A →
      c₁ + c₂ + c₃ + c₄ ≠ β) : A.card ≤ 1 := by
  have hb₄ : β = 4 := by
    obtain ⟨n, hn, hn₄₂₀⟩ := (hbn.and h420).exists
    obtain ⟨m, rfl⟩ := (by norm_num : 4 ∣ 420).trans hn₄₂₀
    rw [← hn] at hβ ⊢
    push_cast at hβ ⊢
    generalize (m : ZMod 8) = x at hβ ⊢
    revert x
    decide
  have hreach (c : ZMod 8) (hc : c ≠ 0) :
      c = 4 ∨ c + c = 4 ∨ c + c + c = 4 ∨ c + c + c + c = 4 := by
    revert c
    decide
  have hzero (c : ZMod 8) (hc : c ∈ A) : c = 0 := by
    by_contra hc₀
    rcases hreach c hc₀ with h | h | h | h
    · exact hmiss c 0 0 0 hc h₀ h₀ h₀ (by simpa [hb₄] using h)
    · exact hmiss c c 0 0 hc hc h₀ h₀ (by simpa [hb₄] using h)
    · exact hmiss c c c 0 hc hc hc h₀ (by simpa [hb₄] using h)
    · exact hmiss c c c c hc hc hc hc (h.trans hb₄.symm)
  exact Finset.card_le_one.mpr fun c hc d hd => (hzero c hc).trans (hzero d hd).symm

/-- The word exclusions that finish piece U. -/
theorem pieceU_wordBounds : PieceUWordBounds := by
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
    refine pieceU_not_fiveRanks ha₁ ha₂ hblo hb (hm.trans_eq hsum') hL hR he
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
    refine pieceU_not_fourRanks ha₁ ha₂ hblo hb (hm.trans_eq hsum') hL hR hsplit he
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
theorem profile_le_pieceU (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (ha₁ : 1 / 9 ≤ a) (ha₂ : a ≤ 7 / 60) :
    P (59 / 140) ≤ 1 / 10 :=
  profile_le_pieceU_of_words pieceU_wordBounds hP h420 hcap ha₁ ha₂

end Erdos361.A4
