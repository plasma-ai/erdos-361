module

public import Erdos361.Exact.OuterLowScale
public import Erdos361.UpperBound.Outer.LowBands.Band6Join
import Erdos361.Certificates.LowBandsDense.Band6
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Strict bounds for three labels at the sixth join

The shifted prime certificates allow a cutoff strictly larger than
the join. Increasing the cutoff and all masses by the same factor
preserves their packing rows and gives a strict comparison.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

private theorem periodic_six_scale {d : ℕ} {A : Finset (ZMod d)} {b c : ZMod d}
    {μ : ZMod d → ℝ} (h : PackingRows d A b (9 / 56) μ)
    (hs : ShiftedRows d A b (9 / 56) μ c (2 * (9 / 56))) :
    PackingRows d A b (59 / 364) (fun i => 118 / 117 * μ i) ∧
      ShiftedRows d A b (59 / 364) (fun i => 118 / 117 * μ i) c (2 * (59 / 364)) := by
  have hsum (w : List (ZMod d)) :
      (w.map fun i => 118 / 117 * μ i).sum = 118 / 117 * (w.map μ).sum := by
    induction w with
    | nil => simp
    | cons a w ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨⟨fun r => mul_nonneg (by norm_num) (h.nonneg r), fun r hr => by
    simp only [h.zero_of_notMem r hr, mul_zero], fun r => by linarith only [h.le r],
    ?_, ?_, ?_⟩, ?_⟩
  · intro w hw hout
    rw [hsum]
    linarith only [h.closure w hw hout]
  · intro hz w hw hb
    rw [hsum]
    linarith only [h.zero (by linarith only [hz]) w hw hb]
  · intro i hi m hm w hw hb
    rw [hsum]
    linarith only [h.lev i (by linarith only [hi]) m hm w hw hb]
  · intro w hw hb
    rw [hsum]
    linarith only [hs w hw hb]

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- The order-eleven and order-thirteen shifted supports have two labels
at most, including equality at the baseline. -/
theorem periodic_six_prime (D : OuterLowData U S P a t 6)
    {p : ℕ} (hp : p = 11 ∨ p = 13) {r : ZMod p}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card) :
    ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊t * n⌋₊).card ≤ 2 := by
  classical
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have ht : 0 ≤ t := le_trans (by norm_num [bandJoin, bandBaseline]) D.hl
  have hkt : ((4 : ℕ) + 2 : ℝ) * t ≤ 1 := by
    have hu := D.hu
    norm_num at hu ⊢
    linarith
  have hfib' : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card :=
    hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) p ⌊t * n⌋₊
  by_cases htwo : A.card ≤ 2
  · exact hA.mono fun _ hn => hn ▸ htwo
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht p
  obtain ⟨n, ⟨-, -, hpn, hcard⟩, hmiss, hcardA, hAn, hbn⟩ :=
    (hfib.and ((eventually_not_wordSum_of_halfFull D.hP ht hp0 hkt hfib').and
      ((eventually_card_le_of_halfFull D.hP ht (by norm_num) hkt hfib').and (hA.and hb)))).exists
  rw [hAn] at hmiss hcardA
  have h3 : A.card = 3 := by rcases hp with rfl | rfl <;> omega
  have h0 : (0 : ZMod p) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  have hS : Support p 4 A := ⟨h0, hcardA, aperiodic_of_not_wordSum_prime hmiss⟩
  have hr : r ∈ A := hAn ▸ mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
    have := (Nat.zero_le _).trans_lt hcard
    omega)
  have hb' : ∀ᶠ m : ℕ in U, (m : ZMod p) = (n : ZMod p) := hb.mono fun _ h => h.trans hbn.symm
  have hr₀ := packingRows_of_profile D.hP hp0 ht D.hs (hfib.mono fun _ h => h.2.1) hL hA hb'
  have hs₀ := shiftedRows_of_labelTail D.hP hp0 ht hL hA hb' (by linarith)
    (halfFull_labelTail hp0 ht hfib')
  obtain ⟨ν, hr₁, hbound, _, hs₁⟩ := outer_low_scale D hr₀ (sum_labelMass D.hP.toIsProfile hL)
  have hs₂ := hs₁ _ hs₀
  rw [show bandJoin 6 = 9 / 56 by norm_num [bandJoin, bandBaseline]] at hr₁ hs₂
  obtain ⟨hrows, hshift⟩ := periodic_six_scale hr₁ hs₂
  have hsum := sum_le_of_shiftedLevelCap (fun c hcd hcl _ => by
    obtain rfl : c = 1 := ((Fact.out : p.Prime).eq_one_or_self_of_dvd c hcd).resolve_right
      (by omega)
    exact (band6_tripleCap hp).1) hpn hS (by omega) hr hmiss hrows hshift
  rw [← Finset.mul_sum] at hsum
  rw [show bandBaseline 6 = 1 / 56 by norm_num [bandBaseline]] at hbound
  exfalso
  linarith only [hbound, hsum, show (0 : ℝ) < p by exact_mod_cast hp0]

/-- The shifted cap for order twelve at target zero is strictly below
the sixth baseline. -/
theorem periodic_six_twelve (D : OuterLowData U S P a t 6)
    (hn : ∀ᶠ n : ℕ in U, 12 ∣ n) {r : ZMod 12}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 12 ∣ leastPositive (S n) ∧
      leastPositive (S n) / 12 <
        2 * (windowFiber (S n) (leastPositive (S n)) 12 ⌊t * n⌋₊ r).card ∧
      Support 12 4 (rowResidues (S n) 12 ⌊t * n⌋₊)) :
    False := by
  have ht : 0 ≤ t := le_trans (by norm_num [bandJoin, bandBaseline]) D.hl
  have hkt : ((4 : ℕ) + 2 : ℝ) * t ≤ 1 := by
    have hu := D.hu
    norm_num at hu ⊢
    linarith
  have hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 12 ∣ leastPositive (S n) ∧
      leastPositive (S n) / 12 <
        2 * (windowFiber (S n) (leastPositive (S n)) 12 ⌊t * n⌋₊ r).card :=
    hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  have hmiss := eventually_not_wordSum_of_halfFull D.hP ht (by norm_num) hkt hfib
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 12 ⌊t * n⌋₊
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 12
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod 12) = ((0 : ℕ) : ZMod 12) := hn.mono fun n h => by
    rw [Nat.cast_zero]
    exact (ZMod.natCast_eq_zero_iff n 12).mpr h
  obtain ⟨n, hn12, ⟨-, -, hcard, hS⟩, hmn, hAn⟩ := (hn.and (hrow.and (hmiss.and hA))).exists
  rw [hAn] at hS hmn
  have hr : r ∈ A := hAn ▸ mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
    have := (Nat.zero_le _).trans_lt hcard
    omega)
  rw [(ZMod.natCast_eq_zero_iff n 12).mpr hn12] at hmn
  have hrows := packingRows_of_profile D.hP (by norm_num) ht D.hs (hrow.mono fun _ h => h.2.1) hL hA
    hb
  have hshift := shiftedRows_of_labelTail D.hP (by norm_num) ht hL hA hb (by linarith)
    (halfFull_labelTail (by norm_num) ht hfib)
  obtain ⟨ν, hr₁, hbound, _, hs₁⟩ := outer_low_scale D hrows (sum_labelMass D.hP.toIsProfile hL)
  have hs₂ := hs₁ _ hshift
  rw [show bandJoin 6 = 9 / 56 by norm_num [bandJoin, bandBaseline]] at hr₁ hs₂
  have hsum := band6_twelveCap A hS r hr (by rwa [Nat.cast_zero]) ν hr₁ hs₂
  norm_num [bandBaseline] at hsum hbound
  linarith

end Erdos361.Reciprocal
