module

public import Erdos361.UpperBound.Rows.Row16.R40OrderSevenUniform
public import Erdos361.UpperBound.Rows.Row16.R40TripleActual
public import Erdos361.UpperBound.Rows.Row16.R40TripleSmall
public import Erdos361.UpperBound.Rows.Row16.R40TripleLarge
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Simultaneous R40 pure-window rates at finite and limiting cutoffs -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.Row16

open Certificates (NQ)
open Certificates.Row16R40Triples (blocks knots)

/-- A threefold row excess at any budgeted actual cutoff would force one of the
six saturated triple profiles, each of which is below the block benchmark. -/
theorem r40_three_uniform_cap_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {l u : NQ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hlu : (l, u) ∈ blocks knots) (hll : 31 / 120 ≤ (l.val : ℝ))
    (hlo : (l.val : ℝ) ≤ s) (hhi : s ≤ (u.val : ℝ)) (hu : (u.val : ℝ) ≤ 8 / 29)
    (hexcess : (2 * s - 1 / 6) / 7 < P s) :
    ∀ᶠ n : ℕ in U, ∀ T : ℕ, (T : ℝ) ≤ (u.val : ℝ) * n →
      3 * T + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) ≤
        pureRate 3 * (leastPositive (S n) : ℝ) := by
  classical
  let Bad (n T : ℕ) := (T : ℝ) ≤ (u.val : ℝ) * n ∧ 3 * T + 1 ≤ n + leastPositive (S n) ∧
    pureRate 3 * (leastPositive (S n) : ℝ) < (rowResidues (S n) (leastPositive (S n)) T).card
  rcases U.em (fun n : ℕ => ∀ T : ℕ, (T : ℝ) ≤ (u.val : ℝ) * n →
      3 * T + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) ≤
        pureRate 3 * (leastPositive (S n) : ℝ)) with hgood | hbad
  · exact hgood
  have hchoose : ∀ᶠ n in U, ∃ T, Bad n T := hbad.mono fun _ hn =>
    (not_forall.mp hn).imp fun _ hT => ⟨(not_imp.mp hT).1, (not_imp.mp (not_imp.mp hT).2).1,
      lt_of_not_ge (not_imp.mp (not_imp.mp hT).2).2⟩
  let T (n : ℕ) := Classical.epsilon (Bad n)
  have hT : ∀ᶠ n in U, Bad n (T n) := hchoose.mono fun _ h => Classical.epsilon_spec h
  obtain ⟨e, C, he, hcard, hzero, hdouble, hmiss, htail⟩ :=
    r40_triple_tail_atCutoffs hP hS (hT.mono fun _ hn => hn.1)
      (hT.mono fun _ hn => hn.2.1) (hT.mono fun _ hn => hn.2.2)
  have hs : 0 ≤ s := by linarith only [hll, hlo]
  have hu₀ : 3 * (u.val : ℝ) < 1 := by linarith only [hu]
  have hl₀ : (1 / 6 : ℚ) ≤ 2 * l.val := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    linarith only [hll]
  have hbound : P s < (2 * (l.val : ℝ) - 1 / 6) / 7 := by
    by_cases hsmall : e = 8 ∨ e = 11 ∨ e = 14 ∨ e = 17
    · exact r40_small_triple_cap hP (hS.mono fun _ hn => hn.1) hsmall hs hhi hu₀ hl₀ hlu hzero hcard hmiss htail
    · simp only [tripleOrders, Finset.mem_insert, Finset.mem_singleton] at he
      have hlarge : e = 23 ∨ e = 26 := by omega
      have he₀ : 0 < e := by omega
      let _ : NeZero e := ⟨he₀.ne'⟩
      obtain ⟨b, hb⟩ := eventually_targetLabel U e
      exact r40_large_triple_cap hP hlarge hs hhi hu₀ hl₀ hlu hb hzero hdouble htail
  exact (by linarith only [hbound, hlo, hexcess] : False).elim

/-- Under profile excess, all R40 pure rates hold pointwise at sufficiently
large actual targets, including when the least scale tends to zero. -/
theorem r40_pure_uniform_cap_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {l u : NQ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (hlu : (l, u) ∈ blocks knots)
    (hll : 31 / 120 ≤ (l.val : ℝ)) (hlo : (l.val : ℝ) ≤ s) (hhi : s ≤ (u.val : ℝ))
    (hu : (u.val : ℝ) ≤ 8 / 29) (hexcess : (2 * s - 1 / 6) / 7 < P s) :
    ∀ᶠ n : ℕ in U, ∀ h T : ℕ, 3 ≤ h → h ≤ 15 → (T : ℝ) ≤ (u.val : ℝ) * n →
      h * T + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) ≤
        pureRate h * (leastPositive (S n) : ℝ) := by
  have hthree := r40_three_uniform_cap_of_excess hP hS hlu hll hlo hhi hu hexcess
  have h45 := r40_four_five_uniform_cap_of_excess hP hS (hll.trans hlo) (hhi.trans hu) hexcess
  filter_upwards [hthree, h45, hS, hP.omits] with n hn₃ hn₄₅ hnS hnO h T hh₀ hh₁ hT hbudget
  by_cases h₃ : h = 3
  · subst h
    exact hn₃ T hT hbudget
  by_cases h₄₅ : h = 4 ∨ h = 5
  · exact hn₄₅ h T h₄₅ hbudget
  have hx := Row2.leastPositive_mem (S := S n) hnS.2
  rcases r40_pure_or_exception hnS.1 hx hnS.2 hnO hh₀ hh₁ hbudget with h | ⟨e, C, hp, _, _⟩
  · exact h
  · simp [Certificates.Row16R40Rates.physicalException, h₃,
      show h ≠ 4 from fun hh => h₄₅ (Or.inl hh),
      show h ≠ 5 from fun hh => h₄₅ (Or.inr hh)] at hp

/-- At a positive limiting minimum the same uniform rates bound the limiting window. -/
theorem r40_pure_window_le_of_uniform {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t u : ℝ} {h : ℕ} (hP : StandingProfile U S P a)
    (ha : 0 < a) (ht : 0 ≤ t) (htu : t ≤ u) (hh : 0 < h) (hbudget : (h : ℝ) * t ≤ 1 + a)
    (hfinite : ∀ᶠ n : ℕ in U, ∀ T : ℕ, (T : ℝ) ≤ u * n →
      h * T + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) ≤
        pureRate h * (leastPositive (S n) : ℝ)) :
    windowMass P a t ≤ pureRate h * a := by
  let x n := leastPositive (S n)
  let i : Fin h := ⟨0, hh⟩
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, hTlo, _, hB, hsame, hmass⟩ := Shared.inwardTrim U S P x a (fun n => n) 1 h (fun _ => t)
    hP.toIsProfile hx hone (by linarith only [ha]) (fun _ => ht) (by simpa [nsmul_eq_mul] using hbudget)
  apply le_of_tendsto_of_tendsto (hmass i) (hx.tendsto.const_mul (pureRate h))
  filter_upwards [hfinite, hB] with n hn hBn
  have heq (j : Fin h) : T j n = T i n := le_antisymm (hsame j i le_rfl n) (hsame i j le_rfl n)
  have hb : h * T i n + 1 ≤ n + x n := by
    simpa only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id] using hBn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hn _ ((hTlo i n).trans (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg n))) hb)
    (Nat.cast_nonneg n)

end Erdos361.Row16
