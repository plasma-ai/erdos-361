module

public import Erdos361.UpperBound.Rows.Row24.UpperPacking
import Erdos361.Exact.FinalPackingFive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Four-window comparisons at equality in upper packing

Use the strict order-eight gate as the comparison threshold for each
trimmed triple. The deficit and five-slot witnesses are independent of
the lower bound chosen for the top of the actual donor.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s B β : ℝ}

/-- The larger of the two deficits is an admissible deficit for the report. -/
theorem final_packing_deficit (R : UpperPackingReports U S P a s B β) :
    UpperPackingDeficit s a (P (s - 3 * a)) (max R.d₁ R.d₂) := by
  rcases le_total R.d₁ R.d₂ with h | h
  · rw [max_eq_right h]
    exact R.deficit₂
  · rw [max_eq_left h]
    exact R.deficit₁

/-- The reflected trim gives the lower score comparison for every donor top bound. -/
theorem final_packing_reports (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (G : UpperPackingGates s a B β)
    (h8 : ∀ t, t = s - packingTrim s a ∨ t = s - packingTrim s a / 2 →
      (t - a) / 8 + 2 * (max (t - 1 / 4) (1 / 4 - a) / 8) + s - t < B)
    (heq : P s = B) (hf : B - a ≤ P (s - 3 * a)) (hfloor₈ : (s - 4 * a) / 8 < P (s - 3 * a))
    (hgap : P β = P B) :
    ∃ R : UpperPackingReports U S P a s B β, ∀ D : UpperPackingDonor U S P a s, ∀ b ≤ D.top,
      B ≤ 13 * P (s - 3 * a) / 16 + 3 * (a + max R.d₁ R.d₂) / 4 +
        3 * R.upper / 16 + packingTrimCost s a b := by
  have ha := G.positive
  let ε := packingTrim s a
  have hε : 0 ≤ ε := le_max_left _ _
  have heA : ε < a := G.trim
  have hv₄ := G.four
  have h4 := fourLeastWindows hP G.five.le
  let u := P (s - 3 * a)
  let z₀ := leastWindow P s a 0
  let z₁ := leastWindow P s a 1
  let z₂ := leastWindow P s a 2
  have h3 : leastWindow P s a 3 = u := by
    rw [h4.2, leastWindowTop]
    norm_num [u]
  have hsum : P s = z₀ + z₁ + z₂ + u := by simpa only [h3] using h4.1
  have hu8 : (s - 4 * a) / 8 < u := hfloor₈
  have hb : 3 * s - 2 * a - ε ≤ 1 + a := by
    have hm : 3 * s - 1 - 3 * a ≤ ε := le_max_right _ _
    linarith
  have hfloor : s - 4 * a < 9 * u := by linarith
  have hδ (t : Fin 3 → ℝ)
      (ht : t = ![s - ε, s - a, s - a] ∨ t = ![s - ε / 2, s - ε / 2, s - 2 * a]) :
      ∃ d, UpperPackingDeficit s a u d ∧ ∑ i, windowMass P a (t i) ≤ a + d ∧
        (d = 0 ∨ ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k) := by
    have ht₀ : t 0 = s - ε ∨ t 0 = s - ε / 2 := by
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    apply packing_trimmed_deficit hP h420 ha ht hε heA hv₄ G.short hb G.two hfloor
      (G.diameter _ ht₀) le_rfl ((h8 _ ht₀).trans_eq heq.symm)
  obtain ⟨d₁, hd₁, hU, hUs⟩ := hδ ![s - ε, s - a, s - a] (Or.inl rfl)
  obtain ⟨d₂, hd₂, hV, hVs⟩ := hδ ![s - ε / 2, s - ε / 2, s - 2 * a] (Or.inr rfl)
  have hU' : windowMass P a (s - ε) + 2 * z₁ ≤ a + d₁ := by
    simp only [Fin.sum_univ_three, z₁, leastWindow, leastWindowTop, Nat.cast_one, one_mul] at hU ⊢
    norm_num at hU ⊢
    linarith
  have hV' : 2 * windowMass P a (s - ε / 2) + z₂ ≤ a + d₂ := by
    simp only [Fin.sum_univ_three, z₂, leastWindow, leastWindowTop] at hV ⊢
    norm_num at hV ⊢
    linarith
  have hz₀ : z₀ = windowMass P a s := by simp [z₀, leastWindow, leastWindowTop]
  have hF := final_packing_five hP h420 ha hv₄ G.least G.gap G.budget (by linarith [G.five])
    hf hu8 G.large hgap
  have hupper : ∃ f, UpperPackingArm s a u β B f ∧ 4 * z₂ + u ≤ f ∧
      (f = a ∨ ∃ e k : ℕ, 9 ≤ e ∧ 5 * k ≤ e + 3 ∧ ShortUpperPackingSupport U S a s e k) := by
    rcases hF with h | ⟨e, he, k, hk, hf, hj, hu', ⟨j, hjrank, hsupport⟩, h⟩
    · exact ⟨a, Or.inl rfl, h, Or.inl rfl⟩
    · have he₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      exact ⟨_, Or.inr ⟨e, he, k, hk, hf, hj, hu', rfl⟩, h, Or.inr ⟨e, j, he₀, hjrank, hsupport⟩⟩
  obtain ⟨f, hf, hF, hFs⟩ := hupper
  have hmass : P s = 13 * u / 16 +
      (z₀ + 2 * z₁) / 2 + (2 * z₀ + z₂) / 4 + 3 * (4 * z₂ + u) / 16 := by
    rw [hsum]
    ring
  have hplain (h₁ : d₁ = 0) (h₂ : d₂ = 0) (h₃ : f = a) :
      P s ≤ 13 * u / 16 + 15 * a / 16 + 3 * ε / 4 := by
    have htrim := packing_trim_unconditional (s := s) hP hε
    linarith only [hmass, hU', hV', hF, htrim, hz₀, h₁, h₂, h₃]
  let R : UpperPackingReports U S P a s B β :=
    ⟨d₁, d₂, f, hd₁, hd₂, hf, hUs, hVs, hFs, hplain⟩
  refine ⟨R, ?_⟩
  intro D b hbtop
  have hcost := packing_trim_reflected hP D.period D.top_le hbtop (by linarith)
  change (windowMass P a s - windowMass P a (s - ε)) / 2 +
    (windowMass P a s - windowMass P a (s - ε / 2)) / 2 ≤ packingTrimCost s a b at hcost
  change B ≤ 13 * u / 16 + 3 * (a + max d₁ d₂) / 4 + 3 * f / 16 + packingTrimCost s a b
  linarith only [heq, hmass, hU', hV', hF, hcost, hz₀, le_max_left d₁ d₂, le_max_right d₁ d₂]


end Erdos361.Reciprocal
