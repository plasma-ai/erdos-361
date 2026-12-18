module

public import Erdos361.UpperBound.General.LabelRows
public import Erdos361.UpperBound.General.Rank

/-! # Rank budgets with label-tail and label-cost data -/

@[expose] public section

open Filter
open scoped BigOperators

namespace Erdos361

open OpenMathAgents (mem_sumFinset_iff)

/-- **Limiting rank word.** The quotient rank test supplies the target using one label of the
tail support and one label per cost slot. At an omitted target these heights must add to at
least one. -/
theorem one_le_of_halfSupportRankLabelCosts {l : Filter ℕ} [l.NeBot]
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a C : ℝ} {e k : ℕ} [NeZero e]
    (hP : StandingProfile l S P a) (b : ZMod e) (hb : ∀ᶠ n : ℕ in l, (n : ZMod e) = b)
    (T : Finset (ZMod e)) (A : Fin k → Finset (ZMod e)) (j : Fin k → ℕ) (L : Fin k → ℝ)
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hA₀ : ∀ i, 0 ∈ A i)
    (hA : ∀ i, j i + 1 ≤ (A i).card)
    (hrank : ∀ d : ℕ, 1 < d → d ∣ e → (b.cast : ZMod d) ≠ 0 →
      halfSupportRank e d ≤ ∑ i, j i * d / e)
    (hC : 0 ≤ C) (htail : ∀ c ∈ T, LabelTail l S e c C)
    (hcost : ∀ i, ∀ r ∈ A i, LabelCost l S e r (L i)) :
    1 ≤ C + ∑ i, L i := by
  classical
  have hhit := mem_sumFinset_of_halfSupportRank T A j b hT₀ hT hA₀ hA hrank
  obtain ⟨f, hf, hsum⟩ := (mem_sumFinset_iff _ _).mp hhit
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : f (Fin.last k) ∈ T := by simpa using hf (Fin.last k)
  have hprev (i : Fin k) : f i.castSucc ∈ A i := by simpa using hf i.castSucc
  have hword := labelCost_sum fun i => hcost i (f i.castSucc) (hprev i)
  have htarget := labelTail_add_labelCost hC (htail _ hlast) hword
  rw [add_comm (f (Fin.last k)), hsum] at htarget
  exact one_le_of_labelTail_target hP hb htarget

end Erdos361
