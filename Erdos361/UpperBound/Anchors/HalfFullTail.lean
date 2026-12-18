module

public import Erdos361.UpperBound.General.Fibers
public import Erdos361.UpperBound.General.Labels
import Mathlib.Tactic.Linarith

/-! # Limiting tails from two half-full window fibers -/

@[expose] public section

open Filter Topology

namespace Erdos361.Anchors

/-- **Limiting form.** If the combined fiber count eventually exceeds one label period, the sum
label contains a tail starting at the sum of the two limiting cutoffs minus the limiting period.
The two fibers may be the same. -/
theorem labelTail_of_halfFull_windowFibers {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T₁ T₂ : ℕ → ℕ} {a t u : ℝ} {e : ℕ} {α β : ZMod e} (hl : l ≤ atTop)
    (hx : ∀ᶠ n in l, 0 < x n ∧ x n ∈ S n) (he : 0 < e)
    (hxlim : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a))
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) l (𝓝 t))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) l (𝓝 u))
    (hfibers : ∀ᶠ n in l, e ∣ x n ∧
      x n / e < (windowFiber (S n) (x n) e (T₁ n) α).card +
        (windowFiber (S n) (x n) e (T₂ n) β).card) :
    LabelTail l S e (α + β) (t + u - a) := by
  intro ε hε
  have hlim : Tendsto (fun n => ((T₁ n : ℝ) + T₂ n - x n) / n) l (𝓝 (t + u - a)) := by
    simpa only [sub_div, add_div] using (hT₁.add hT₂).sub hxlim
  have hnear := hlim.eventually (gt_mem_nhds (show t + u - a < t + u - a + ε by linarith))
  filter_upwards [hnear, hx, hfibers, hl (eventually_gt_atTop 0)] with n
    hnlim ⟨hnx, hnxS⟩ ⟨hdiv, hcard⟩ hn
  intro z hz hzbound
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcut : ((T₁ n : ℝ) + T₂ n - x n) / n < t + u - a + ε := hnlim
  have hbudget : T₁ n + T₂ n < z + x n := by
    have hc := (div_lt_iff₀ hn').mp hcut
    exact_mod_cast (show (T₁ n : ℝ) + T₂ n < z + x n by linarith)
  exact mem_of_halfFull_windowFibers hnxS hnx he hdiv hcard hz hbudget

end Erdos361.Anchors
