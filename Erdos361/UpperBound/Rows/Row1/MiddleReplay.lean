module

public import Erdos361.Certificates.Row1Middle.Cover
public import Erdos361.UpperBound.Rows.Row1.Short
import Erdos361.UpperBound.Rows.T5b.Reverse
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Replay of the selected middle-scale inequalities for Row 1 -/

@[expose] public section

open Filter

namespace Erdos361.Row1

open Shared Certificates Certificates.MovingCells Certificates.Row1Middle

/-- The physical inequalities of the selected ledger, with the source kind retained
on each row. The numerical cover and weighted costs are checked separately. -/
def SelectedMiddleRows : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 1 / 20 < P (79 / 280) →
    ∀ c ∈ cells, (c.lo.val : ℝ) ≤ a → a ≤ c.hi.val → ∀ r ∈ c.rows,
      (∑ i ∈ Finset.range c.bins, coeff r.row i * windowMass P a (79 / 280 - i * a)) ≤
        (r.row.cost00.val : ℝ)

/-- Checked dual loads pay for the whole prefix once each selected inequality is established. -/
theorem scaled_middle_of_selected_rows (hrows : SelectedMiddleRows) :
    ScaledPrefixBound 420 (79 / 280) (1 / 20) shortEnd (59 / 1000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ ha ha' hex => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hcutoff : ((NQ.ofFrac 79 280).val : ℝ) = 79 / 280 := by
    rw [NQ.val_ofFrac _ (by decide : 0 < 280)]
    norm_num
  have hstart : ((NQ.ofFrac 227911 10329634).val : ℝ) = shortEnd := by
    rw [NQ.val_ofFrac _ (by decide : 0 < 10329634)]
    norm_num [shortEnd]
  have hstop : ((NQ.ofFrac 59 1000).val : ℝ) = 59 / 1000 := by
    rw [NQ.val_ofFrac _ (by decide : 0 < 1000)]
    norm_num
  obtain ⟨C, hC, hcheck, hs₀, hs₁, ha₀, ha₁⟩ := slabOK_sound slab_checked
    (s := 79 / 280) (a := a)
    (by change ((NQ.ofFrac 79 280).val : ℝ) ≤ _; exact hcutoff.le)
    (by change _ ≤ ((NQ.ofFrac 79 280).val : ℝ); exact hcutoff.ge)
    (by change ((NQ.ofFrac 227911 10329634).val : ℝ) ≤ a; rwa [hstart])
    (by change a ≤ ((NQ.ofFrac 59 1000).val : ℝ); rwa [hstop])
    (by
      change ((NQ.ofFrac 227911 10329634).val : ℝ) < (NQ.ofFrac 59 1000).val
      rw [hstart, hstop]
      norm_num [shortEnd])
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num [shortEnd]) ha
  have h := T5b.profile_le_of_cell hP haPos hcheck hs₀ hs₁ ha₀ ha₁ (by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hfin := hrows U S P a hP h420 hex c hc ha₀ ha₁ r' hr'
    have hcost (u v : ℝ) : r'.row.cost u v = r'.row.cost00.val := by
      unfold Row.cost SelectedRow.row
      ring
    rw [hcost]
    exact hfin)
  apply hex.not_ge
  change P (79 / 280) ≤ ((SQ.ofNat 0).val : ℝ) * (79 / 280) +
    ((SQ.ofNQ (NQ.ofFrac 1 20)).val : ℝ) at h
  rw [SQ.val_ofNQ, NQ.val_ofFrac _ (by decide : 0 < 20), SQ.val_ofNat] at h
  norm_num at h ⊢
  exact h

/-- Pay for shortening a pair of windows to the available sum of cutoff heights. -/
theorem windowMass_pair_le_with_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y u v T r : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v) (hT : 0 ≤ T)
    (hcap : ∀ u' v' : ℝ, 0 ≤ u' → u' ≤ v' → v' ≤ v → u' + v' ≤ T →
      windowMass P Y u' + windowMass P Y v' ≤ Y * r) :
    windowMass P Y u + windowMass P Y v ≤ Y * r + max 0 (u + v - T) := by
  rcases le_or_gt (u + v) T with h | h
  · exact (hcap u v hu huv le_rfl h).trans (le_add_of_nonneg_right (le_max_left _ _))
  let u' := min u (T / 2)
  let v' := T - u'
  have hu' : 0 ≤ u' := le_min hu (by linarith)
  have hu'₂ : u' ≤ T / 2 := min_le_right _ _
  have hu'u : u' ≤ u := min_le_left _ _
  have huv' : u' ≤ v' := by dsimp [v']; linarith
  have hv'v : v' ≤ v := by
    dsimp [v', u']
    rcases le_or_gt u (T / 2) with h₁ | h₁
    · rw [min_eq_left h₁]
      linarith
    · rw [min_eq_right h₁.le]
      linarith
  have hsmall := hcap u' v' hu' huv' hv'v (by dsimp [v']; linarith)
  have hlip := (windowMassBounds (U : Filter ℕ) S P y Y hP.toIsProfile hy).2.1
  have hleft := hlip _ _ hu'u
  have hright := hlip _ _ hv'v
  have hsum : u' + v' = T := by dsimp [v']; ring
  rw [max_eq_right (by linarith)]
  linarith

end Erdos361.Row1
