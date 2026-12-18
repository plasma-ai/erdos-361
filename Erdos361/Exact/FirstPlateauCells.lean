module

import all Erdos361.UpperBound.Rows.Row1.MiddleReplay
public import Erdos361.Exact.FirstPlateauWindows
import Erdos361.Exact.FirstPlateauMargins

public import Erdos361.Certificates.Row1Middle.Cover
public import Erdos361.UpperBound.Rows.Row1.Short
import Erdos361.UpperBound.Rows.T5b.Reverse
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The strict bound across the middle cells -/

@[expose] public section

open Filter

namespace Erdos361.Row1.FirstPlateau

open Shared Certificates Certificates.MovingCells Certificates.Row1Middle

theorem middle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : shortEnd ≤ a) (ha' : a ≤ 59 / 1000) (hex : 1 / 20 ≤ P (79 / 280))
    (hrows : Rows) : False := by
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
  have hstrict := List.all_eq_true.mp cells_checked c hc
  have h := T5b.profile_le_of_cell hP haPos hstrict hs₀ hs₁ ha₀ ha₁ (by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hfin := hrows U S P a hP h420 hex c hc ha₀ ha₁ r' hr'
    have hcost (u v : ℝ) : r'.row.cost u v = r'.row.cost00.val := by
      unfold Row.cost SelectedRow.row
      ring
    rw [hcost]
    exact hfin)
  change P (79 / 280) ≤ ((SQ.ofNat 0).val : ℝ) * (79 / 280) +
    ((SQ.ofNQ (NQ.ofFrac 4999999999 100000000000)).val : ℝ) at h
  rw [SQ.val_ofNQ, NQ.val_ofFrac _ (by decide : 0 < 100000000000), SQ.val_ofNat] at h
  norm_num at h
  linarith

end Erdos361.Row1.FirstPlateau
