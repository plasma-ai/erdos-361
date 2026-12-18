module

public import Erdos361.Exact.ThirdPlateauCount
import Erdos361.Exact.EighthPlateauFiniteLeft
import Erdos361.Exact.EighthPlateauFiniteRight
import Erdos361.Exact.EighthPlateauFiniteShape
import Erdos361.Exact.OuterPairs

/-!
# Finite counts on the plateau starting at three eighths

The three bands give the same upper bound as the interval, with
one fewer prefix term when the midpoint is selected. The interval
construction attains the resulting bounds in both columns.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The lower and upper rank bounds use the same three split points.
The additional restriction at the midpoint applies to the upper sides. -/
theorem eighth_plateau_prefix {A P : Finset ℕ} {n N : ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 10 ≤ n) (hu : 5 * N ≤ 2 * n)
    (hP : P ⊆ Icc 1 N) (hPA : P ⊆ A) (ha : Avoids A n) (hs : n / 12 ≤ P.card)
    (hh : 10 ^ 10 * (Ioc (n / 4) (n / 3) \ P).card ≤ n ∨
      10 ^ 10 * (Ioc (n / 9) (n / 8) \ P).card ≤ n) :
    P.card + (if n / 2 ∈ A then 1 else 0) ≤ n / 12 + 3 := by
  rcases hh with hi | he
  · exact third_plateau_prefix (by omega) (by omega) hu hP hPA ha (by omega)
  have hav : Avoids P n := fun B hb => ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans hPA))
  have hlocal := eighth_plateau_local hd hn rfl hu hP hav he
  obtain ⟨E, R, S, T, hE, hR, hS, hT, hr, hs, ht, hleft⟩ :=
    eighth_plateau_split hd hn rfl hav hs hlocal
  obtain ⟨hright, hhalf⟩ := eighth_plateau_right hd hn rfl hav hE hR hS hT hr hs ht
  split
  · rename_i hmid
    have havoid : Avoids P (n / 2) := by
      intro B hb hsum
      have hsub := mem_powerset.mp hb
      have hnot : n / 2 ∉ B := fun h => by
        have := (mem_Icc.mp (hP (hsub h))).2
        omega
      apply ha (insert (n / 2) B) (mem_powerset.mpr (insert_subset hmid (hsub.trans hPA)))
      rw [sum_insert hnot, hsum]
      omega
    have := hhalf havoid
    omega
  · omega

theorem eighth_plateau_finite {n N : ℕ} (hd : 420 ∣ n) (hn : 10 ^ 10 ≤ n)
    (hl : n / 3 < N) (hu : 5 * N ≤ 2 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → n / 12 ≤ A.card →
      10 ^ 10 * (Ioc (n / 4) (n / 3) \ A).card ≤ n ∨
      10 ^ 10 * (Ioc (n / 9) (n / 8) \ A).card ≤ n) :
    intervalMaximumSize N n = n / 12 + 3 ∧
      intervalMaximumSize (n - N - 1) n = n / 2 - N + n / 12 + 2 := by
  obtain ⟨hlow, hhigh⟩ := third_plateau_lower (n := n) (by omega) (by omega) hl (by omega)
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) hlow
    intro A hA ha
    by_contra! h
    have := eighth_plateau_prefix hd hn hu hA (Subset.refl _) ha (by omega) (hc A hA ha (by omega))
    omega
  · refine le_antisymm (intervalMaximumSize_le ?_) hhigh
    intro A hA ha
    by_contra! h
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    have hsize : n / 12 ≤ (A ∩ Icc 1 N).card := by omega
    have hprefix := eighth_plateau_prefix hd hn hu inter_subset_right inter_subset_left ha hsize
      (hc _ inter_subset_right hav hsize)
    split at hprefix
    · omega
    · rename_i hmid
      have hpair : n / 2 ∈ (Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
        rw [mem_filter, mem_Ioc, show n - n / 2 = n / 2 by omega]
        exact ⟨⟨by omega, le_rfl⟩, hmid, hmid⟩
      have := card_pos.mpr ⟨_, hpair⟩
      omega

end Erdos361.Reciprocal
