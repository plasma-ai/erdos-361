module

public import Erdos361.UpperBound.General.LabelRows
public import Erdos361.UpperBound.Rows.Row10.ShortConductor
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The minimum and hole rows of the upper-cutoff conductor argument -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row10

/-- A conductor is a tail in the zero residue class. -/
theorem HasConductor.labelTail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {C : ℝ}
    (h : HasConductor U S e C) : LabelTail U S e 0 C := by
  intro ε hε
  exact (h (C + ε) (by linarith)).mono fun _ hn z hz hC =>
    hn z ((ZMod.natCast_eq_zero_iff z e).mp hz) hC

/-- A tail in the zero residue class supplies a conductor. -/
theorem hasConductor_of_labelTail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {C : ℝ}
    (h : LabelTail U S e 0 C) : HasConductor U S e C := by
  intro θ hθ
  simpa only [add_sub_cancel] using (h (θ - C) (sub_pos.mpr hθ)).mono fun _ hn z hz =>
    hn z ((ZMod.natCast_eq_zero_iff z e).mpr hz)

/-- Increasing the ceiling preserves a conductor. -/
theorem HasConductor.mono {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {C C' : ℝ}
    (h : HasConductor U S e C) (hC : C ≤ C') : HasConductor U S e C' :=
  fun _ hθ => h _ (hC.trans_lt hθ)

/-- The two upper-cutoff word rows, with their residue labels expressed in `ZMod e`. -/
structure ConductorProfileRows {e : ℕ} (s C : ℝ) (b : ZMod e) (μ : ZMod e → ℝ) : Prop where
  /-- Every class uses a nonnegative width. -/
  nonneg : ∀ r, 0 ≤ μ r
  /-- No class uses more than the full cutoff. -/
  site : ∀ r, μ r ≤ s
  /-- The target class has zero mass. -/
  absent : μ b = 0
  /-- Minima and the zero-class deficit give two bounds on target words. -/
  word : ∀ rs : List (ZMod e), (∀ r ∈ rs, 0 < μ r) → rs.sum = b →
    (rs.map μ).sum ≤ (rs.length : ℝ) * s - 1 + C ∧
    μ 0 + (rs.map μ).sum ≤ s + max 0 ((rs.length : ℝ) * s - 1)

/-- The conductor rows follow from the profile least-scale and sumset-growth rows. -/
theorem conductorProfileRows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {e : ℕ} {b : ZMod e} {μ lam : ZMod e → ℝ} (he : 0 < e)
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hCs : C ≤ s) (hbudget : s + C ≤ 1)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (htail : LabelTail U S e 0 C) :
    ConductorProfileRows s C b μ := by
  have hnonneg := labelMass_nonneg hL
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hsite (r : ZMod e) : μ r ≤ s :=
    (labelMass_le_width he hP hs hL r).trans (max_le hs (by linarith))
  have htarget : b ≠ 0 := by
    intro h
    subst b
    linarith [one_le_of_labelTail_target hP hb htail]
  have hmin {k : ℕ} (r : Fin k → ZMod e) (hr : ∀ i, 0 < μ (r i)) (hsum : ∑ i, r i = b) :
      (∑ i, μ (r i)) ≤ (k : ℝ) * s - 1 + C :=
    labelTailRow hP hL hs he hb r hr hC (by simpa only [hsum, sub_self] using htail)
  refine ⟨hnonneg, hsite, ?_, ?_⟩
  · apply le_antisymm _ (hnonneg b)
    by_contra! hm
    have h := hmin (k := 1) (fun _ => b) (fun _ => hm) (by simp)
    simp at h
    linarith
  · intro rs hpos hrs
    let r (i : Fin rs.length) := rs[i.val]
    have hsum : ∑ i, r i = b := by
      rw [← List.sum_ofFn, show List.ofFn r = rs from List.ofFn_getElem]
      exact hrs
    have hu : (∑ i, μ (r i)) = (rs.map μ).sum := by
      rw [← List.sum_ofFn, show List.ofFn (fun i => μ (r i)) = rs.map μ from
        List.ofFn_getElem_eq_map rs μ]
    have hpos' (i : Fin rs.length) : 0 < μ (r i) := hpos _ (List.getElem_mem i.isLt)
    have hlen : 1 ≤ rs.length := by
      cases rs with
      | nil => exact (htarget (by simpa using hrs.symm)).elim
      | cons _ _ => simp
    have hcost : LabelCost U S e (b - ∑ i, r i) 0 := by
      simpa only [hsum, sub_self] using labelCost_zero (l := (U : Filter ℕ)) (S := S) e
    refine ⟨hu ▸ hmin r hpos' hsum, ?_⟩
    have h := labelDeficitRow Shared.sumsetGrowth hP hL hs he hb hlen r hpos' (by norm_num) hcost htail
    rwa [hu, add_zero, max_eq_left (sub_nonpos.mpr hCs), add_zero] at h

end Erdos361.Row10
