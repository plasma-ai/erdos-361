module

public import Erdos361.UpperBound.Rows.Row1.QuarterPair
import all Erdos361.UpperBound.Rows.Row1.QuarterPair

public import Erdos361.UpperBound.Rows.Row1.Short
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Anchors.ConductorTail
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Rows.Row19.ReceiverWindows
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The quarter-pair rate at equality -/

@[expose] public section

open Filter Topology OpenMathAgents
open scoped Pointwise

namespace Erdos361.Row1.FirstPlateau

open Shared

/-- The finite comparison of the normalized quarter-pair supports and prefix widths. -/
def QuarterComparison : Prop :=
  ∀ (e d : ℕ) [NeZero e], e ∈ quarterPairOrders → 0 < d → d < e → d ∣ e →
    Nat.gcd 420 e ∣ d → ∀ (D T : Finset (ZMod e)), 0 ∈ D → D.card = quarterPairRank e - 1 →
    (d : ZMod e) ∉ (D + D) + (D + D) → 0 ∉ T →
    (d : ZMod e) ∉ D + insert 0 T + insert 0 T →
    ∀ z μ, QuarterPairWidths (d : ZMod e) D T z μ → ∑ r, μ r < (e : ℝ) / 20

/-- The fourfold-pair projection estimate used by both integrals and the middle cells. -/
def QuarterCap : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y u v : ℝ} {y : ℕ → ℕ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 1 / 20 ≤ P (79 / 280) →
    IsActualPeriod U S y Y → 0 ≤ u → u ≤ v → v ≤ 79 / 280 → 4 * (u + v) ≤ 1 + Y →
    windowMass P Y u + windowMass P Y v ≤ Y * (2 / 7)

theorem quarter_cap (hcompare : QuarterComparison) : QuarterCap := by
  classical
  intro U S P a Y u v y hP h420 hmass hy hu huv _ hbud
  by_contra! hex
  obtain ⟨e, he, b, D, hE, hb₀, hb, hD₀, hDcard, hmiss, htail⟩ :=
    quarterPair_excess_tail hP h420 hy hu huv hbud hex
  let _ : NeZero e := he
  have he₀ : 0 < e := Nat.pos_of_ne_zero he.ne
  let s : ℝ := 79 / 280
  have hs : 0 ≤ s := by norm_num [s]
  obtain ⟨d, hd₀, hdlt, hdiv, hg, f, hf⟩ := quarterPair_normalize h420 hb hb₀
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs e
  obtain ⟨_, z, hz₀, hzcap, hz, hmissK, htailZ⟩ :=
    Anchors.exists_lastOmittedMultiple U he₀ hP.le_atTop (by norm_num) (htail 0 hD₀)
  have hzero := Anchors.zeroLabelMass_le_of_lastOmission he₀ hP.le_atTop hs hL hz hmissK
  have hzs : z ≤ s := hzcap.trans (by norm_num [s])
  rw [max_eq_left hzs] at hzero
  let D' := D.map f.symm.toEmbedding
  let m := fun r => μ (f r)
  let T := Finset.univ.filter fun r : ZMod e => r ≠ 0 ∧ 0 < m r
  have hDmap : D'.map f.toEmbedding = D := by
    ext r
    constructor
    · intro hr
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      change f (f.symm p) ∈ D
      simpa only [f.apply_symm_apply] using hp
    · intro hr
      exact Finset.mem_map.mpr ⟨f.symm r, Finset.mem_map.mpr ⟨r, hr, rfl⟩, f.apply_symm_apply r⟩
  have hD'mem (r : ZMod e) (hr : r ∈ D') : f r ∈ D := by
    rw [← hDmap]
    exact Finset.mem_map.mpr ⟨r, hr, rfl⟩
  have hD'₀ : (0 : ZMod e) ∈ D' := Finset.mem_map.mpr ⟨0, hD₀, map_zero f.symm⟩
  have hD'card : D'.card = quarterPairRank e - 1 := by simpa [D'] using hDcard
  have hT₀ : (0 : ZMod e) ∉ T := by simp [T]
  have hT (r : ZMod e) (hr : r ∈ T) : 0 < μ (f r) := (Finset.mem_filter.mp hr).2.2
  have ht (r : ZMod e) (hr : r ∉ insert 0 T) : m r = 0 := by
    apply le_antisymm _ (labelMass_nonneg hL (f r))
    by_contra! hp
    have hr₀ : r ≠ 0 := fun h => hr (h ▸ Finset.mem_insert_self _ _)
    exact hr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀, hp⟩))
  have hsite (r : ZMod e) : m r ≤ s := by
    by_cases hr : 0 < m r
    · obtain ⟨_, _, hlim⟩ := hL.least (f r) hr
      have hl : 0 ≤ lam (f r) := ge_of_tendsto' hlim fun _ => by positivity
      change μ (f r) ≤ s
      linarith [(labelPacking he₀ hP hs hL hr).1]
    · linarith
  have hgroup (j : Fin 4) (r : ZMod e) (hr : r ∈ quarterPairGroups D' j) :
      f r ∈ quarterPairGroups D j := by
    have hmap : (quarterPairGroups D' j).map f.toEmbedding = quarterPairGroups D j := by
      fin_cases j
      · change ({0} : Finset (ZMod e)).map f.toEmbedding = {0}
        rw [Finset.map_singleton]
        change ({f 0} : Finset (ZMod e)) = {0}
        rw [map_zero]
      · exact hDmap
      · change (D' + D').map f.toEmbedding = D + D
        rw [quarterPair_map_add, hDmap]
      · change (D' + D' + D').map f.toEmbedding = D + D + D
        rw [quarterPair_map_add, quarterPair_map_add, hDmap]
    rw [← hmap]
    exact Finset.mem_map.mpr ⟨r, hr, rfl⟩
  have hmiss' : (d : ZMod e) ∉ (D' + D') + (D' + D') := by
    intro h
    have h' : f (d : ZMod e) ∈ ((D' + D') + (D' + D')).map f.toEmbedding :=
      Finset.mem_map.mpr ⟨d, h, rfl⟩
    exact hmiss (by simpa only [hf, quarterPair_map_add, hDmap] using h')
  have hcost (r : ZMod e) (hr : r ∈ insert 0 T) : LabelCost U S e (f r) s := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [map_zero]
      obtain ⟨w, hw, hbound⟩ := labelCost_zero (l := U) (S := S) e
      exact ⟨w, hw, fun ε hε => (hbound ε hε).mono fun n hn =>
        hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))⟩
    · obtain ⟨w, hw, hbound⟩ := labelCost_of_leastScale hP.le_atTop hL (hT r hr)
      have hle := (labelPacking he₀ hP hs hL (hT r hr)).1
      exact ⟨w, hw, fun ε hε => (hbound ε hε).mono fun n hn =>
        hn.trans (mul_le_mul_of_nonneg_right (by linarith [hT r hr]) (Nat.cast_nonneg n))⟩
  have hmissT : (d : ZMod e) ∉ D' + insert 0 T + insert 0 T := by
    intro h
    obtain ⟨r, hr, q, hq, hrq⟩ := Finset.mem_add.mp h
    obtain ⟨c, hc, p, hp, rfl⟩ := Finset.mem_add.mp hr
    have h₁ := labelTail_add_labelCost (by norm_num) (htail _ (hD'mem c hc)) (hcost p hp)
    have h₂ := labelTail_add_labelCost (by linarith) h₁ (hcost q hq)
    have hh := (congrArg f hrq).trans hf
    rw [map_add, map_add] at hh
    rw [hh] at h₂
    linarith [one_le_of_labelTail_target hP hb h₂, show s = 79 / 280 from rfl]
  have hw : QuarterPairWidths (d : ZMod e) D' T z m := by
    refine ⟨⟨hz₀, hzcap⟩, fun r => labelMass_nonneg hL (f r), ht, ?_, hsite, ?_⟩
    · simpa [m, s] using (show μ 0 ≤ s - z / 2 by linarith)
    · intro k w j hW hhit
      have hmem : f ((d : ZMod e) - ∑ i, w i) ∈ quarterPairGroups D j := hgroup j _ hhit
      rw [map_sub, map_sum, hf] at hmem
      have htail' := quarterPair_groupTail hP htailZ htail j hmem
      have hpos : 0 ≤ quarterPairHeight z j := by
        unfold quarterPairHeight
        split_ifs
        · exact hz₀
        · positivity
      exact labelTailRow hP hL hs he₀ hb (fun i => f (w i)) (fun i => hT _ (hW i)) hpos htail'
  have hle := hcompare e d hE hd₀ hdlt hdiv hg D' T hD'₀ hD'card hmiss' hT₀ hmissT z m hw
  have hsum : ∑ r, m r = (e : ℝ) * P s :=
    (f.toEquiv.sum_comp μ).trans (sum_labelMass hP.toIsProfile hL)
  rw [hsum] at hle
  have hle' : (e : ℝ) * P s < e * (1 / 20) := by
    simpa only [div_eq_mul_inv, one_mul] using hle
  exact (not_lt_of_ge hmass)
    ((mul_lt_mul_iff_of_pos_left (Nat.cast_pos.mpr he₀ : (0 : ℝ) < e)).mp hle')

end Erdos361.Row1.FirstPlateau
