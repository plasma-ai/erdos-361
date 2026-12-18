module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeW32Geometry
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row25.LowerWedgeFibers
import Mathlib.Tactic.Linarith

/-! # The bounded actual quotient of a compressed W32 word -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row25

open Shared LowerWedgeW32Recipe

/-- Each compressed support is itself missing the target, because its
positive multiplicity includes it as a slot of the whole word. -/
private theorem support_misses {W : LowerWedgeW32Recipe} {e : ℕ}
    (A : ℕ → Finset (ZMod e)) (hzero : ∀ i, (0 : ZMod e) ∈ A i)
    (hpos : ∀ i < W.slots.length, 0 < W.copies i) {b : ZMod e}
    (hmiss : b ∉ sumFinset (fun j : Fin W.expanded.length => A (W.expanded.get j)))
    {i : ℕ} (hi : i < W.slots.length) : b ∉ A i := by
  classical
  intro hb
  obtain ⟨j, hj⟩ := W.exists_expanded_get hi (hpos i hi)
  apply hmiss
  refine (mem_sumFinset_iff _ _).mpr ⟨fun k => if k = j then b else 0, ?_, ?_⟩
  · intro k
    by_cases h : k = j
    · subst k
      have hj' : W.expanded[j.val] = i := hj
      simpa [hj'] using hb
    · simpa only [ite_eq_right h] using hzero (W.expanded.get k)
  · simp

/-- Integer capacities on an expanded word give the compressed repeat limit. -/
private theorem repeatLimit_expanded (W : LowerWedgeW32Recipe) (i : ℕ) :
    (∑ j : Fin W.expanded.length, W.inherits (W.expanded.get j) i) = W.repeatLimit i := by
  simpa only [repeatLimit, smul_eq_mul] using W.sum_expanded (fun j => W.inherits j i)

/-- In a bounded actual order, the compressed support vector and the physical
fibers independently supply all inputs of the selected scalar certificate. -/
theorem lowerWedge_W32_bounded
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (hy : IsActualPeriod U S y a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    {W : LowerWedgeW32Recipe} {floor : ℕ → ℚ} {cap : ℚ} {e : ℕ} [NeZero e]
    (hcheck : W.ordersOK floor cap = true) (he₀ : W.orderFloor ≤ e) (he₁ : e < 97)
    (hpos : ∀ i < W.slots.length, 0 < W.copies i)
    (A : ℕ → Finset (ZMod e)) (b : ZMod e) (hb : b ≠ 0)
    (hzero : ∀ i, (0 : ZMod e) ∈ A i)
    (hmiss : b ∉ sumFinset (fun j : Fin W.expanded.length => A (W.expanded.get j)))
    (haper : Aperiodic (sumFinset (fun j : Fin W.expanded.length => A (W.expanded.get j))))
    (hcredit : (∑ j : Fin W.expanded.length, (A (W.expanded.get j)).card) + 2 ≤ e + W.expanded.length)
    (hnest : ∀ i < W.slots.length, ∀ j < W.slots.length, i < j → A j ⊆ A i)
    (hword : 2 ≤ W.expanded.length)
    (t : ℕ → ℝ) (T : ℕ → ℕ → ℕ)
    (hactual : ∀ᶠ n in U, e ∣ y n ∧ (n : ZMod e) = b ∧
      ∀ i < W.slots.length, rowResidues (S n) e (T i n) = A i)
    (hfit : ∀ i < W.slots.length, ∀ j < W.slots.length, ∀ n,
      W.inherits i j * T j n ≤ T i n)
    (hT : ∀ i < W.slots.length, Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (t i)))
    (ht₀ : ∀ i < W.slots.length, 0 ≤ t i)
    (ht₁ : ∀ i < W.slots.length, t i ≤ ((W.times[i]?).getD 0 : ℝ))
    (ha : a ≤ (W.upper : ℝ))
    (hw : ∀ i < W.slots.length, min a (max 0 (t i - a)) ≤ ((W.hosts[i]?).getD 0 : ℝ))
    (hfloor : 0 ≤ floor e) (hn : 0 < floor e → ¬ LabelTail U S e 0 (floor e : ℝ))
    (hbare : (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * windowMass P a (t i)) ≤
      (W.bareCost e : ℝ) - W.trimFee) :
    (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * windowMass P a (t i)) ≤
      (cap : ℝ) - W.trimFee := by
  classical
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  obtain ⟨n, hnD, -, hnb, hAn⟩ := (h4620.and hactual).exists
  have hnmiss : ¬ e ∣ n := fun hd => hb (hnb.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr hd))
  have hemiss : ¬ e ∣ 4620 := fun hd => hnmiss (hd.trans hnD)
  have heven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hnD)
  have hfixed : (∑ j : Fin W.expanded.length, (A (W.expanded.get j)).card) +
      2 + W.fixedCharge e ≤ e + W.expanded.length := by
    by_cases h : W.slots.all (fun s => s.2 % 2 == 0) = true
    · have hh (i : ℕ) (hi : i < W.slots.length) : W.copies i % 2 = 0 := by
        have hc := List.all_eq_true.mp h _ (List.getElem_mem hi)
        simpa [copies, List.getElem?_eq_getElem hi] using hc
      have hlen := W.sum_expanded_half hh (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlen
      have hhalf : 1 ≤ (W.expandedBy (fun j => W.copies j / 2)).length := by omega
      have hc := W.expanded_halfCredit A (fun i => ⟨0, hzero i⟩) hh heven hhalf haper
        (by rwa [hnb])
      simpa [fixedCharge, h] using hc
    · simpa [fixedCharge, h] using hcredit
  let r := W.rankVector A
  have hlen : r.length = W.slots.length := by simp [r, rankVector]
  have hr := W.rankVector_admissible A (fun i _ => hzero i) hpos hnest hfixed
  have hrank (i : ℕ) (hi : i < r.length) : (r[i]?).getD 0 = (A i).card - 1 := by
    have hi' : i < W.slots.length := hlen ▸ hi
    simp [r, rankVector, hi']
  have hfin (i : ℕ) : i < r.length → i < W.slots.length := by simp [hlen]
  have hAc : ∀ j : Fin W.expanded.length, rowResidues (S n) e (T (W.expanded.get j) n) =
      A (W.expanded.get j) := fun j => hAn _ (W.expanded_get_lt j)
  have hmissn : (n : ZMod e) ∉ sumFinset (fun j : Fin W.expanded.length =>
      rowResidues (S n) e (T (W.expanded.get j) n)) := by
    simpa only [hAc, hnb] using hmiss
  have hcost (nonzero : ℚ) (hc : lowerWedgeRankOK (W.rankCell e nonzero) = true) :
      lowerWedgeRankCost (W.rankCell e nonzero) r ≤ nonzero := by
    let : NeZero (W.rankCell e nonzero).order := inferInstanceAs (NeZero e)
    refine lowerWedgeRankOK_of_supports hc hnD hnmiss hr A (fun i _ => hzero i) hrank ?_ ?_ ?_
    · intro i hi z hz k hk
      have hz' : z ∈ rowResidues (S n) e (T i n) := by rwa [hAn i (hfin i hi)]
      have hlimit : ((W.rankCell e nonzero).repeatLimits[i]?).getD 0 = W.repeatLimit i := by
        simp only [rankCell, List.getElem?_map, List.getElem?_range (hfin i hi),
          Option.map_some, Option.getD_some]
      exact lowerWedge_inheritedRepeat hmissn (fun j => W.inherits (W.expanded.get j) i)
        (fun j => hfit _ (W.expanded_get_lt j) i (hfin i hi) n) hz'
        (by rw [repeatLimit_expanded, ← hlimit]; exact Nat.succ_le_of_lt (hk.trans_le (min_le_right _ _)))
    · intro i hi j hj _
      change W.inherits i j • A j ⊆ A i
      rw [← hAn i (hfin i hi), ← hAn j (hfin j hj)]
      exact lowerWedge_inherit (hfit i (hfin i hi) j (hfin j hj) n)
    · intro i hi
      change (n : ZMod e) ∉ A i
      rw [hnb]
      exact support_misses A hzero hpos hmiss (hfin i hi)
  have hdvd := hactual.mono fun _ hn => hn.1
  have hQex (i : ℕ) : ∃ Q : ℝ, Tendsto
      (fun n => (e : ℝ) * (windowFiber (S n) (y n) e (T i n) 0).card / n) U (𝓝 Q) := by
    obtain ⟨-, Q, -, hQ⟩ := lowerWedge_extract_rank_and_zero (T := T i) he hy hdvd
    exact ⟨Q, hQ⟩
  choose Q hQ using hQex
  have hR (i : ℕ) (hi : i < r.length) :
      ∀ᶠ n in U, (rowResidues (S n) e (T i n)).card - 1 ≤ (r[i]?).getD 0 := by
    filter_upwards [hactual] with n hactualn
    rw [hrank i hi, hactualn.2.2 i (hfin i hi)]
  have h := lowerWedge_W32_fixedPhysical hP hy hcheck he he₀ he₁ hemiss hlen t Q T hdvd
    (fun i hi => hT i (hfin i hi)) (fun i _ => hQ i) hR
    (fun i hi => ht₀ i (hfin i hi)) (fun i hi => ht₁ i (hfin i hi)) ha
    (fun i hi => hw i (hfin i hi)) hfloor hn (by simpa only [hlen] using hbare) hcost
  simpa only [hlen] using h

end Erdos361.Row25
