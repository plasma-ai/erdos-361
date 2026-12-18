module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeW32Cutoffs
public import Erdos361.UpperBound.General.Labels
import Erdos361.Certificates.Row3Grid.Sound
import Erdos361.UpperBound.Rows.Row25.LowerWedgeFibers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combine the W32 finite-order recipe with physical fiber bounds -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row25

open Shared

open LowerWedgeW32Recipe

/-- Use the checked payment at the selected order. The rank premise refers to
the actual supports and is discharged by the inheritance checker. The fiber
premises all refer to that same quotient. -/
theorem lowerWedge_W32_orderScalar {W : LowerWedgeW32Recipe} {floor : ℕ → ℚ} {cap : ℚ}
    {e : ℕ} {r : List ℕ} (hcheck : W.ordersOK floor cap = true) (he : 0 < e)
    (he₀ : W.orderFloor ≤ e) (he₁ : e < 97) (hmiss : ¬ e ∣ 4620)
    (hlen : r.length = W.slots.length)
    (m q : ℕ → ℝ)
    (hbare : (∑ i ∈ Finset.range r.length, (W.copies i : ℝ) * m i) ≤
      (W.bareCost e : ℝ) - (W.trimFee : ℝ))
    (hrank : ∀ nonzero : ℚ, lowerWedgeRankOK (W.rankCell e nonzero) = true →
      lowerWedgeRankCost (W.rankCell e nonzero) r ≤ nonzero)
    (hhost : ∀ i < r.length, (e : ℝ) * m i ≤
      ((r[i]?).getD 0 : ℝ) * ((W.hosts[i]?).getD 0 : ℝ) + q i)
    (hq : ∀ i < r.length, q i ≤ (W.zeroWidth (floor e) i : ℝ))
    (hpair : 0 < floor e → ∀ i < r.length, ∀ j < i,
      q i + q j ≤ (max W.upper ((W.times[i]?).getD 0 + (W.times[j]?).getD 0 - floor e) : ℚ)) :
    (∑ i ∈ Finset.range r.length, (W.copies i : ℝ) * m i) ≤ (cap : ℝ) - W.trimFee := by
  rcases ordersOK_cases hcheck he₀ he₁ hmiss with hb | ⟨nonzero, hcert, hzero⟩
  · have hb' : (W.bareCost e : ℝ) ≤ cap := by exact_mod_cast hb
    linarith only [hbare, hb']
  have hcopies (i : ℕ) :
      ((W.rankCell e nonzero).multiplicities[i]?).getD 0 = W.copies i := by
    simp only [rankCell, copies, List.getElem?_map]
    cases W.slots[i]? <;> rfl
  have htotal : (W.zeroTotal (floor e) : ℝ) =
      ∑ i ∈ Finset.range r.length, (W.copies i : ℝ) * (W.zeroWidth (floor e) i : ℝ) := by
    simp only [zeroTotal, Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul,
      Rat.cast_natCast, Certificates.Row3Grid.sum_range_list, hlen]
  have hdisc (i j : ℕ) :
      (W.pairDiscount (floor e) i j : ℝ) =
        min (W.copies i : ℝ) (W.copies j : ℝ) *
          ((W.zeroWidth (floor e) i : ℝ) + (W.zeroWidth (floor e) j : ℝ) -
            (max W.upper ((W.times[i]?).getD 0 + (W.times[j]?).getD 0 - floor e) : ℚ)) := by
    unfold pairDiscount
    push_cast
    rfl
  have h := lowerWedge_scalar_le_of_rank_and_pair (L := W.rankCell e nonzero)
    he (hrank _ hcert) m q (fun i => (W.zeroWidth (floor e) i : ℝ))
    (limit := (cap : ℝ) - W.trimFee) hhost hq ?_
  · simpa only [hcopies] using h
  · simp only [hcopies]
    rcases hzero with hbase | ⟨hC, i, hi, j, hj, hcost⟩
    · left
      have hc := (Rat.cast_le (K := ℝ)).mpr hbase
      push_cast at hc
      simpa only [htotal, rankCell] using hc
    · right
      have hi' : i < r.length := by simpa only [hlen] using hi
      refine ⟨i, hi', j, hj.trans hi', ne_of_gt hj, _, hpair hC i hi' j hj, ?_⟩
      have hc := (Rat.cast_le (K := ℝ)).mpr hcost
      push_cast at hc
      simpa only [htotal, hdisc, rankCell] using hc

/-- Supply all physical fiber premises for the checked bounded-order W32
scalar. Only the word credit and its actual rank certificate remain as inputs. -/
theorem lowerWedge_W32_fixedPhysical
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hy : IsActualPeriod U S y a)
    {W : LowerWedgeW32Recipe} {floor : ℕ → ℚ} {cap : ℚ} {e : ℕ} {r : List ℕ}
    (hcheck : W.ordersOK floor cap = true) (he : 0 < e) (he₀ : W.orderFloor ≤ e)
    (he₁ : e < 97) (hmiss : ¬ e ∣ 4620) (hlen : r.length = W.slots.length)
    (t Q : ℕ → ℝ) (T : ℕ → ℕ → ℕ)
    (hdvd : ∀ᶠ n in U, e ∣ y n)
    (hT : ∀ i < r.length, Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (t i)))
    (hQ : ∀ i < r.length, Tendsto
      (fun n => (e : ℝ) * (windowFiber (S n) (y n) e (T i n) 0).card / n) U (𝓝 (Q i)))
    (hR : ∀ i < r.length, ∀ᶠ n in U, (rowResidues (S n) e (T i n)).card - 1 ≤ (r[i]?).getD 0)
    (ht₀ : ∀ i < r.length, 0 ≤ t i)
    (ht₁ : ∀ i < r.length, t i ≤ ((W.times[i]?).getD 0 : ℝ))
    (ha : a ≤ (W.upper : ℝ))
    (hw : ∀ i < r.length, min a (max 0 (t i - a)) ≤ ((W.hosts[i]?).getD 0 : ℝ))
    (hfloor : 0 ≤ floor e) (hn : 0 < floor e → ¬ LabelTail U S e 0 (floor e : ℝ))
    (hbare : (∑ i ∈ Finset.range r.length, (W.copies i : ℝ) * windowMass P a (t i)) ≤
      (W.bareCost e : ℝ) - W.trimFee)
    (hrank : ∀ nonzero : ℚ, lowerWedgeRankOK (W.rankCell e nonzero) = true →
      lowerWedgeRankCost (W.rankCell e nonzero) r ≤ nonzero) :
    (∑ i ∈ Finset.range r.length, (W.copies i : ℝ) * windowMass P a (t i)) ≤ (cap : ℝ) - W.trimFee := by
  have hpair : 0 < floor e → ∀ i < r.length, ∀ j < r.length,
      Q i + Q j ≤ (max W.upper ((W.times[i]?).getD 0 + (W.times[j]?).getD 0 - floor e) : ℚ) := by
    intro hC i hi j hj
    have hC' : (0 : ℝ) < (floor e : ℝ) := by exact_mod_cast hC
    have hf := lowerWedge_zeroPair_limit hP.le_atTop he hy (hT i hi) (hT j hj) (hQ i hi)
      (hQ j hj) (ht₀ i hi) (ht₀ j hj) (by linarith [hy.pos]) hdvd (hn hC)
    push_cast
    exact hf.trans (max_le_max ha (by linarith [ht₁ i hi, ht₁ j hj]))
  refine lowerWedge_W32_orderScalar hcheck he he₀ he₁ hmiss hlen
    (fun i => windowMass P a (t i)) Q hbare hrank ?_ ?_ ?_
  · intro i hi
    have hm := lowerWedge_limit_le_rank_and_zero hP he hy (hT i hi) (hQ i hi) hdvd (hR i hi)
    exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left (hw i hi) (Nat.cast_nonneg _)) le_rfl)
  · intro i hi
    have hhost := (lowerWedge_zeroFiber_le_host hP he hy (hT i hi) hdvd (hQ i hi)).trans (hw i hi)
    by_cases hC : floor e = 0
    · simpa only [zeroWidth, hC, ite_true] using hhost
    · have hC' : 0 < floor e := by
        -- The conductor menu only uses nonnegative heights.
        exact lt_of_le_of_ne hfloor (Ne.symm hC)
      have hdouble := hpair hC' i hi i hi
      rw [zeroWidth, ite_eq_right hC]
      push_cast at hdouble ⊢
      have hl : ((W.times[i]?).getD 0 : ℝ) + ((W.times[i]?).getD 0 : ℝ) =
          2 * ((W.times[i]?).getD 0 : ℝ) := by ring
      rw [hl] at hdouble
      exact le_min hhost (by linarith only [hdouble])
  · intro hC i hi j hj
    exact hpair hC i hi j (hj.trans hi)

end Erdos361.Row25
