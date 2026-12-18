module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeW32Bounded
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeConductorsGlobal
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.UpperRatioWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Dispatch the actual W32 word to its selected scalar certificate -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row25

open Shared LowerWedgeW32Recipe

/-- Interpret the trimmed W32 word using the closed-cutoff geometry. -/
theorem lowerWedge_W32_dispatch
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1 / 40 ≤ a) (has : a ≤ s) (hex : bound s < P s)
    {W : LowerWedgeW32Recipe} {cap : ℚ} (hc : W.ordersOK lowerWedgeGlobalFloor cap = true)
    (hword : 2 ≤ W.arity) (hpos : ∀ i < W.slots.length, 0 < W.copies i)
    (t : ℕ → ℝ) (h₀ : ∀ i < W.slots.length, 0 ≤ t i)
    (h₁ : ∀ i < W.slots.length, t i ≤ ((W.times[i]?).getD 0 : ℝ))
    (hfit : ∀ i < W.slots.length, ∀ j < W.slots.length, (W.inherits i j : ℝ) * t j ≤ t i)
    (hnest : ∀ i < W.slots.length, ∀ j < W.slots.length, i < j → t j ≤ t i)
    (hupper : a ≤ (W.upper : ℝ))
    (hhost : ∀ i < W.slots.length, min a (max 0 (t i - a)) ≤ ((W.hosts[i]?).getD 0 : ℝ))
    (hb : (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * t i) ≤ 1 + a)
    (hshape : W.orderFloor = 8 ∨ W.orderFloor = 64 ∧ 0 < W.slots.length ∧
      4 ≤ W.copies 0 ∧ t 0 = s ∧
      (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * t i) < 1 + a) :
    (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * windowMass P a (t i)) ≤
      (cap : ℝ) - W.trimFee := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP (by linarith)
  let v (i : Fin W.expanded.length) := t (W.expanded.get i)
  have hV : (∑ i, v i) = ∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * t i :=
    W.sum_expanded_real t
  have hlen : 2 ≤ W.expanded.length := by simpa only [length_expanded] using hword
  obtain ⟨T, hT, hbud, hclosure, hliteral⟩ :=
    lowerWedge_wordCutoffs hP hx v (fun i => h₀ _ (W.expanded_get_lt i)) (by rwa [hV])
  let E (i n : ℕ) : ℕ :=
    if hi : i < W.slots.length then T (W.representative hpos ⟨i, hi⟩) n else 0
  have hrep (i : Fin W.slots.length) : W.expanded.get (W.representative hpos i) = i.val :=
    congrArg Fin.val (W.compressed_representative hpos i)
  have hEt (i : ℕ) (hi : i < W.slots.length) :
      Tendsto (fun n => (E i n : ℝ) / n) U (𝓝 (t i)) := by
    simpa only [E, dite_eq_left hi, v, hrep ⟨i, hi⟩] using hT (W.representative hpos ⟨i, hi⟩)
  have hEfit (i : ℕ) (hi : i < W.slots.length) (j : ℕ) (hj : j < W.slots.length) (n : ℕ) :
      W.inherits i j * E j n ≤ E i n := by
    simpa only [E, dite_eq_left hi, dite_eq_left hj, v, hrep ⟨i, hi⟩, hrep ⟨j, hj⟩] using
      hclosure (W.representative hpos ⟨j, hj⟩) (W.representative hpos ⟨i, hi⟩)
        (W.inherits i j) (by simpa only [v, hrep ⟨i, hi⟩, hrep ⟨j, hj⟩] using hfit i hi j hj) n
  have hC : W.bareCost 97 ≤ cap := by
    exact decide_eq_true_eq.mp ((Bool.and_eq_true_iff.mp hc).1)
  have hc' := (Rat.cast_le (K := ℝ)).mpr hC
  unfold bareCost at hc'
  push_cast at hc'
  have hAr : (2 : ℝ) ≤ W.arity := by exact_mod_cast hword
  have hcoef : 0 ≤ 1 + ((W.arity : ℝ) - 2) / 97 := by linarith
  have hb' : (1 + ((W.expanded.length : ℝ) - 2) / 97) * a ≤ (cap : ℝ) - W.trimFee := by
    rw [length_expanded]
    nlinarith only [hc', mul_le_mul_of_nonneg_left hupper hcoef]
  have hsum := lowerWedge_scalar_of_boundedCases hP
    (h4620.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn) hlen hx hT hbud
    (fun i j hij => Eventually.of_forall fun n => by
      simpa only [Nat.cast_one, one_mul] using hclosure i j 1 (by simpa using hij) n)
    hb' (fun e b A he he' hbn hactual hzero hmiss haper hcredit hnestA hslot => by
      let _ : NeZero e := ⟨by omega⟩
      let B (i : ℕ) : Finset (ZMod e) :=
        if hi : i < W.slots.length then A (W.representative hpos ⟨i, hi⟩) else {0}
      have hB (i : Fin W.expanded.length) : B (W.expanded.get i) = A i := by
        let j := W.representative hpos (W.compressedIndex i)
        have hsame : v j = v i := congrArg t (hrep (W.compressedIndex i))
        simp only [B, dite_eq_left (W.expanded_get_lt i)]
        change A j = A i
        exact Finset.Subset.antisymm (hnestA j i hsame.le) (hnestA i j hsame.ge)
      have hBzero (i : ℕ) : (0 : ZMod e) ∈ B i := by
        by_cases hi : i < W.slots.length
        · simpa only [B, dite_eq_left hi] using hzero (W.representative hpos ⟨i, hi⟩)
        · simp [B, hi]
      have hactualB : ∀ᶠ n in U, e ∣ x n ∧ (n : ZMod e) = b ∧
          ∀ i < W.slots.length, rowResidues (S n) e (E i n) = B i := by
        filter_upwards [hactual] with n hn
        refine ⟨hn.1, hn.2.1, fun i hi => ?_⟩
        simpa only [E, B, dite_eq_left hi] using hn.2.2 (W.representative hpos ⟨i, hi⟩)
      have hfloorE : W.orderFloor ≤ e := by
        rcases hshape with h8 | ⟨h64, hp, h4, htop, hstrict⟩
        · simpa [h8] using he
        obtain ⟨R, hR, hfour⟩ := W.expanded_fourTop B hBzero hp h4
        simp only [hB] at hfour
        have hEtzero (n : ℕ) : E 0 n = ⌊s * n⌋₊ := by
          have ht := hliteral (by rwa [hV]) (W.representative hpos ⟨0, hp⟩) n
          simpa only [E, dite_eq_left hp, v, hrep ⟨0, hp⟩, htop] using ht
        have hw : ∀ᶠ n in U, 0 < e ∧ e ∣ x n ∧ (0 : ZMod e) ∈ R ∧
            let F := rowResidues (S n) e ⌊s * n⌋₊
            (n : ZMod e) ∉ ((F + F) + (F + F)) + R ∧ Aperiodic (((F + F) + (F + F)) + R) := by
          filter_upwards [hactualB] with n hn
          have hBtop := hn.2.2 0 hp
          rw [hEtzero] at hBtop
          exact ⟨by omega, hn.1, hR, by rwa [hBtop, hn.2.1, ← hfour],
            by rwa [hBtop, ← hfour]⟩
        have hh := upperRatio_fourFull_orderFloor hP h4620 hs hs' ha has hex hx (by linarith)
          (e := fun _ => e) (R := fun _ => R) hw
        obtain ⟨_, hh⟩ := hh.exists
        simpa [h64] using hh
      have hbare : (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * windowMass P a (t i)) ≤
          (W.bareCost e : ℝ) - W.trimFee := by
        rw [← W.sum_expanded_real]
        have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hslot i
        rw [← Finset.sum_div, ← Finset.sum_mul] at hh
        refine hh.trans ((div_le_iff₀ (show (0 : ℝ) < e by exact_mod_cast (by omega : 0 < e))).mpr ?_)
        have hcℝ : (∑ i, ((A i).card : ℝ)) + 2 ≤ (e : ℝ) + W.expanded.length := by
          exact_mod_cast hcredit
        have hlenℝ : (W.expanded.length : ℝ) = W.arity :=
          congrArg (fun n : ℕ => (n : ℝ)) W.length_expanded
        unfold bareCost
        push_cast
        have hprod := mul_le_mul_of_nonneg_right (show (∑ i, ((A i).card : ℝ)) ≤ e + W.arity - 2
          by linarith only [hcℝ, hlenℝ]) hx.pos.le
        have hcoef' : 0 ≤ 1 + ((W.arity : ℝ) - 2) / e := by
          have hepos : 0 ≤ (e : ℝ) := Nat.cast_nonneg _
          exact add_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hAr) hepos)
        have hp := mul_le_mul_of_nonneg_left hupper hcoef'
        have heR : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
        have hp' := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
        have heq (q : ℝ) :
            ((1 + ((W.arity : ℝ) - 2) / e) * q) * e = ((e : ℝ) + W.arity - 2) * q := by
          field_simp [heR]
          ring
        rw [heq a, heq (W.upper : ℝ)] at hp'
        have htarget : (((W.upper : ℝ) * (1 + ((W.arity : ℝ) - 2) / e) +
            W.trimFee - W.trimFee) * e) = ((e : ℝ) + W.arity - 2) * W.upper := by
          calc
            _ = ((1 + ((W.arity : ℝ) - 2) / e) * (W.upper : ℝ)) * e := by ring
            _ = _ := heq _
        rw [htarget]
        exact hprod.trans hp'
      have hphys := lowerWedge_W32_bounded hP hx h4620 hc hfloorE he' hpos B b hbn hBzero
        (by simpa only [hB] using hmiss) (by simpa only [hB] using haper)
        (by simpa only [hB] using hcredit)
        (fun i hi j hj hij => by
          simpa only [B, dite_eq_left hi, dite_eq_left hj] using
            hnestA _ _ (by simpa only [v, hrep ⟨j, hj⟩, hrep ⟨i, hi⟩] using hnest i hi j hj hij))
        hlen t E hactualB hEfit hEt h₀ h₁ hupper hhost
        (lowerWedgeGlobalFloor_nonneg e)
        (lowerWedge_noTail_of_globalFloor hP h4620 hs hs' ha has hex) hbare
      exact (W.sum_expanded_real _).le.trans hphys)
  exact (W.sum_expanded_real _).ge.trans hsum

end Erdos361.Row25
