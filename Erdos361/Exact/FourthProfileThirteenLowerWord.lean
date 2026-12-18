module

public import Erdos361.Exact.FourthProfileThirteenData
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeW32Bounded
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeConductorsGlobal
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.HighPureRows
import Erdos361.UpperBound.Rows.Row25.LowerWedgeNonWord
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Mixed words under the order and conductor bounds at equality -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Row25 Shared Row25.LowerWedgeW32Recipe

/-- Exclusion of all positive heights in the lower-wedge table. -/
def FourthThirteenLowerTails (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  ∀ {e : ℕ}, 0 < lowerWedgeGlobalFloor e → ¬ LabelTail U S e 0 (lowerWedgeGlobalFloor e : ℝ)

/-- Only the full fourfold word needs the stronger lower bound on the order. -/
def FourthThirteenLowerBounded (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (s : ℝ) : Prop :=
  ∀ {e : ℕ}, (∀ᶠ n in U, 0 < e ∧ e ∣ leastPositive (S n) ∧
    let A := rowResidues (S n) e ⌊s * n⌋₊
    (n : ZMod e) ∉ (A + A) + (A + A) ∧ Aperiodic ((A + A) + (A + A))) → 64 ≤ e

/-- Interpret the trimmed W32 word using the closed-cutoff geometry. -/
private theorem fourth_thirteen_dispatch
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 40 ≤ a) (htail : FourthThirteenLowerTails U S)
    (hbound : FourthThirteenLowerBounded U S s)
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
        rw [h64]
        apply hbound (e := e)
        filter_upwards [hw] with n hn
        obtain ⟨he, hd, hzero, hmiss, haper⟩ := hn
        refine ⟨he, hd, ?_, Aperiodic.of_add haper⟩
        intro h
        exact hmiss (by simpa only [add_zero] using Finset.add_mem_add h hzero)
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
        (htail (e := e)) hbare
      exact (W.sum_expanded_real _).le.trans hphys)
  exact (W.sum_expanded_real _).ge.trans hsum

open Certificates.Row25High

/-- The checked W32 recipe supplies the sparse row used by the exact dual. -/
theorem fourth_thirteen_word {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {L : LowerWedgeCell} {W : LowerWedgeW32Recipe}
    {r : Certificates.Row3Gap.Row} (hgeom : W.geometryOK L = true)
    (hrow : W.rowOK L r = true) (horders : W.ordersOK lowerWedgeGlobalFloor r.cap = true)
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a)
    (ha' : a ≤ 1593 / 8000 * s) (htail : FourthThirteenLowerTails U S)
    (hbound : FourthThirteenLowerBounded U S s)
    (hlo : (L.slo : ℝ) ≤ s) (hhi : s ≤ (L.shi : ℝ))
    (hzlo : (L.zlo : ℝ) * s ≤ a) (hzhi : a ≤ (L.zhi : ℝ) * s) :
    ∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) *
      windowMass P a (L.cutoff s a - (j : ℝ) * a) ≤ (r.cap : ℝ) := by
  classical
  let c := L.effective
  let v := L.cutoff s a
  let t (i : ℕ) := (W.time i).val v a
  simp only [geometryOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hgeom
  obtain ⟨⟨⟨hl, hr, hAr, hfee, hU⟩, hslots⟩, hbud⟩ := hgeom
  have hpos₀ : (0 : ℝ) < a := by linarith
  have hmax : a ≤ 1 / 10 := by linarith
  have hl' : (0 : ℝ) < L.zlo := by exact_mod_cast hl
  have hr' : (0 : ℝ) < L.zhi := by exact_mod_cast hr
  have hcl : (0 : ℝ) < c.zLo := by
    rcases h : L.seam with _ | _ <;> simp [c, LowerWedgeCell.effective, h, hl']
  have hcr : (0 : ℝ) < c.zHi := by
    rcases h : L.seam with _ | _ <;> simp [c, LowerWedgeCell.effective, h, hr']
  have hcell : c.Contains v a :=
    LowerWedgeCell.contains_effective hlo hhi hzlo hzhi hl'.le hr'.le hmax
  have hslot (i : ℕ) (hi : i < W.slots.length) : W.slotOK c i = true :=
    List.all_eq_true.mp hslots i (List.mem_range.mpr hi)
  have hg (i : ℕ) (hi : i < W.slots.length) := W.slot_geometry (hslot i hi) hcell hcl hcr
  have hcopies (i : ℕ) (hi : i < W.slots.length) := (hg i hi).1
  have hnonempty : 0 < W.slots.length := by
    by_contra! h
    have he : W.slots = [] := List.length_eq_zero_iff.mp (by omega)
    simp [arity, he] at hAr
  have htrim (i : ℕ) : (0 : ℝ) ≤ W.trimAt i := by
    have hfee' : (0 : ℝ) ≤ W.trimFee := by exact_mod_cast hfee
    unfold trimAt
    split_ifs
    · push_cast
      exact div_nonneg hfee' (Nat.cast_nonneg _)
    · norm_num
  have htime (i : ℕ) : t i = v - (W.index i : ℝ) * a - (W.trimAt i : ℝ) := by
    unfold t time Affine.val
    push_cast
    ring
  have hhost (i : ℕ) (hi : i < W.slots.length) :
      min a (max 0 (t i - a)) ≤ ((W.hosts[i]?).getD 0 : ℝ) := by
    have h := hslot i hi
    simp only [slotOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have hh := h.1.2
    by_cases ht : t i - a ≤ 0
    · rw [max_eq_left ht, min_eq_right hpos₀.le]
      exact_mod_cast hh.1
    · rw [max_eq_right (le_of_not_ge ht)]
      have hle : t i - a ≤ v - (W.index i : ℝ) * a - a := by linarith only [htime i, htrim i]
      exact (min_le_min le_rfl hle).trans ((high_host_le hcell hcl hcr _).trans
        (by exact_mod_cast hh.2))
  have hu : a ≤ (W.upper : ℝ) := (high_scale_le hcell hcr.le).trans (by exact_mod_cast hU)
  have hshape : W.orderFloor = 8 ∨ W.orderFloor = 64 ∧ 0 < W.slots.length ∧
      4 ≤ W.copies 0 ∧ t 0 = s ∧
      (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * t i) < 1 + a := by
    rcases hbud with h8 | ⟨⟨h64, hseam, hidx, h4, htrim₀⟩, hstrip⟩
    · exact Or.inl h8.1
    have h := Cell.affine_lt hstrip hcell hcl hcr
    rw [budget_val] at h
    refine Or.inr ⟨h64, hnonempty, h4, ?_, by linarith⟩
    rw [htime, hidx, htrim₀]
    simp [v, LowerWedgeCell.cutoff, hseam]
  have hb : (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * t i) ≤ 1 + a := by
    rcases hbud with h8 | h64
    · have h := Cell.affine_le h8.2 hcell hcl hcr
      rw [budget_val] at h
      linarith
    · have h := Cell.affine_lt h64.2 hcell hcl hcr
      rw [budget_val] at h
      linarith
  have hw := fourth_thirteen_dispatch hP hdiv ha htail hbound horders hAr hcopies t
    (fun i hi => (hg i hi).2.2.1) (fun i hi => (hg i hi).2.2.2)
    (fun i hi j hj => W.inherit_le (hslot i hi) hj hcell hcl hcr)
    (fun i hi j hj hij => W.nested_le (hslot i hi) (hslot j hj) hj hij hcell hcl hcr)
    hu hhost hb hshape
  have hpaid : (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * (W.trimAt i : ℝ)) =
      (W.trimFee : ℝ) := by
    have hlast : W.slots.length - 1 < W.slots.length := by omega
    rw [Finset.sum_eq_single (W.slots.length - 1)]
    · unfold trimAt
      rw [ite_eq_left (by omega)]
      push_cast
      have hp : (W.copies (W.slots.length - 1) : ℝ) ≠ 0 := by
        exact_mod_cast (hcopies _ hlast).ne'
      field_simp [hp]
    · intro i hi hne
      have hv : i + 1 ≠ W.slots.length := by omega
      simp [trimAt, hv]
    · exact fun h => (h (Finset.mem_range.mpr hlast)).elim
  rw [W.rowValue_eq hrow]
  have hloss := Finset.sum_le_sum (s := Finset.range W.slots.length) fun i hi => by
    have hh := lowerWedge_trim_cost hP hpos₀ (htrim i) (W.copies i) (t := v - W.index i * a)
    rw [← htime] at hh
    exact hh
  rw [Finset.sum_add_distrib, hpaid] at hloss
  linarith only [hloss, hw]

end Erdos361.Reciprocal
