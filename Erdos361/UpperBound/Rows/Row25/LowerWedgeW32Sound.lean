module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeW32Dispatch
import Erdos361.UpperBound.Rows.Row25.HighPureRows
import Erdos361.UpperBound.Rows.Row25.LowerWedgeNonWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Physical interpretation of a selected W32 row -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row25

open Shared LowerWedgeW32Recipe Certificates.Row25High

/-- The checked W32 recipe supplies the sparse row used by the exact dual. -/
theorem lowerWedge_W32_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {L : LowerWedgeCell} {W : LowerWedgeW32Recipe}
    {r : Certificates.Row3Gap.Row} (hgeom : W.geometryOK L = true)
    (hrow : W.rowOK L r = true) (horders : W.ordersOK lowerWedgeGlobalFloor r.cap = true)
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a)
    (ha' : a ≤ 1593 / 8000 * s) (hex : bound s < P s)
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
  have hw := lowerWedge_W32_dispatch hP hdiv hs hs' ha (by linarith) hex horders hAr hcopies t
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

end Erdos361.Row25
