module

public import Erdos361.Certificates.T1Conductor.Rows
public import Erdos361.UpperBound.Rows.Row10.ConductorRows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-! # Relabel the upper-cutoff conductor rows by a unit -/

@[expose] public section

open Filter

namespace Erdos361.Row10

open Certificates.T1Conductor

/-- Unit multiplication of the natural representatives permutes the sum over all labels. -/
theorem sum_relabeling {e : ℕ} [NeZero e] (q : (ZMod e)ˣ) (μ : ZMod e → ℝ) :
    (∑ i ∈ Finset.range e, μ ((q : ZMod e) * (i : ZMod e))) = ∑ r : ZMod e, μ r := by
  have hleft : ((q⁻¹ : (ZMod e)ˣ) : ZMod e) * (q : ZMod e) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hright : (q : ZMod e) * ((q⁻¹ : (ZMod e)ˣ) : ZMod e) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine Finset.sum_bij (fun i _ => (q : ZMod e) * (i : ZMod e))
    (fun _ _ => Finset.mem_univ _) (fun i hi j hj heq => ?_) (fun r _ => ?_) (fun _ _ => rfl)
  · apply (ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)).symm.trans
    refine (congrArg ZMod.val ?_).trans (ZMod.val_natCast_of_lt (Finset.mem_range.mp hj))
    have h := congrArg (((q⁻¹ : (ZMod e)ˣ) : ZMod e) * ·) heq
    simpa only [← mul_assoc, hleft, one_mul] using h
  · let r' : ZMod e := ((q⁻¹ : (ZMod e)ˣ) : ZMod e) * r
    refine ⟨r'.val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]
    change (q : ZMod e) * (((q⁻¹ : (ZMod e)ˣ) : ZMod e) * r) = r
    rw [← mul_assoc, hright, one_mul]

/-- The physical word rows transport to the checker labels by any unit taking the specified
natural representative to the actual target. -/
theorem wordRows_of_relabeling {e b : ℕ} [NeZero e] {s C : ℝ} {t : ZMod e} {μ : ZMod e → ℝ}
    (h : ConductorProfileRows s C t μ) (hb : b < e) (q : (ZMod e)ˣ)
    (hq : (q : ZMod e) * (b : ZMod e) = t) :
    WordRows e b s C (fun i => μ ((q : ZMod e) * (i : ZMod e))) := by
  let f (i : ℕ) := (q : ZMod e) * (i : ZMod e)
  have hf0 : f 0 = 0 := by simp [f]
  have hsum (rs : List ℕ) : (rs.map f).sum = f rs.sum := by
    induction rs with
    | nil => exact hf0.symm
    | cons r rs ih => simp only [List.map_cons, List.sum_cons, ih, f, Nat.cast_add, mul_add]
  refine ⟨fun r => h.nonneg _, fun r => h.site _, hq.symm ▸ h.absent, ?_⟩
  intro rs hpos hrs
  have hrs' : (rs.sum : ZMod e) = b := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
    (hrs.trans (Nat.mod_eq_of_lt hb).symm)
  have htarget : (rs.map f).sum = t := by
    rw [hsum]
    change (q : ZMod e) * (rs.sum : ZMod e) = t
    rw [hrs', hq]
  have hpos' (r : ZMod e) (hr : r ∈ rs.map f) : 0 < μ r := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact hpos i hi
  simpa only [List.map_map, List.length_map, Function.comp_def, f, Nat.cast_zero, mul_zero] using
    h.word _ hpos' htarget

/-- At each positive quotient the target class is eventually fixed and cannot be zero under a
conductor below the target. -/
theorem exists_nonzero_conductor_target {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a C : ℝ} {e : ℕ} [NeZero e] (hP : StandingProfile U S P a)
    (hC : C < 1) (htail : LabelTail U S e 0 C) :
    ∃ t : ZMod e, t ≠ 0 ∧ ∀ᶠ n : ℕ in U, (n : ZMod e) = t := by
  obtain ⟨t, ht⟩ := eventually_targetLabel U e
  refine ⟨t, ?_, ht⟩
  rintro rfl
  exact hC.not_ge (one_le_of_labelTail_target hP ht htail)

end Erdos361.Row10
