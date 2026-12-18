module

public import Erdos361.Certificates.Residues.Cover

/-! # Unit relabeling checks for short-prefix targets -/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- A target representative and two mutually inverse multipliers. -/
structure TargetRelabeling where
  representative : ℕ
  multiplier : ℕ
  inverse : ℕ

/-- Check that a relabeling maps an allowed target to the supplied residue. -/
def relabelingOK (d r : ℕ) (row : TargetRelabeling) : Bool :=
  let ⟨b, u, v⟩ := row
  decide (b < d ∧ u < d ∧ v < d ∧ (u * v) % d = 1 ∧ (u * b) % d = r) &&
    ([(4, 2), (5, 1), (7, 1), (8, 2), (8, 4), (9, 3), (10, 2), (11, 1)] :
      List (ℕ × ℕ)).contains (d, b)

/-- Check coverage over every possible order and residue from multiples of six. -/
def relabelingsOK (rows : List TargetRelabeling) : Bool :=
  (List.range 12).all fun d => (List.range d).all fun r =>
    !decide (4 ≤ d ∧ 6 % d ≠ 0 ∧ 0 < r ∧ r % d.gcd 6 = 0) ||
      rows.any (relabelingOK d r)

/-- A checked relabeling table supplies a unit witness for each possible input. -/
theorem relabelingsOK_sound {rows : List TargetRelabeling} (hrows : relabelingsOK rows = true)
    {d r : ℕ} (hd4 : 4 ≤ d) (hd12 : d < 12) (hd6 : ¬ d ∣ 6)
    (hr0 : 0 < r) (hrd : r < d) (hr6 : d.gcd 6 ∣ r) :
    ∃ b u v : Fin d, Allowed d b.val 2 ∧ (u.val * v.val) % d = 1 ∧ (u.val * b.val) % d = r := by
  have hd := List.all_eq_true.mp hrows d (List.mem_range.mpr hd12)
  have hr := List.all_eq_true.mp hd r (List.mem_range.mpr hrd)
  have hadm : 4 ≤ d ∧ 6 % d ≠ 0 ∧ 0 < r ∧ r % d.gcd 6 = 0 :=
    ⟨hd4, fun h => hd6 (Nat.dvd_of_mod_eq_zero h), hr0, Nat.mod_eq_zero_of_dvd hr6⟩
  simp only [decide_eq_true hadm, Bool.not_true, Bool.false_or] at hr
  obtain ⟨⟨b, u, v⟩, _, hrow⟩ := List.any_eq_true.mp hr
  simp only [relabelingOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨hb, hu, hv, huv, hur⟩, ht⟩ := hrow
  refine ⟨⟨b, hb⟩, ⟨u, hu⟩, ⟨v, hv⟩, ?_, huv, hur⟩
  have htarget := List.contains_iff_mem.mp ht
  simpa [Allowed, Prod.ext_iff] using htarget

end Erdos361.Certificates.Residues
