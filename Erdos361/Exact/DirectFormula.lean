module

public import Erdos361.Exact.SixthDirect
public import Erdos361.Exact.OuterTableDirect
import Erdos361.Exact.OuterProfile
import Erdos361.Exact.OuterTableEstimate
import Erdos361.Exact.OuterTableExact
import Erdos361.UpperBound.LargeCutoff
import Mathlib.Tactic.Linarith

/-! # The exact count and square-root estimate at every fixed positive real cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The classification on the open outer bands gives both columns
and the corresponding square-root estimates. -/
theorem outer_band_formula : OuterBandFormula := by
  intro k s hk hl hu
  have he := outer_table_exact hk hl hu (outer_classification k s)
  exact ⟨he, square_root_outer_band hk hl hu he⟩

/-- Use the outer columns on (0, 1/6) and (5/6, 1). The middle
table includes the endpoints 1/6 and 5/6. At and above one,
the count is given by pairing. -/
noncomputable def directValue (c : ℝ) (n : ℕ) : ℕ :=
  if c < 1 / 6 then (outerDirectCounts c n).1
  else if 5 / 6 < c ∧ c < 1 then (outerDirectCounts (1 - c) n).2
  else sixthValue c n

/-- For each fixed positive cutoff the direct count is eventually
exact, and the leading and square-root terms have bounded error. -/
theorem direct_formula {c : ℝ} (hc : 0 < c) :
    (∀ᶠ n in atTop, maximumSizeReal c n = directValue c n) ∧
      SquareRootBound c (fun _ => True) := by
  rcases lt_or_ge c (1 / 6) with h | h
  · obtain ⟨he, hb, -⟩ := outer_direct_of_bands outer_band_formula hc h
    refine ⟨?_, hb⟩
    filter_upwards [he] with n hn
    rw [directValue, ite_eq_left h, ← hn]
  rcases le_or_gt c (5 / 6) with hs | hs
  · have hmid : ¬ (5 / 6 < c ∧ c < 1) := fun ht => hs.not_gt ht.1
    simpa only [directValue, ite_eq_right h.not_gt, ite_eq_right hmid] using
      sixth_direct_real h hs
  rcases lt_or_ge c 1 with hu | hu
  · obtain ⟨he, -, hb⟩ := outer_direct_of_bands outer_band_formula (sub_pos.mpr hu) (by linarith)
    rw [sub_sub_cancel] at hb
    refine ⟨?_, hb⟩
    filter_upwards [he] with n hn
    rw [directValue, ite_eq_right h.not_gt, ite_eq_left ⟨hs, hu⟩, ← hn, sub_sub_cancel]
  refine ⟨?_, square_root_large hu⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hlarge : ¬ (5 / 6 < c ∧ c < 1) := fun ht => hu.not_gt ht.2
  rw [directValue, ite_eq_right h.not_gt, ite_eq_right hlarge, sixthValue,
    ite_eq_left hu, maximumSizeReal_eq_of_one_le_proved hu hn]

/-- Eventual exact value on all targets. -/
theorem maximumSizeReal_direct {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, maximumSizeReal c n = directValue c n :=
  (direct_formula hc).1

/-- The two-term estimate holds with one error bound over all targets. -/
theorem square_root_direct {c : ℝ} (hc : 0 < c) :
    SquareRootBound c (fun _ => True) :=
  (direct_formula hc).2

end Erdos361.Reciprocal
