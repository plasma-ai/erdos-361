module

public import Erdos361.Certificates.Row2Dual.Donor
public import Erdos361.UpperBound.Rows.Row20.Joint.Donor
public import Erdos361.UpperBound.Rows.Row2.Basic

/-! # The physical donor suffixes of the 4620 fixed dual -/

@[expose] public section

open Filter

namespace Erdos361.Row2.Dual

open Row20.Joint

/-- Every checked fixed donor row bounds its suffix at the Row 2 cutoff. -/
theorem fixedDonorRow_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    {c : Cell} (hc : c ∈ cells) (hlo : (c.aLo.val : ℝ) ≤ a)
    (hhi : a ≤ c.aHi.val) {r : Row} (hr : r ∈ c.rows) (hd : isDonorRow r = true) :
    ∑ k ∈ Finset.range c.bins, coeff r k * windowMass P a (cutoff - (k : ℝ) * a) ≤
      cost (c.position a) r := by
  have hfixed := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp cells_ok c hc)).1
  have hsample : cutoff ≤ (sampling c).val := by rw [cast_sampling, hfixed]; exact le_rfl
  exact donorRow_sound_for hP hS hsample hlo hhi (fixedDonorRow_checked hc hr hd)

end Erdos361.Row2.Dual
