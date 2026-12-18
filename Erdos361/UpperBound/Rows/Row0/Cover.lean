module

public import Erdos361.Certificates.Row0Central.Sound
public import Erdos361.Certificates.Row0Central.Data
public import Erdos361.UpperBound.Shared.Scaled
public import Erdos361.UpperBound.MiddleGluing
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Assembly of the central Hall scale intervals -/

@[expose] public section

open Filter
open Erdos361.Certificates.Row0Central

namespace Erdos361.Row0

/-- The checked window count includes the entire mass of the prefix. -/
theorem cell_sum_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) {c : Cell} (hcell : cellOK c = true)
    (hlo : real c.lo ≤ a) (hhi : a ≤ real c.hi) :
    P (7 / 30) = ∑ i ∈ Finset.range c.windows, windowMass P a (7 / 30 - (i : ℝ) * a) := by
  have hb := (cellOK_sound hcell hlo hhi).2.2.1
  push_cast at hb
  exact windowTelescoping hP _ _ (by linarith)

/-- The large-order mixed estimate and the two individual slot caps bound their sum. -/
theorem mixed_slots_le {p₀ pⱼ c u B : ℝ} {h : ℕ} (hh : h ≤ 4)
    (htop : p₀ ≤ u / 4) (hshort : pⱼ ≤ c) (hmixed : 4 * p₀ + h * pⱼ ≤ B) :
    p₀ + pⱼ ≤ c + min (u / 4) ((B - h * c) / 4) := by
  rw [add_min]
  apply le_min (by linarith)
  have hcoeff : 0 ≤ (4 : ℝ) - h := by exact sub_nonneg.mpr (by exact_mod_cast hh)
  nlinarith [mul_le_mul_of_nonneg_left hshort hcoeff]

/-- Bounds on the arithmetic leaves imply the bound on the central scale range. -/
theorem central_scaled_of_cells
    (h : ∀ b ∈ blocks, ∀ c ∈ b.cells,
      ScaledPrefixBound 60060 (7 / 30) (1 / 30) (real c.lo) (real c.hi)) :
    ScaledPrefixBound 60060 (7 / 30) (1 / 30) (11 / 1000) (2 / 45) := by
  have hne : blocks ≠ [] := by
    intro hempty
    simpa [hempty] using blocks_size.1
  have hnested (b : Block) (hb : b ∈ blocks) : b.cells ≠ [] := by
    intro hempty
    simpa [hempty] using List.all_eq_true.mp blocks_nonempty b hb
  apply ScaledPrefixBound.of_cover
  intro a ha₀ ha₁
  obtain ⟨b, hb, c, hc, hlo, hhi, _⟩ := coverOK_cover hne hnested blocks_ok ha₀ ha₁
  exact ⟨real c.lo, real c.hi, hlo, hhi, h b hb c hc⟩

/-- The central interval and its two neighbors assemble the point row. -/
theorem holds_of_scale_ranges
    (hleft : ScaledPrefixBound 60060 (7 / 30) (1 / 30) 0 (11 / 1000))
    (hcentral : ScaledPrefixBound 60060 (7 / 30) (1 / 30) (11 / 1000) (2 / 45))
    (hright : ScaledPrefixBound 60060 (7 / 30) (1 / 30) (2 / 45) (7 / 30)) :
    (⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩ : MiddleRow).Holds := by
  have halls : ScaledPrefixBound 60060 (7 / 30) (1 / 30) 0 (7 / 30) := by
    apply ScaledPrefixBound.of_cover
    intro a ha htop
    rcases le_or_gt a (11 / 1000) with h | h
    · exact ⟨0, _, ha, h, hleft⟩
    rcases le_or_gt a (2 / 45) with h' | h'
    · exact ⟨_, _, h.le, h', hcentral⟩
    exact ⟨_, _, h'.le, htop, hright⟩
  apply (middleRow_point_iff 60060 (7 / 30) (1 / 30)).2
  simpa using halls.middleThreshold le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)

end Erdos361.Row0
