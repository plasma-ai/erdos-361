module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.Exact.FifthProfileShiftEight
import Erdos361.Exact.FifthProfileShiftNine
import Erdos361.Exact.FifthProfileTopsAperiodic
import Erdos361.Exact.FifthProfileTopsPeriodic

/-! # Classification of the least shifted quotient through order twenty-seven -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A competitive shifted quotient outside the two special prime orders
forces a two-class row modulo eight or nine. -/
theorem fifth_profile_tops_shifted {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d e : ℕ} {r : ZMod d}
    (D : FifthProfileData U S P a s) (hg : FifthGcd U S (4 / 21)) (ha : a ≤ 5 / 42)
    (hc : Band5ShiftedCase U S d e r) (hd : d < 28) : FifthProfileTwo U S := by
  obtain ⟨_, hx, hdx, -⟩ := hc.fiber.exists
  have hd₀ := Nat.pos_of_dvd_of_pos hdx hx
  rcases (Nat.le_of_dvd hd₀ hc.quotient_dvd).eq_or_lt with he | hlt
  · subst e
    have hcheck : ∀ j ∈ List.range 28, 0 < j → ¬ j ∣ 420 → j ≠ 11 → j ≠ 13 →
        j = 8 ∨ j = 9 ∨ 16 ≤ j := by decide +kernel
    rcases hcheck d (List.mem_range.mpr hd) hd₀ hc.order_missing hc.order_ne_eleven
        hc.order_ne_thirteen with rfl | rfl | h
    · exact fifth_profile_shift_eight D hg ha hc
    · exact fifth_profile_shift_nine D hg ha hc
    · exact fifth_profile_tops_aperiodic D hg ha hc h hd
  · exact fifth_profile_tops_periodic D hg ha hc hd hlt

end Erdos361.Reciprocal
