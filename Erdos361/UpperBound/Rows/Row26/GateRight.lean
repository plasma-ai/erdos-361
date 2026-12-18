module

public import Erdos361.UpperBound.Rows.Row26.Gate
import Erdos361.UpperBound.Rows.Row26.GateComposite
import Erdos361.UpperBound.Rows.Row26.GateLarge
import Erdos361.UpperBound.Rows.Row26.GateOrdinary
import Erdos361.UpperBound.Rows.Row26.GateReflected
import Erdos361.UpperBound.Rows.Row26.GateRightBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The doubled gate on the right interval of row 26 -/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared A15 Certificates.Row26Doubled

private theorem right_left_cap {d : ℕ} (hd : 9 ≤ d) (hodd : Odd d)
    (hd4620 : ¬ d ∣ 4620) (hspecial : d ∉ ([9, 13, 17, 19] : List ℕ)) :
    TailCap (7 / 23) (89 / 1625) d := by
  by_cases hlarge : 301 ≤ d
  · exact large_tailCap_high hlarge
  have hbase : TailCap (7 / 23) (3 / 55) d := by
    by_cases hcomp : d ∈ compositeOrders
    · exact composite_tailCap hcomp
    have hexc : d ∉ exceptionalOrders := by
      intro he
      simp only [exceptionalOrders, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hspecial (by decide) | exact hcomp (by decide)
    have hmod : 4620 % d ≠ 0 := fun h => hd4620 (Nat.dvd_of_mod_eq_zero h)
    apply ordinary_tailCap
    refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hd, by omega⟩, ?_⟩
    simp [Nat.odd_iff.mp hodd, hmod, hexc]
  intro U S P a hP hclass ha L b hL₀ hL hmiss hcontracted hb htail
  exact (hbase U S P a hP hclass ha L b hL₀ hL hmiss hcontracted hb htail).trans (by norm_num)

/-- The right cutoff uses the left endpoint caps and the available residue classes. -/
theorem movingDoubled_right {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 133 / 5720 ≤ a)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (hex : bound s < P s) :
    WindowPairCapUpTo P a s := by
  apply movingDoubled_of_tailCaps hP hclass ha hex
  intro d hd hd4620 L b hL₀ hL hmiss hcontracted hb htail
  by_cases hspecial : d ∈ ([9, 13, 17, 19] : List ℕ)
  · exact rightSpecialDoubledTailCap hspecial hP hclass ha hs₀ hs₁ L b hL₀ hL hmiss
      hcontracted hb htail
  have hleft := right_left_cap hd ⟨L.card, by omega⟩ hd4620 hspecial
    U S P a hP hclass ha L b hL₀ hL hmiss hcontracted hb htail
  have hpos : 0 < d := by omega
  have hratio : ((d - L.card : ℕ) : ℝ) / d ≤ 5 / 9 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mpr
    rw [Nat.cast_sub (by omega : L.card ≤ d)]
    have hcard : 2 * (L.card : ℝ) + 1 = d := by exact_mod_cast hL
    have hd' : (9 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine rightTailCap_of_left hP hpos ha hs₀ hs₁ hb htail hleft ?_
  have hcost := mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hs₀)
  unfold bound
  linarith only [hcost, hs₁]

end Erdos361.Row26
