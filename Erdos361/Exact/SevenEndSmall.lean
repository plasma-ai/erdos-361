module

public import Erdos361.Exact.SevenEndSmallWindows
import Erdos361.Exact.SevenEndZeroPair

/-! # Exclusion of small positive minima at the order-seven transition -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A minimum of positive scale at most `1/16` gives strict loss at `11/24`. -/
theorem seven_end_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (ha : 0 < a) (ha' : a ≤ 1 / 16) : P (11 / 24) < 1 / 8 := by
  by_contra! hm
  obtain ⟨e, b, C, he, hb, hc, hcard, hmiss, htail⟩ :=
    seven_end_small_windows hP h30 ha ha' hm
  exact ha.ne' (seven_end_pair hP h30 ha.le hm (he.imp_right Or.inl) hc hcard hmiss hb htail).1

end Erdos361.Reciprocal
