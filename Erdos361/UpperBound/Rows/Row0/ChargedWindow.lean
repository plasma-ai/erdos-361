module

public import Erdos361.UpperBound.Rows.Row0.PureWindow
public import Erdos361.UpperBound.Rows.Row0.Window.WindowCharge
import Mathlib.Tactic.Linarith

/-! # Physical window bounds with a charge on the zero fiber -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0

/-- Use the projected support and the omitted target before passing to the numerical bounds. -/
theorem exists_charged_window {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y : ℝ} {x : ℕ → ℕ} {g h : ℕ} (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hex : 1 / 30 < P (7 / 30))
    (hlo : 11 / 1000 ≤ a) (hhi : a ≤ 2 / 45) (hg : 0 < g)
    (hx : ∀ n, x n = g * leastPositive (S n)) (hy : IsActualPeriod U S x Y)
    (haY : a ≤ Y) (hy₁ : ∀ᶠ n in U, x n ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (ht : Y ≤ t) (hh : 1 ≤ h) (hbudget : h * t ≤ 1 + Y)
    (hlarge : Y / h < windowMass P Y t) :
    ∃ e r : ℕ, PureWindowBounds Y t (windowMass P Y t) h e r (windowCharge h) a := by
  apply exists_pure_window_bounds_of_half hP hdiv (by linarith) hy (haY.trans ht) ht hh hbudget hlarge
  intro e _ T b B he hc hsize hrank hzero hmiss hgrow hT hz hfix hb
  have hdvd := hfix.mono fun _ hn => hn.2.2.1
  exact half_zero_of_window_charge hP hdiv hex hlo hhi hg (by simpa only [hx] using hdvd.and hy₁)
    hy he hT hz hfix hb (hy.pos.le.trans ht) hbudget hlarge hrank hzero hmiss hgrow
    (hlo.trans haY) hsize hc

end Erdos361.Row0
