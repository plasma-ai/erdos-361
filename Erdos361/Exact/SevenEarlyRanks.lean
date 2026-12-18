module

public import Erdos361.Exact.SevenEarlyRanksLabels
public import Erdos361.Exact.SevenEarlyRanksWidth
public import Erdos361.Exact.SevenEarlyRatios
public import Erdos361.Exact.SevenEarlyIntegral
import Mathlib.Tactic.Linarith

/-! # Excluding saturated orders at least eleven on the order-seven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The occupied-label widths, integrated against the quotient rank bounds,
fall strictly short of the order-seven profile. -/
theorem seven_early_ranks {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s ell : ℝ} {e : ℕ} {b : ZMod e} {A B : Finset (ZMod e)}
    (D : SevenEarlyData U S P a s) (H : SevenEarlySat D e b A B ell)
    (he : 11 ≤ e) (ha : a ≤ 7 / 60)
    (heq : ell = 2 * s - max 0 (min (3 * a / 4) (4 * s - 1 - 5 * a / 2)))
    (hs : 27 / 100 ≤ s ∨ 1 / 25 ≤ a) : False := by
  have has : a ≤ s := by linarith only [D.hl, ha]
  have hl : s ≤ ell := by
    have h : max 0 (min (3 * a / 4) (4 * s - 1 - 5 * a / 2)) ≤ 3 * a / 4 :=
      max_le (by linarith only [D.ha]) (min_le_left _ _)
    linarith only [heq, h, D.ha, has]
  have hu : ell ≤ 2 * s := heq.le.trans (sub_le_self _ (le_max_left _ _))
  obtain ⟨V, z, hz, hmass, hearly, hcap⟩ :=
    seven_early_rank_labels D H (by linarith only [D.hu, hu])
  have hwidth : P s ≤ sevenEarlyIntegral s a ell e := by
    apply seven_early_rank_width (by omega) D.ha has D.hu.le hl hu V z hz hmass hearly
    intro h t hh ht hbudget
    obtain ⟨hE, hzero, hmiss⟩ := hcap h t hh ht hbudget
    exact seven_early_rank_rate D H he hE hzero hh hmiss
  exact D.hm.not_lt (hwidth.trans_lt
    (seven_early_integral D.hl.le D.hu.le D.ha ha hs heq he H.hodd H.hn))

end Erdos361.Reciprocal
