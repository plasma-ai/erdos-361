module

public import Erdos361.Exact.QuarterBridgeCaps
public import Erdos361.Exact.QuarterBridgeHigh
public import Erdos361.Exact.QuarterBridgeOne
public import Erdos361.Exact.QuarterBridgeTwo
public import Erdos361.Exact.QuarterBridgeThree
public import Erdos361.Exact.QuarterBridgeFive
import Erdos361.UpperBound.Rows.Row18.Sixfold
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The positive minimum at or above a quarter of the cutoff

Only five Lev types can occur. Density exactly one third of the
available interval is excluded at once for three of those types.
A higher density with rank two uses the sixfold projection.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

set_option maxHeartbeats 1400000 in
theorem quarter_bridge_types {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 5 / 12 ≤ s) (hhi : s < 4 / 9) (hs : s / 4 ≤ a) (hm : P s = s / 4) :
    s = 3 / 7 ∧ P (1 / 7) - P (1 / 8) = 1 / 7 - 1 / 8 := by
  have h210 := hS.mono fun _ hn => hn.1
  obtain ⟨haE, haB⟩ := quarter_bridge_high hP hS hlo hhi hm.ge
  have has : 11 * s / 40 ≤ a := by
    by_contra! h
    exact quarter_bridge_near hP hS hlo hhi hs h hm.ge
  obtain ⟨hV, hU⟩ := quarter_bridge_caps hP hS hlo hhi hm.ge hs (by linarith)
  have ha : 0 < a := by linarith
  have hp : s / 3 - a ≤ P (s - 2 * a) := by linarith
  have hc0 : 0 ≤ s - 2 * a := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hwLo, hwHi, hyLim, hwLim, hyev, hfill⟩ :=
    T3.prefixLevBlock_mem hP hc0 (by linarith)
  have hy : IsActualPeriod U S y b :=
    ⟨hyev.mono fun _ hn => (mem_prefixMembers.mp hn.1).2, hyLim, by linarith⟩
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ P (s - 2 * a) by linarith)]
  have hit (k : ℕ) (hk : 2 * j ≤ k) (hlat : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hL : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (s - 2 * a) < 1)
      (hU : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (s - 2 * a)) :
      False := by
    obtain ⟨n, hn, hnS, hnl⟩ := ((hfill k hk 1 1 hL hU).and (hP.omits.and hlat)).exists
    exact hnS (hn n hnl (by simp) (by simp))
  have hthird := quarter_bridge_three hP h210 hhi haE hm hV hU hy hbc hPb
  have hd3 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj3 := (Nat.le_mul_of_pos_left j hd).trans hdj
  have h1lat (k : ℕ) (ρ' : ZMod 1) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ' :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  interval_cases d <;> interval_cases j <;> (try omega) <;> norm_num at hwLo hwHi
  · refine quarter_bridge_one hP hlo hhi has haE haB hm hV hU hy hPb hwLo (by linarith) hbc ?_
    intro k hk lo hi hl hr
    exact (hfill k hk lo hi (by push_cast; linarith) (by push_cast; linarith)).mono
      fun _ hn z => hn z (Subsingleton.elim _ _)
  · exfalso
    have hU6 : 6 * a + 2 * (b - a) + 6 * P (s - 2 * a) ≤ 1 := by
      by_contra! h
      exact hit 6 (by decide) (h1lat 6 ρ) (by push_cast; linarith) (by push_cast; linarith)
    have hL7 : 1 ≤ 7 * a + 4 * (b - a) - 6 * P (s - 2 * a) := by
      by_contra! h
      exact hit 7 (by decide) (h1lat 7 ρ) (by push_cast; linarith) (by push_cast; linarith)
    rcases hp.eq_or_lt with he | hgt
    · exact hthird (by linarith) (by linarith) has (by linarith)
    have h310 : 3 * s / 10 < a := by
      rcases Row18.sixfold_le hP h210 ha (c := s - 2 * a) (b := b) (y := y)
          (by linarith) hbc (by linarith) (by linarith) (by linarith) hwLim
          (hyev.mono fun n hn => ⟨hn.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2⟩) with h | h
      · linarith
      · rcases min_le_iff.mp h with h | h <;> linarith
    exact quarter_bridge_five hP h210 hhi hm h310 (by linarith) haB hgt hU hbc hwLo hwLim
      (hyev.mono fun n hn => ⟨hn.1, hn.2.2.2.2⟩) fun lo hi h₁ h₂ =>
        (hfill 5 (by decide) lo hi (by push_cast; linarith) (by push_cast; linarith)).mono
          fun _ hn z => hn z (Subsingleton.elim _ _)
  · exfalso
    apply hthird (by linarith) (by linarith) has
    by_contra! h
    exact hit 6 (by decide) (h1lat 6 ρ) (by push_cast; linarith) (by push_cast; linarith)
  · exfalso
    refine quarter_bridge_two (ρ := ρ) hP h210 hlo hhi hm has haE haB hV hU hbc hPb
      hwLo hy.mem hyLim ?_
    intro k hk lo hi hl hr
    exact hfill k hk lo hi (by push_cast; linarith) (by push_cast; linarith)
  · exfalso
    apply hthird (by linarith) (by linarith) has
    by_contra! h
    have hlat : ∀ᶠ n : ℕ in U, (n : ZMod 3) = (6 : ℕ) * ρ := by
      filter_upwards [h210] with n hn
      rw [(ZMod.natCast_eq_zero_iff n 3).mpr ((by decide : 3 ∣ 210).trans hn),
        (ZMod.natCast_eq_zero_iff 6 3).mpr (by decide), zero_mul]
    exact hit 6 (by decide) hlat (by push_cast; linarith) (by push_cast; linarith)

end Erdos361.Reciprocal
