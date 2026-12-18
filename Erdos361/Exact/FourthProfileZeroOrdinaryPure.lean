module

public import Erdos361.Exact.FourthProfileZeroCharge
public import Erdos361.Exact.FourthProfileZeroOrdinaryChecks
import Erdos361.Exact.FourthProfileZeroOrdinaryLarge
import Erdos361.Exact.FourthProfileZeroOrdinaryOrder
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Pure window estimates at the fourth join

Trim the cutoff to fit the word and charge the zero class at the
marked orders. Only the checked orders can exceed the large-order cap.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A single pure word bounds the entire slot after restoring the trimmed sites. -/
theorem fourth_zero_ordinary_pure {lo hi i h b b₀ q : ℕ} (D : FourthZeroData U S P a)
    (ha : 11 / 1000 ≤ a) (hu : a ≤ 2 / 45) (hrig : FourthZeroRigid U S)
    (hl : (lo : ℝ) ≤ 9000000 * a) (hh : 9000000 * a ≤ hi)
    (hc : fourthPureCheck lo hi i h b b₀ q = true) :
    9000000 * windowMass P a (7 / 30 - i * a) ≤ b := by
  simp only [fourthPureCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hh₀, hq⟩, hb⟩, hcost⟩, hlarge⟩, horders⟩ := hc
  have ha₀ : 0 < a := by linarith only [ha]
  have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  let v := (7 / 30 : ℝ) - i * a
  let t := min v ((1 + a) / h)
  have htop : t ≤ v := min_le_left _ _
  have htrim : 9000000 * (v - t) + b₀ ≤ (b : ℝ) :=
    fourth_zero_ordinary_trim hl hh₀ hb hcost
  have hx := leastPositive_actualPeriod D.hP ha₀
  have hlip := (Shared.windowMassBounds U S P _ a D.hP.toIsProfile hx).2.1 t v htop
  change 9000000 * windowMass P a v ≤ b
  suffices hz : 9000000 * windowMass P a t ≤ b₀ by linarith only [hz, htrim, hlip]
  rcases le_total t a with ht | ht
  · have hzero := Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    rw [windowMass, hzero t ht, hzero (t - a) (by linarith), sub_zero, mul_zero]
    exact Nat.cast_nonneg _
  by_contra! hz
  obtain ⟨hbase, hrank⟩ := fourth_zero_ordinary_rank (t := t) D.ha hh hh₀ hq hlarge hz
  have hbudget : (h : ℝ) * t ≤ 1 + a :=
    (mul_le_mul_of_nonneg_left (min_le_right v _) hh'.le).trans (mul_div_cancel₀ _ hh'.ne').le
  have hprefix : ∀ᶠ n in U, leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊ := by
    filter_upwards [hx.tendsto.eventually (gt_mem_nhds (show a < 7 / 30 by linarith only [hu])),
      D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    exact Nat.le_floor ((div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).mp hn).le
  obtain ⟨e, r, H⟩ := fourth_zero_charged (g := 1) D hrig ha hu (by decide)
    (fun _ => (one_mul _).symm) hx le_rfl hprefix ht (by omega : 1 ≤ h) hbudget hbase
  obtain ⟨he, hr⟩ := hrank H
  exact hz.not_ge (fourth_zero_order hl hh htop hr H (fourthOrders_spec horders he))

end Erdos361.Reciprocal
