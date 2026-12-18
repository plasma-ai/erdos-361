module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.OrderNine
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The order-nine saturated pair -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

/-- Each occupied fiber in either slot of a saturated pair is more than half full. -/
theorem SaturatedWindowPair.halfFull {S : AddSubmonoid ℕ} {n y U V e : ℕ}
    {A B : Finset (ZMod e)} (h : SaturatedWindowPair S n y U V e A B) :
    (∀ c ∈ A, y / e < 2 * (windowFiber S y e U c).card) ∧
      ∀ c ∈ B, y / e < 2 * (windowFiber S y e V c).card := by
  have hholes := h.holes
  constructor <;> intro c hc
  · have h' : windowHoles S y e U c ≤ ∑ r ∈ A, windowHoles S y e U r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
    change y / e - (windowFiber S y e U c).card ≤ ∑ r ∈ A, windowHoles S y e U r at h'
    omega
  · have h' : windowHoles S y e V c ≤ ∑ r ∈ B, windowHoles S y e V r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
    change y / e - (windowFiber S y e V c).card ≤ ∑ r ∈ B, windowHoles S y e V r at h'
    omega

/-- A natural target divisible by three but not nine has one of the two nonzero
multiples of three as its label modulo nine. -/
private theorem orderNineTargetLabel {n : ℕ} (h₃ : 3 ∣ n) (h₉ : ¬ 9 ∣ n) :
    (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
  have hmod₃ := Nat.mod_eq_zero_of_dvd h₃
  have hmod₉ : n % 9 ≠ 0 := fun h => h₉ (Nat.dvd_of_mod_eq_zero h)
  have h : n % 9 = 3 ∨ n % 9 = 6 := by omega
  rw [← ZMod.natCast_mod n 9]
  rcases h with h | h
  · exact Or.inl (congrArg (fun m : ℕ => (m : ZMod 9)) h)
  · exact Or.inr (congrArg (fun m : ℕ => (m : ZMod 9)) h)

/-- **Finite bounds.** Saturation at order nine forces the three-copy budget for the long cutoff
and fills the doubled zero-label tail from the short cutoff. -/
theorem SaturatedWindowPair.orderNine {S : AddSubmonoid ℕ} {n y U V : ℕ}
    {A B : Finset (ZMod 9)} (h : SaturatedWindowPair S n y U V 9 A B)
    (hyS : y ∈ S) (hy : 0 < y) (hn : n ∉ S) (h₃ : 3 ∣ n) (hV : V ≤ n) :
    n + y ≤ 3 * V ∧ ∀ z : ℕ, (z : ZMod 9) = 0 → U + U < z + y → z ∈ S := by
  have h₀ := h.halfFull
  constructor
  · have hcards := h.rank
    have hhit := orderNineTripleMem_of_card_add h.zero h.nested (by omega)
      (orderNineTargetLabel h₃ h.targetNotDvd)
    exact target_add_period_le_of_halfFull_triple B hn hyS hy (by decide) h.orderDvd hV hhit h₀.2
  · intro z hz hzwidth
    exact mem_of_halfFull_windowFiber hyS hy (by decide) h.orderDvd (h₀.1 0 h.zero)
      (by simpa only [add_zero] using hz) hzwidth

/-- At order nine, the long window reaches one third of the shifted target. The short window
then gives a zero tail at height `2 * u - Y`. -/
theorem orderNine_saturatedPair_bounds {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y u v : ℝ} {y U V : ℕ → ℕ} {A B : Finset (ZMod 9)}
    (hP : StandingProfile l S P a) (hy : IsActualPeriod l S y Y)
    (hU : Tendsto (fun n => (U n : ℝ) / n) l (𝓝 u)) (hV : Tendsto (fun n => (V n : ℝ) / n) l (𝓝 v))
    (h₃ : ∀ᶠ n in l, 3 ∣ n) (hVn : ∀ᶠ n in l, V n ≤ n)
    (hSat : ∀ᶠ n in l, SaturatedWindowPair (S n) n (y n) (U n) (V n) 9 A B)
    (hbudget : 2 * (u + v) ≤ 1 + Y) :
    1 + Y ≤ 3 * v ∧ u ≤ (1 + Y) / 6 ∧ 2 * u - Y ≤ (1 - 2 * Y) / 3 ∧
      LabelTail l S 9 0 (2 * u - Y) := by
  have hfinite : ∀ᶠ n in l, n + y n ≤ 3 * V n ∧
      ∀ z : ℕ, (z : ZMod 9) = 0 → U n + U n < z + y n → z ∈ S n := by
    filter_upwards [hSat, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos), hP.omits, h₃, hVn]
      with n hsat hyn hynpos hno h3n hVn
    have hy0 : 0 < y n := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_div] at hynpos
      exact lt_irrefl _ hynpos
    exact hsat.orderNine hyn hy0 hno h3n hVn
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hlong : 1 + Y ≤ 3 * v := by
    refine le_of_tendsto_of_tendsto (hone.add hy.tendsto) (tendsto_const_nhds.mul hV) ?_
    filter_upwards [hfinite] with n hn
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn.1) (Nat.cast_nonneg n)
  refine ⟨hlong, by linarith, by linarith, ?_⟩
  intro ε hε
  have hheight : Tendsto (fun n => (2 : ℝ) * ((U n : ℝ) / n) - (y n : ℝ) / n)
      l (𝓝 (2 * u - Y)) := (tendsto_const_nhds.mul hU).sub hy.tendsto
  filter_upwards [hfinite, hheight.eventually (gt_mem_nhds (show 2 * u - Y < 2 * u - Y + ε by linarith)),
    hP.le_atTop (eventually_gt_atTop 0)] with n hn hcut hn0
  intro z hz hzb
  apply hn.2 z hz
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [← mul_div_assoc, ← sub_div, div_lt_iff₀ hn'] at hcut
  exact_mod_cast (show (U n : ℝ) + U n < z + y n by linarith)

end Erdos361
