module

public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Doubled physical tails from a nearly full projected triple window -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.Row16

/-- The vacancy bound for any two fibers in a nearly full projected window. -/
theorem r40_denseWindow_holes_lt {S : AddSubmonoid ℕ} {y T e : ℕ} {C : Finset (ZMod e)}
    (he : 0 < e) (hyS : y ∈ S) (hy : 0 < y) (hdvd : e ∣ y)
    (hproj : ((rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)) = C)
    (hdense : ((C.card : ℝ) - 1 / 4) * y < (e : ℝ) * (rowResidues S y T).card)
    {p q : ZMod e} (hp : p ∈ C) (hq : q ∈ C) :
    2 * (windowHoles S y e T p + windowHoles S y e T q) < y / e := by
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  let H : ℝ := ∑ c ∈ C, (windowHoles S y e T c : ℝ)
  have hH : H = (C.card : ℝ) * (y / e : ℕ) - (rowResidues S y T).card := by
    have hh := Shared.sum_windowHoles (T := T) hyS hy he hdvd
    rwa [hproj] at hh
  have hdivNat : e * (y / e) = y := by rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
  have hdiv : (e : ℝ) * (y / e : ℕ) = (y : ℝ) := by exact_mod_cast hdivNat
  have hH' : (e : ℝ) * H = (C.card : ℝ) * y - e * (rowResidues S y T).card := by
    rw [hH, mul_sub, mul_left_comm (e : ℝ), hdiv]
  have hfour : 4 * H < (y / e : ℕ) := by
    apply lt_of_mul_lt_mul_left _ heR.le
    nlinarith only [hdiv, hH', hdense]
  have hp' : (windowHoles S y e T p : ℝ) ≤ H :=
    Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hp
  have hq' : (windowHoles S y e T q : ℝ) ≤ H :=
    Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hq
  exact_mod_cast (show 2 * ((windowHoles S y e T p : ℝ) + windowHoles S y e T q) < (y / e : ℕ) by
    linarith only [hfour, hp', hq'])

/-- If the total vacancy is below one quarter of a label period, any two occupied
fibers of the same window fill a tail at their common doubled cutoff. -/
theorem r40_denseWindow_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T : ℕ → ℕ} {Y t : ℝ} {e : ℕ} {C : Finset (ZMod e)}
    (hU : (U : Filter ℕ) ≤ atTop) (he : 0 < e) (hy : IsActualPeriod U S y Y)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hraw : ∀ᶠ n in U, e ∣ y n ∧
      ((rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e)) = C ∧
      ((C.card : ℝ) - 1 / 4) * y n < (e : ℝ) * (rowResidues (S n) (y n) (T n)).card) :
    ∀ r ∈ C + C, LabelTail U S e r (2 * t - 3 * Y / 2) := by
  intro r hr
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hr
  have hholes : ∀ᶠ n in U, e ∣ y n ∧
      2 * (windowHoles (S n) (y n) e (T n) p + windowHoles (S n) (y n) e (T n) q) < y n / e := by
    filter_upwards [hraw, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn hny hnpos
    obtain ⟨hdvd, hproj, hdense⟩ := hn
    have hyn : 0 < y n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hnpos
    exact ⟨hdvd, r40_denseWindow_holes_lt he hny hyn hdvd hproj hdense hp hq⟩
  simpa only [two_mul] using (windowFiberPair_tail_of_fewHoles hU he hy hT hT hholes).2

end Erdos361.Row16
