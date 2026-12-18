module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row2.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two windows at the order-seven ramp

If the retained prefix is small, the last two windows exceed half a period.
Their projected supports are nested. Only the labels in the shorter support
can use the full interval from the least positive member to the cutoff.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem seven_label_mem {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {s t : ℝ} {e : ℕ} {μ lam : ZMod e → ℝ} {r : ZMod e} {A : Finset (ZMod e)}
    {x T : ℕ → ℕ} (hL : LabelProfile U S s e μ lam) (hr : 0 < μ r)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hA : ∀ᶠ n in U, e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = A)
    (hlt : lam r < t) : r ∈ A := by
  obtain ⟨y, hy, hlim⟩ := hL.least r hr
  obtain ⟨n, ⟨hd, hproj⟩, hyn, hyt⟩ := (hA.and (hy.and (hlim.eventually_lt hT hlt))).exists
  have hle : y n ≤ T n := by
    by_contra! h
    exact hyt.not_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.le) (Nat.cast_nonneg n))
  obtain ⟨_, _, hmem, hlabel⟩ := mem_labelMembers.mp hyn.1
  rw [← hproj, ← hlabel, ← ZMod.cast_natCast hd (y n)]
  exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hmem hle)

private theorem seven_pair_count {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} {A B : Finset (ZMod e)} {x T V : ℕ → ℕ}
    (hP : StandingProfile U S P a) (ha : 17 / 200 ≤ a) (ha' : a < 3 / 25)
    (he : 0 < e) (hAB : A ⊆ B)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (3 / 10 - a)))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 (3 / 10)))
    (hsat : ∀ᶠ n in U, SaturatedWindowPair (S n) n (x n) (T n) (V n) e A B) :
    (e : ℝ) * P (3 / 10) ≤ A.card * (3 / 10 - 2 * a) + B.card * a := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  have hs : (0 : ℝ) ≤ 3 / 10 := by norm_num
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  have hbound (r : ZMod e) : μ r ≤ (if r ∈ A then 3 / 10 - 2 * a else 0) +
      (if r ∈ B then a else 0) := by
    by_cases hr : 0 < μ r
    · obtain ⟨hupper, hlower⟩ := labelPacking he hP hs hL hr
      by_cases h : r ∈ A
      · rw [ite_eq_left h, ite_eq_left (hAB h)]
        linarith
      have hB := seven_label_mem (x := x) (A := B) hL hr hV
        (hsat.mono fun _ hn => ⟨hn.orderDvd, hn.longProjection⟩) (by linarith)
      have hmin : 3 / 10 - a ≤ lam r :=
        le_of_not_gt fun hlt => h (seven_label_mem (x := x) hL hr hT
          (hsat.mono fun _ hn => ⟨hn.orderDvd, hn.shortProjection⟩) hlt)
      rw [ite_eq_right h, ite_eq_left hB]
      linarith
    · split_ifs <;> linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun r _ => hbound r
  rw [sum_labelMass hP.toIsProfile hL, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, show (Finset.univ.filter (· ∈ A)) = A by ext; simp,
    show (Finset.univ.filter (· ∈ B)) = B by ext; simp] at hsum
  simpa only [Finset.sum_const, nsmul_eq_mul] using hsum

private theorem seven_pair_impossible {a e u v : ℝ} (ha : 17 / 200 ≤ a)
    (ha' : a < 3 / 25) (he : 7 ≤ e) (hu : 1 ≤ u) (huv : u ≤ v)
    (hrank : 2 * (u + v) = e + 1)
    (hm : e * (13 / 210) ≤ u * (3 / 10 - 2 * a) + v * a) : False := by
  have hr := congrArg (fun t : ℝ => t * a) hrank
  rcases le_total a (1 / 10) with h | h
  · have hu' : u ≤ (e + 1) / 4 := by linarith
    have hprod := mul_le_mul_of_nonneg_right hu' (show 0 ≤ 3 / 10 - 3 * a by linarith)
    have hlim := mul_le_mul_of_nonneg_left ha (show 0 ≤ e + 1 by linarith)
    linarith
  · have hprod := mul_le_mul_of_nonpos_right hu (show 3 / 10 - 3 * a ≤ 0 by linarith)
    have hlim := mul_le_mul_of_nonneg_left ha'.le (show 0 ≤ e - 5 by linarith)
    linarith

/-- A small retained prefix forces too many occupied labels for a saturated
pair when the least positive scale lies between 17/200 and 3/25. -/
theorem seven_mid {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hm : 13 / 210 ≤ P (3 / 10)) (ha : 17 / 200 ≤ a) (ha' : a < 3 / 25)
    (hp : P (3 / 10 - 2 * a) + a / 2 < 13 / 210) : False := by
  have heven : ∀ᶠ n : ℕ in U, Even n :=
    hd.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn)
  have hperiod := Row2.minimumPeriod hP hx (by linarith)
  have hsum : windowMass P a (3 / 10 - a) + windowMass P a (3 / 10) =
      a / 2 + (P (3 / 10) - P (3 / 10 - 2 * a) - a / 2) := by
    unfold windowMass
    rw [show 3 / 10 - a - a = 3 / 10 - 2 * a by ring]
    ring
  obtain ⟨e, _, A, B, T, V, _, _, he, _, _, _, hzero, hAB, _, hrank, _, hT, hV, _, hsat⟩ :=
    saturatedWindowPair_profile hP heven hperiod (by linarith) (by linarith) (by linarith)
      hsum (by linarith)
  obtain ⟨n, hn, hn'⟩ := (hd.and hsat).exists
  have h7 := A10.seven_le_of_not_dvd_sixty he fun h => hn'.2.1.targetNotDvd (h.trans hn)
  have hbound := seven_pair_count hP ha ha' he hAB hT hV
    (x := fun n => leastPositive (S n)) (hsat.mono fun _ hn => hn.2.1)
  refine seven_pair_impossible ha ha' (by exact_mod_cast h7 : (7 : ℝ) ≤ e) (u := A.card)
    (v := B.card) ?_ ?_ ?_ ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg e)).trans hbound)
  · exact_mod_cast (Finset.card_pos.mpr ⟨0, hzero⟩ : 1 ≤ A.card)
  · exact_mod_cast Finset.card_le_card hAB
  · exact_mod_cast hrank

end Erdos361.Reciprocal
