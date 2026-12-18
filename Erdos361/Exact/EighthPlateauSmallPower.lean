module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Prefix bounds from powers of the projected windows -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

/-- Above the phase bound, the power has bounded quotient order.
The same labels bound every shorter prefix as well. -/
theorem eighth_plateau_power {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s) {t q : ℝ}
    (h : ℕ) (hh : 1 ≤ h) (ht : 0 ≤ t) (hb : h * t ≤ 1 + a)
    (hr : ∀ e r : ℕ, 8 ≤ e → ¬ e ∣ 420 → h * r + 2 ≤ e + h → (r : ℝ) ≤ q * e)
    (hz : a / h < windowMass P a t) :
    ∀ u : ℝ, 0 ≤ u → u ≤ t → P u ≤ q * max 0 (u - a) := by
  classical
  have hx := leastPositive_actualPeriod D.hP D.ha
  obtain ⟨e, T, b, w, C, he, hno, -, hcard, -, -, -, -, -, -, hT, -, hev⟩ :=
    Row3.exists_powerIndexOn (h := h) (β := 1 / h) D.hP hx (D.hS.mono fun _ hn => hn.1)
      (by decide) hh (by rw [mul_one_div, div_self (by positivity)]) ht hb
      (by rwa [div_mul_eq_mul_div, one_mul])
  have he8 : 8 ≤ e := by
    by_contra! h
    interval_cases e <;> exact hno (by decide)
  have hc := hr e C.card he8 hno hcard
  let : NeZero e := ⟨he.ne'⟩
  intro u hu hut
  let E (n : ℕ) := min ⌊u * n⌋₊ (T n)
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 u) := by
    have hf : Tendsto (fun n : ℕ => (⌊u * n⌋₊ : ℝ) / n) U (𝓝 u) :=
      tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hu))
    have h := hf.min hT
    rw [min_eq_left hut] at h
    exact h.congr' (Eventually.of_forall fun n => by
      simp only [E, Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)])
  have hcls : ∀ᶠ n in U, ∀ z ∈ S n, 1 ≤ z → z ≤ E n → (z : ZMod e) ∈ C := by
    filter_upwards [hev] with n hn z hz _ hzE
    rw [← hn.2.2.2.2.1, ← ZMod.cast_natCast hn.2.2.2.1 z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz (hzE.trans (min_le_right _ _)))
  have hcount := A1.prefix_le_of_labels D.hP E hE C hcls
    (fun _ n => (leastPositive (S n) : ℝ)) (fun _ => a) (fun _ => D.hP.scale)
    (fun _ => Eventually.of_forall fun n z hz h1 _ => by
      exact_mod_cast (Nat.sInf_le ⟨h1, hz⟩ : leastPositive (S n) ≤ z))
  rw [Finset.sum_const, nsmul_eq_mul] at hcount
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr he : (0 : ℝ) < e)
  linarith only [hcount, mul_le_mul_of_nonneg_right hc (le_max_left 0 (u - a))]

end Erdos361.Reciprocal
