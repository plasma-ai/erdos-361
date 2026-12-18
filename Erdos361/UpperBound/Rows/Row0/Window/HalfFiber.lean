module

public import Erdos361.UpperBound.Rows.Row0.Window.PrefixWindow
import Erdos361.UpperBound.Anchors.A1.SixTails
import Mathlib.Tactic.Linarith

/-! # A half-fiber estimate from the projected window -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- A covered word fitting into three quarters of the arity forces half the zero fiber vacant. -/
theorem half_zero_of_affine_cover {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y z : ℝ} {x T : ℕ → ℕ} {e g K h : ℕ} [NeZero e] {B : Finset (ZMod e)}
    {b : ZMod e} (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45)
    (hg : 0 < g) (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hy : IsActualPeriod U S x Y) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) (hlarge : Y / h < z)
    (hrank : h * B.card + 2 ≤ e + h) (hfit : 4 * (K + 2) ≤ 3 * h)
    (hcover : AffineCover B b K (fun α β => α ≠ β ∨ α = 0 ∨ 2 * h * B.card ≤ 2 * e + h)) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  let f (n : ℕ) := windowHoles (S n) (x n) e (T n)
  let D (n : ℕ) := ∑ c ∈ B, f n c
  let φ (n : ℕ) := x n / e
  have hpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hsur := mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos).mp hlarge) heR
  have hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 (B.card * Y - e * z)) :=
    A1.tendsto_holes he hy.tendsto hz hfix
  have hbound (k : ℕ) (hk : 0 < k) (hr : k * h * B.card ≤ k * e + h) :
      ∀ᶠ n in U, k * D n < φ n := by
    have hr' : (k : ℝ) * h * B.card ≤ k * (e : ℝ) + h := by exact_mod_cast hr
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hgate : (k : ℝ) * (B.card * Y - e * z) < Y := by
      apply lt_of_mul_lt_mul_right _ hpos.le
      nlinarith only [mul_le_mul_of_nonneg_right hr' hy.pos.le, mul_lt_mul_of_pos_left hsur hk']
    filter_upwards [hfix, A1.eventually_lt_of_tendsto hP.le_atTop
      (hD.const_mul (k : ℝ) |>.congr (f₂ := fun n => (e : ℝ) * ((k * D n : ℕ) : ℝ) / n)
        (fun n => by push_cast; ring)) hy.tendsto hgate] with n hn hlt
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    unfold φ
    rw [Nat.mul_div_cancel' hn.2.2.1]
    exact_mod_cast hlt
  have hsmall := hbound 1 (by decide) (by simpa using (show h * B.card ≤ e + h by omega))
  have hdouble : ∀ᶠ n in U, 2 * h * B.card ≤ 2 * e + h → 2 * D n < φ n := by
    by_cases h : 2 * h * B.card ≤ 2 * e + h
    · exact (hbound 2 (by decide) h).mono fun _ hn _ => hn
    exact Eventually.of_forall fun _ hh => (h hh).elim
  have hcap : Tendsto (fun n => (e : ℝ) * ((φ n - 1 : ℕ) : ℝ) / n) U (𝓝 Y) := by
    have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
    have hlim := hy.tendsto.sub he0
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hfix, hsmall] with n hn hlt
    have hφ : (e : ℝ) * φ n = x n := by exact_mod_cast Nat.mul_div_cancel' hn.2.2.1
    rw [Nat.cast_sub (show 1 ≤ φ n by omega), Nat.cast_one, mul_sub, mul_one, hφ, sub_div]
  by_contra hhalf
  have hcost := prefix_window_cost hP hdiv hexcess ha₁ ha₂ hg hgx hy he hT hcap
    ((hfix.and hb).mono fun _ hn => ⟨hn.1.2.2.1, hn.2⟩) hcover (by
      filter_upwards [hsmall, hdouble, Ultrafilter.eventually_not.mpr hhalf] with n hlt htwo hzero
      rw [one_mul] at hlt
      have hs (α : ZMod e) (hα : α ∈ B) : f n α ≤ D n :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα
      change φ n - 1 < φ n ∧ (∀ α ∈ B, f n α ≤ φ n - 1) ∧ _
      refine ⟨by omega, fun α hα => by have := hs α hα; omega, ?_⟩
      intro α hα β hβ hgood
      change f n α + f n β ≤ φ n - 1
      by_cases hne : α ≠ β
      · have hh : f n α + f n β ≤ D n := by
          rw [← Finset.sum_pair hne]
          exact Finset.sum_le_sum_of_subset
            (Finset.insert_subset hα (Finset.singleton_subset_iff.mpr hβ))
        omega
      have heq := not_ne_iff.mp hne
      subst β
      rcases hgood with h | rfl | h
      · exact (h rfl).elim
      · change ¬ 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ φ n at hzero
        change (φ n - (windowFiber (S n) (x n) e (T n) 0).card) +
          (φ n - (windowFiber (S n) (x n) e (T n) 0).card) ≤ φ n - 1
        omega
      · have := htwo h
        have := hs α hα
        omega)
  have hfit' : 4 * ((K : ℝ) + 2) ≤ 3 * h := by exact_mod_cast hfit
  nlinarith only [hcost, mul_le_mul_of_nonneg_right hfit' ht, hbudget, hy.pos]

end Erdos361.Row0
