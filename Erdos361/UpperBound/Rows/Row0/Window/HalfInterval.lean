module

public import Erdos361.UpperBound.Rows.Row0.Rigid
public import Erdos361.UpperBound.Rows.Row0.Prefix
import Mathlib.GroupTheory.OrderOfElement

/-! # Affine images of the row-zero prefix -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0

/-- In a half interval, equal sums of residues are equal as natural numbers. -/
private theorem freimanFunctionOn_affine {e : ℕ} [NeZero e] {C : Finset (ZMod e)}
    {u v : ZMod e} (hval : ∀ r ∈ C, 2 * (r * u + v).val < e) :
    FreimanFunctionOn C (fun r => ((r * u + v).val : ℚ)) := by
  intro w x y z hw hx hy hz heq
  have hadd (i j : ZMod e) (hi : i ∈ C) (hj : j ∈ C) :
      (i * u + v).val + (j * u + v).val = ((i + j) * u + (v + v)).val := by
    have hi' := hval i hi
    have hj' := hval j hj
    have hlt : (i * u + v).val + (j * u + v).val < e := by omega
    rw [← ZMod.val_add_of_lt hlt, add_mul, add_add_add_comm]
  have h : (w * u + v).val + (x * u + v).val = (y * u + v).val + (z * u + v).val := by
    rw [hadd w x hw hx, hadd y z hy hz, heq]
  simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ℚ)) h

/-- A rigid prefix of gcd one has no affine image of nonzero slope in a half interval. -/
theorem affine_slope_eq_zero {e : ℕ} [NeZero e] {B : Finset ℕ} (hgcd : B.gcd id = 1)
    (hrigid : ∀ f : ZMod e → ℚ,
      FreimanFunctionOn (B.image (fun z : ℕ => (z : ZMod e))) f →
      ∀ r ∈ B.image (fun z : ℕ => (z : ZMod e)), f r = f 0) {u v : ZMod e}
    (hval : ∀ r ∈ B.image (fun z : ℕ => (z : ZMod e)), 2 * (r * u + v).val < e) : u = 0 := by
  have hd : addOrderOf u ∣ B.gcd id := by
    apply Finset.dvd_gcd
    intro z hz
    have heq := hrigid _ (freimanFunctionOn_affine hval) (z : ZMod e)
      (Finset.mem_image_of_mem _ hz)
    have h : ((z : ZMod e) * u + v).val = (0 * u + v).val := by exact_mod_cast heq
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]
    simpa using add_right_cancel (ZMod.val_injective e h)
  rw [hgcd] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

/-- The exclusion applies simultaneously to all slopes and shifts for this order. -/
theorem no_affine_half_interval {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45) {e g : ℕ}
    [NeZero e] (hg : 0 < g)
    (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊) :
    ∀ᶠ n in U, ∀ u v : ZMod e, u ≠ 0 → ∃ r ∈
      (fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).image (fun z : ℕ => (z : ZMod e)),
      e ≤ 2 * (r * u + v).val := by
  filter_upwards [prefix_gcd_one hP hdiv hexcess,
    freiman_rigid hP hdiv hexcess ha₁ ha₂ hg hgx] with n hgcd hrigid
  intro u v hu
  by_contra! h
  exact hu (affine_slope_eq_zero hgcd hrigid h)

end Erdos361.Row0
