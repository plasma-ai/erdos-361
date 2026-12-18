module

public import Erdos361.UpperBound.General.SaturatedPair
public import Erdos361.UpperBound.Rows.Row10.ShortConductor
public import Erdos361.Certificates.T1Windows.Rows
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Conductor heights of the shorter reverse window -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row10

open Certificates.T1Windows

/-- A saturated pair's short zero-fiber vacancy is bounded by the total remaining capacity. -/
private theorem zero_holes_le {S : AddSubmonoid ℕ} {n x u v e : ℕ} {A B : Finset (ZMod e)}
    (hs : SaturatedWindowPair S n x u v e A B) (hx : 0 < x) (hxS : x ∈ S) :
    (windowHoles S x e u 0 : ℝ) +
      ((rowResidues S x u).card + (rowResidues S x v).card : ℝ) ≤
      ((A.card : ℝ) + B.card) * (x / e : ℕ) := by
  have h₀ := Shared.sum_windowHoles (T := u) hxS hx hs.orderPos hs.orderDvd
  have h₁ := Shared.sum_windowHoles (T := v) hxS hx hs.orderPos hs.orderDvd
  rw [hs.shortProjection] at h₀
  rw [hs.longProjection] at h₁
  have hsingle := Finset.single_le_sum (f := fun i => (windowHoles S x e u i : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hs.zero
  have hn : 0 ≤ ∑ i ∈ B, (windowHoles S x e v i : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  linarith only [h₀, h₁, hsingle, hn]

/-- Given the certified deficit of the short zero fiber, two or three copies fill every
multiple above the indicated physical height, with at most one quotient period per slot
of rounding. -/
private theorem mem_of_zero_holes {S : AddSubmonoid ℕ} {y e v z h : ℕ}
    (hy : y ∈ S) (he : 0 < e) (hd : e ∣ y) (hh : h = 2 ∨ h = 3)
    (hholes : (if h = 2 then 2*h else h) * windowHoles S y e v 0 < y/e)
    (hz : e ∣ z)
    (hcut : (h : ℝ)*((v : ℝ)-y+e+e*(windowHoles S y e v 0 : ℝ)) ≤ z) : z ∈ S := by
  obtain ⟨w,hw⟩ := Shared.exists_windowStart he v y (0 : ZMod e)
  have hw' : (w : ℝ) ≤ (v : ℝ)-y+e := by exact_mod_cast hw.2.2
  apply Shared.filledTails S y e h (fun _ => v) (fun _ => 0) (fun _ => w) hy he hd hh
    (fun _ => hw) _ z _ _
  · rcases hh with rfl | rfl <;> simp at hholes ⊢ <;> omega
  · simpa using (ZMod.natCast_eq_zero_iff z e).mpr hz
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hterm := mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) h)
    exact_mod_cast (show (h : ℝ)*w + e*(h*(windowHoles S y e v 0 : ℝ)) ≤ z by
      nlinarith only [hterm,hcut])

/-- The donor gate for an admissible odd order and a prescribed cap. The vacancy is
in units of the shorter zero fiber, and rounding costs at most `h*e`. -/
theorem window_conductor_finite {S : AddSubmonoid ℕ} {n x u v e d : ℕ}
    {A B : Finset (ZMod e)} (hs : SaturatedWindowPair S n x u v e A B)
    (hx : 0 < x) (hxS : x ∈ S) (he5 : 5 ≤ e) (hed : e < d) (hd15 : d ≤ 15)
    (hex : ((d : ℝ)+1)*x < 2*d*((rowResidues S x u).card + (rowResidues S x v).card : ℝ)) :
    ∀ z : ℕ, e ∣ z →
      (copies e d : ℝ) * ((u : ℝ) - ((d : ℝ)+e)/(2*d)*x + e) ≤ z → z ∈ S := by
  let F := windowHoles S x e u 0
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he : 0 < (e : ℝ) := by exact_mod_cast hs.orderPos
  have hφ : (e : ℝ) * (x / e : ℕ) = x := by exact_mod_cast (Nat.mul_div_cancel' hs.orderDvd)
  have hr : (2 : ℝ)*((A.card : ℝ)+B.card) = e+1 := by exact_mod_cast hs.rank
  have hH := zero_holes_le hs hx hxS
  change (F : ℝ) + _ ≤ _ at hH
  have hslack : 2 * (d : ℝ) * (F : ℝ) < ((d : ℝ) - e) * (x / e : ℕ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*(d : ℝ) by positivity),
      congrArg (· * ((d : ℝ)*(x / e : ℕ))) hr, hex, congrArg (· * ((d : ℝ)+1)) hφ]
  have hFphys : (e : ℝ) * F ≤ ((d : ℝ)-e)/(2*d)*x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left hslack he, congrArg (· * ((d : ℝ)-e)) hφ]
  have hcopies : copies e d = 2 ∨ copies e d = 3 := by unfold copies; split <;> simp
  intro z hz hcut
  refine mem_of_zero_holes (v := u) hxS hs.orderPos hs.orderDvd hcopies ?_ hz ?_
  · have he' : (5 : ℝ) ≤ e := by exact_mod_cast he5
    have hd' : (d : ℝ) ≤ 15 := by exact_mod_cast hd15
    by_cases h : d ≤ 2*e
    · simp [copies, h]
      have hh : (d : ℝ) ≤ 2*e := by exact_mod_cast h
      have hr' : (4 : ℝ)*F < (x / e : ℕ) := by
        by_contra! hbad
        nlinarith only [hslack, mul_le_mul_of_nonneg_left hbad hd.le,
          mul_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg (α := ℝ) (x/e))]
      exact_mod_cast hr'
    · simp [copies, h]
      have hh : (d : ℝ) ≤ 3*e := by linarith
      have hr' : (3 : ℝ)*F < (x / e : ℕ) := by
        by_contra! hbad
        nlinarith only [hslack, mul_le_mul_of_nonneg_left hbad hd.le,
          mul_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg (α := ℝ) (x/e))]
      exact_mod_cast hr'
  · have hcoeff : 1 - ((d : ℝ)+e)/(2*d) = ((d : ℝ)-e)/(2*d) := by field_simp; ring
    have hbase : (u : ℝ)-x+e+e*F ≤ (u : ℝ)-((d : ℝ)+e)/(2*d)*x+e := by
      nlinarith only [hFphys, congrArg (· * (x : ℝ)) hcoeff]
    exact (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)).trans hcut

end Erdos361.Row10
