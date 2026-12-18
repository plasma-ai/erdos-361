module

public import Erdos361.Exact.SevenEarlySat
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Erdos361.UpperBound.Outer.Rows
import Mathlib.Tactic.Linarith

/-! # Saturation for two windows below eight twenty-sevenths -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {e : ℕ} {b : ZMod e} {A B : Finset (ZMod e)} {y T V : ℕ → ℕ} {Y : ℝ}

/-- A target in the triple sum of the long support would force three
copies of the upper cutoff to reach the target plus a period. -/
private theorem pair_three (D : SevenEarlyData U S P a s) (hy : IsActualPeriod U S y Y)
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 s))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hpair : ∀ᶠ n in U, SaturatedWindowPair (S n) n (y n) (T n) (V n) e A B) :
    b ∉ B + B + B := by
  intro hhit
  have hv := hV.eventually (gt_mem_nhds (show s < 1 / 3 by linarith [D.hu]))
  have hx := hy.tendsto.eventually (lt_mem_nhds hy.pos)
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := D.hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, hp, hbn, hS, hyn, hn, h₁, h₂⟩ :=
    (hpair.and (hb.and (D.hP.omits.and (hy.mem.and
      (hpos.and (hv.and hx)))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv' : 3 * V n < n := by
    exact_mod_cast (show 3 * (V n : ℝ) < n by linarith [(div_lt_iff₀ hn').mp h₁])
  have hy' : 0 < y n := by exact_mod_cast (div_pos_iff_of_pos_right hn').mp h₂
  have := target_add_period_le_of_halfFull_triple B hS hyn hy' hp.orderPos hp.orderDvd
    (by omega) (hbn.symm ▸ hhit) hp.halfFull.2
  omega

/-- The first member of a positive-mass label lies strictly below the
cutoff in the limit, so it survives trimming of the long window. -/
private theorem pair_support (D : SevenEarlyData U S P a s) (he : 0 < e)
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 s))
    (hpair : ∀ᶠ n in U, SaturatedWindowPair (S n) n (y n) (T n) (V n) e A B)
    (μ lam : ZMod e → ℝ) (hL : LabelProfile U S s e μ lam) (r : ZMod e) (hr : 0 < μ r) :
    r ∈ B := by
  have hpack := (labelPacking he D.hP (by linarith [D.hl]) hL hr).1
  obtain ⟨m, hm, hlim⟩ := hL.least r hr
  have hlt := hlim.eventually_lt hV (by linarith)
  obtain ⟨n, hp, hmn, hmnV, hn⟩ :=
    (hpair.and (hm.and (hlt.and (D.hP.le_atTop (eventually_gt_atTop 0))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : m n ≤ V n := by exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hmnV).le
  obtain ⟨_, _, hS, hlabel⟩ := mem_labelMembers.mp hmn.1
  rw [← hp.longProjection]
  exact Finset.mem_image.mpr ⟨(m n : ZMod (y n)), natCast_mem_rowResidues hS hle,
    (ZMod.cast_natCast hp.orderDvd _).trans hlabel⟩

/-- A pair of windows exceeding half the period has a saturated odd
quotient. Its order bounds the combined mass of the two windows. -/
theorem seven_early_pair (D : SevenEarlyData U S P a s) {u ell : ℝ}
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (hus : u ≤ s)
    (hb : 2 * (u + s) ≤ 1 + Y) (ht : u + s - 3 * Y / 2 ≤ 1 - ell)
    (h : Y / 2 < windowMass P Y u + windowMass P Y s) :
    ∃ (e : ℕ) (b : ZMod e) (A B : Finset (ZMod e)), SevenEarlySat D e b A B ell ∧
      windowMass P Y u + windowMass P Y s ≤ ((e : ℝ) + 1) / (2 * e) * Y := by
  have heven : ∀ᶠ n : ℕ in U, Even n := D.hd.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn)
  obtain ⟨e, b, A, B, T, V, θ, _, he, ho, hcap, hb₀, hA, hsub, hmiss, hsize, hcard,
      _, hV, hθ, htail⟩ :=
    saturatedWindowPair_profile D.hP heven hy hu hus hb (add_sub_cancel _ _).symm (sub_pos.mpr h)
  have hn : ¬ e ∣ 60 := by
    intro hd
    obtain ⟨_, hd', _, hs, _⟩ := (D.hd.and htail).exists
    exact hs.targetNotDvd (hd.trans hd')
  have htgt := htail.mono fun _ hn => hn.1
  have hp := htail.mono fun _ hn => hn.2.1
  refine ⟨e, b, A, B, ⟨A10.seven_le_of_not_dvd_sixty he hn, ho, hn, hb₀, hA, hsub, hsize,
    hcard, hmiss, pair_three D hy hV htgt hp, htgt, ?_, pair_support D he hV hp⟩, ?_⟩
  · intro c hc
    apply labelTail_of_error D.hP.le_atTop hθ
    filter_upwards [htail] with n htn
    intro z hz hZ
    exact htn.2.2 z (hz.symm ▸ hc)
      ((add_le_add_left (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)) _).trans hZ.le)
  · have hδ := (le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr h))).mp hcap
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr he))).mpr
    linarith only [hδ]

end Erdos361.Reciprocal
