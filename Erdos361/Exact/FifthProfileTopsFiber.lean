module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Full labels and their projections in the last window -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
  {e q : ℕ} [NeZero e] {A : Finset (ZMod e)}

/-- A full fine label accounts for every one of its sites in the coarse window. -/
private theorem full_sites {T x : ℕ} {M : AddSubmonoid ℕ}
    (hex : e ∣ x) (hx : x ≤ T) (hqe : q ∣ e) (c : ZMod q)
    (hfull : ∀ z ∈ lastWindow x T, (z : ZMod e) ∈ A → z ∈ M) :
    (A.filter fun r => (r.cast : ZMod q) = c).card * (x / e) ≤
      (windowFiber M x q T c).card := by
  classical
  let B := (A.filter fun r => (r.cast : ZMod q) = c) ×ˢ Finset.range (x / e)
  let v (p : ZMod e × ℕ) := ((T : ZMod e) - p.1).val + e * p.2
  let f (p : ZMod e × ℕ) := T - v p
  have hv (p) (hp : p ∈ B) : v p < x := by
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have h := Nat.mul_le_mul_left e (Nat.succ_le_of_lt hi)
    rw [Nat.mul_div_cancel' hex, Nat.mul_succ] at h
    have := ((T : ZMod e) - p.1).val_lt
    unfold v
    omega
  have hf (p) (hp : p ∈ B) : (f p : ZMod e) = p.1 := by
    rw [show f p = T - v p from rfl, Nat.cast_sub ((hv p hp).le.trans hx)]
    simp [v]
  rw [← Finset.card_range (x / e), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    obtain ⟨hpA, hpc⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
    have hw : f p ∈ lastWindow x T := by
      have := hv p hp
      exact mem_lastWindow.mpr ⟨Nat.sub_le _ _, by unfold f; omega⟩
    refine Finset.mem_filter.mpr ⟨hw, ?_, hfull _ hw ((hf p hp).symm ▸ hpA)⟩
    rw [← ZMod.cast_natCast hqe, hf p hp, hpc]
  · intro p hp p' hp' h
    have hr := (hf p hp).symm.trans ((congrArg (Nat.cast : ℕ → ZMod e) h).trans (hf p' hp'))
    apply Prod.ext hr
    have hvv : v p = v p' := by
      have h₁ := hv p hp
      have h₂ := hv p' hp'
      unfold f at h
      omega
    unfold v at hvv
    rw [hr] at hvv
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos e) (Nat.add_left_cancel hvv)

/-- At vanishing minimum, all positive labels over a full zero class
fill their sites in the last window. -/
theorem fifth_profile_tops_fiber (D : FifthProfileData U S P a s)
    (ha : a = 0) (hex : ∀ᶠ n in U, e ∣ leastPositive (S n))
    (htail : LabelTail U S e 0 0) {μ lam : ZMod e → ℝ}
    (hL : LabelProfile U S (4 / 21) e μ lam) (hA : ∀ r ∈ A, 0 < μ r)
    (hqe : q ∣ e) (c : ZMod q) (k : ℕ)
    (hsparse : ∀ᶠ n in U, k *
      (windowFiber (S n) (leastPositive (S n)) q ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / q) :
    k * q * (A.filter fun r => (r.cast : ZMod q) = c).card ≤ e := by
  classical
  have hfull : ∀ᶠ n in U, ∀ r ∈ A, ∀ z ∈ lastWindow (leastPositive (S n)) ⌊(4 / 21 : ℝ) * n⌋₊,
      (z : ZMod e) = r → z ∈ S n := by
    refine (eventually_all_finset A).mpr ?_
    intro r hr
    have hcost := labelCost_of_leastScale D.hP.le_atTop hL (hA r hr)
    have ht : LabelTail U S e r (lam r) := by
      simpa using labelTail_add_labelCost le_rfl htail hcost
    have hw := (labelPacking (NeZero.pos e) D.hP (by norm_num) hL (hA r hr)).1
    have hlim := (tendsto_floor_mul_div D.hP.le_atTop
      (by norm_num : (0 : ℝ) ≤ 4 / 21)).sub D.hP.scale
    have hgap : lam r + μ r / 2 < 4 / 21 - a := by linarith [hA r hr]
    filter_upwards [ht (μ r / 2) (by linarith [hA r hr]), hlim.eventually (lt_mem_nhds hgap),
      D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hsmall hn₀
    intro z hz heq
    apply hn z heq
    rw [← sub_div] at hsmall
    have hlim' := (lt_div_iff₀ (Nat.cast_pos.mpr hn₀ : (0 : ℝ) < n)).mp hsmall
    have hwin : (⌊(4 / 21 : ℝ) * n⌋₊ : ℝ) < z + (leastPositive (S n) : ℝ) :=
      by exact_mod_cast (mem_lastWindow.mp hz).2
    linarith only [hlim', hwin]
  have hcut := tendsto_floor_mul_div D.hP.le_atTop (by norm_num : (0 : ℝ) ≤ 4 / 21)
  obtain ⟨n, hxn, hen, hn, hs, hl⟩ :=
    (D.hx.and (hex.and (hfull.and (hsparse.and
      (D.hP.scale.eventually_lt hcut (by rw [ha]; norm_num)))))).exists
  have hx : leastPositive (S n) ≤ ⌊(4 / 21 : ℝ) * n⌋₊ := by
    by_contra! h
    exact hl.not_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.le) (Nat.cast_nonneg n))
  have hcount := full_sites (A := A) (M := S n) hen hx hqe c (fun z hz hr => hn _ hr z hz rfl)
  have hpos := Nat.div_pos (Nat.le_of_dvd hxn hen) (NeZero.pos e)
  apply (Nat.mul_le_mul_right_iff hpos).mp
  rw [Nat.mul_div_cancel' hen]
  calc
    _ = q * (k * ((A.filter fun r => (r.cast : ZMod q) = c).card *
        (leastPositive (S n) / e))) := by ac_rfl
    _ ≤ q * (leastPositive (S n) / q) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hcount).trans hs)
    _ = _ := Nat.mul_div_cancel' (hqe.trans hen)

end Erdos361.Reciprocal
