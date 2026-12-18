module

public import Erdos361.Exact.OuterLowData
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import all Erdos361.Exact.FifthProfileTopsFiber
import all Erdos361.Exact.FifthProfileTopsLayer
import Erdos361.Exact.FifthProfileTopsKneser
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Mass layers over a full zero class in bands six through nine -/

@[expose] public section

open Filter Topology Finset
open OpenMathAgents (mem_sumFinset_iff)

namespace Erdos361.Reciprocal

open Shared Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
  {k e q h : ℕ} [NeZero e]

/-- Every smaller missing quotient has sparse fibers. -/
def OuterLowSparseBelow (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (t : ℝ) (e : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q ∣ e → q < e → (∀ᶠ n : ℕ in U, ¬ q ∣ n) →
    ∀ c : ZMod q, ∀ᶠ n in U,
      2 * (windowFiber (S n) (leastPositive (S n)) q ⌊t * n⌋₊ c).card ≤ leastPositive (S n) / q

/-- At vanishing minimum, all positive labels over a full zero class
fill their sites in the last window. -/
private theorem outer_low_tops_fiber {A : Finset (ZMod e)}
    (D : OuterLowData U S P a t k) (ht : 0 < t)
    (ha : a = 0) (hex : ∀ᶠ n in U, e ∣ leastPositive (S n))
    (htail : LabelTail U S e 0 0) {μ lam : ZMod e → ℝ}
    (hL : LabelProfile U S t e μ lam) (hA : ∀ r ∈ A, 0 < μ r)
    (hqe : q ∣ e) (c : ZMod q) (j : ℕ)
    (hsparse : ∀ᶠ n in U, j *
      (windowFiber (S n) (leastPositive (S n)) q ⌊t * n⌋₊ c).card ≤
        leastPositive (S n) / q) :
    j * q * (A.filter fun r => (r.cast : ZMod q) = c).card ≤ e := by
  classical
  have hfull : ∀ᶠ n in U, ∀ r ∈ A, ∀ z ∈ lastWindow (leastPositive (S n)) ⌊t * n⌋₊,
      (z : ZMod e) = r → z ∈ S n := by
    refine (eventually_all_finset A).mpr ?_
    intro r hr
    have hcost := labelCost_of_leastScale D.hP.le_atTop hL (hA r hr)
    have htailr : LabelTail U S e r (lam r) := by
      simpa using labelTail_add_labelCost le_rfl htail hcost
    have hw := (labelPacking (NeZero.pos e) D.hP ht.le hL (hA r hr)).1
    have hlim := (tendsto_floor_mul_div D.hP.le_atTop
      ht.le).sub D.hP.scale
    have hgap : lam r + μ r / 2 < t - a := by linarith [hA r hr]
    filter_upwards [htailr (μ r / 2) (by linarith [hA r hr]), hlim.eventually (lt_mem_nhds hgap),
      D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hsmall hn₀
    intro z hz heq
    apply hn z heq
    rw [← sub_div] at hsmall
    have hlim' := (lt_div_iff₀ (Nat.cast_pos.mpr hn₀ : (0 : ℝ) < n)).mp hsmall
    have hwin : (⌊t * n⌋₊ : ℝ) < z + (leastPositive (S n) : ℝ) :=
      by exact_mod_cast (mem_lastWindow.mp hz).2
    linarith only [hlim', hwin]
  have hcut := tendsto_floor_mul_div D.hP.le_atTop ht.le
  obtain ⟨n, hxn, hen, hn, hs, hl⟩ :=
    (D.hx.and (hex.and (hfull.and (hsparse.and
      (D.hP.scale.eventually_lt hcut (by rw [ha]; exact ht)))))).exists
  have hx : leastPositive (S n) ≤ ⌊t * n⌋₊ := by
    by_contra! h
    exact hl.not_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.le) (Nat.cast_nonneg n))
  have hcount := full_sites (A := A) (M := S n) hen hx hqe c (fun z hz hr => hn _ hr z hz rfl)
  have hpos := Nat.div_pos (Nat.le_of_dvd hxn hen) (NeZero.pos e)
  apply (Nat.mul_le_mul_right_iff hpos).mp
  rw [Nat.mul_div_cancel' hen]
  calc
    _ = q * (j * ((A.filter fun r => (r.cast : ZMod q) = c).card *
        (leastPositive (S n) / e))) := by ac_rfl
    _ ≤ q * (leastPositive (S n) / q) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hcount).trans hs)
    _ = _ := Nat.mul_div_cancel' (hqe.trans hen)

/-- Count positive labels whose least scale is below the height
permitted by an h-fold sum. -/
theorem outer_low_tops_layer (D : OuterLowData U S P a t k) (ht : 0 < t)
    (ha : a = 0) (hex : ∀ᶠ n in U, e ∣ leastPositive (S n))
    (htail : LabelTail U S e 0 0) (hsparse : OuterLowSparseBelow U S t e)
    {μ lam : ZMod e → ℝ} (hL : LabelProfile U S t e μ lam)
    {b : ZMod e} (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hh : 5 ≤ h) :
    (univ.filter fun r => max 0 (t - 1 / (h : ℝ)) < μ r).card ≤
      max ((e - 2) / h + 1) (e / 16) := by
  classical
  let A := univ.filter fun r => max 0 (t - 1 / (h : ℝ)) < μ r
  have he := NeZero.pos e
  have hh₀ : 0 < h := by omega
  have hzero := labelTail_lowerWidth D.hP.le_atTop hL he le_rfl htail
  have h0 : (0 : ZMod e) ∈ A := by
    apply mem_filter.mpr
    have hp : (0 : ℝ) < 1 / h := by positivity
    exact ⟨mem_univ _, max_lt (by linarith [le_max_right (0 : ℝ) (t - 0)])
      (by linarith [le_max_right (0 : ℝ) (t - 0)])⟩
  have hA (r) (hr : r ∈ A) : 0 < μ r := (max_lt_iff.mp (mem_filter.mp hr).2).1
  have hmiss : ¬ WordSum A h b := by
    intro hm
    obtain ⟨w, hw, hw'⟩ := (mem_sumFinset_iff _ _).mp ((mem_sumFinset_iff_wordSum h0).mpr hm)
    have hrow := labelTailRow D.hP hL ht.le he hb w (fun i => hA _ (hw i))
      (show (0 : ℝ) ≤ 0 from le_rfl) (by rw [hw', sub_self]; exact htail)
    have : Nonempty (Fin h) := ⟨⟨0, hh₀⟩⟩
    have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
      fun i _ => (max_lt_iff.mp (mem_filter.mp (hw i)).2).2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
      ← mul_div_assoc (h : ℝ) 1 (h : ℝ), mul_one, div_self (by positivity : (h : ℝ) ≠ 0)] at hlt
    linarith only [hlt, hrow]
  obtain ⟨q, hq, hqe, hnq, hrank⟩ := fifth_profile_tops_kneser hh₀ h0 hmiss
  rcases (Nat.le_of_dvd he hqe).eq_or_lt with heq | hlt
  · subst q
    have hid : (ZMod.cast : ZMod e → ZMod e) = id := by ext r; simp
    rw [hid, image_id] at hrank
    exact full_rank hh hrank
  have hmissq : ∀ᶠ n : ℕ in U, ¬ q ∣ n := by
    filter_upwards [hb] with n hn
    intro h
    exact hnq (by rw [← hn, ZMod.cast_natCast hqe, (ZMod.natCast_eq_zero_iff _ _).mpr h])
  have hq8 : 8 ≤ q := by
    obtain ⟨n, hn, hm⟩ := (D.hdiv.and hmissq).exists
    by_contra! h
    have hq' : q ∣ 420 := by interval_cases q <;> decide
    have hm' : 420 ∣ outerLowMod k := by unfold outerLowMod; split_ifs <;> decide
    exact hm (hq'.trans (hm'.trans hn))
  let π := (ZMod.cast : ZMod e → ZMod q)
  let B := A.image π
  have hcount : A.card = ∑ c ∈ B, (A.filter fun r => π r = c).card :=
    Finset.card_eq_sum_card_fiberwise (f := π) (t := B) fun _ hr => mem_image_of_mem _ hr
  change A.card ≤ _
  apply sparse_rank hh hq8 hrank hlt.le
  rw [hcount, Finset.mul_sum]
  exact (sum_le_sum (s := B) (fun c _ =>
    outer_low_tops_fiber D ht ha hex htail hL hA hqe c 2
      (hsparse q hq hqe hlt hmissq c))).trans_eq (by simp [B, π])

end Erdos361.Reciprocal
