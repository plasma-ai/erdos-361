module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The dense order-seven exception below one quarter -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row15

open Shared

private theorem labelCost_repeat {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {r : ZMod 7} {y : ℝ} (h : LabelCost U S 7 r y) (k : ℕ) :
    LabelCost U S 7 ((k : ZMod 7) * r) ((k : ℝ) * y) := by
  simpa [nsmul_eq_mul] using labelCost_sum (h := k) (fun _ => h)

private theorem least_labelCost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {s : ℝ} {μ lam : ZMod 7 → ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hL : LabelProfile U S s 7 μ lam)
    {r : ZMod 7} (hμ : 0 < μ r) : LabelCost U S 7 r (lam r) := by
  obtain ⟨m, hm, hlim⟩ := hL.least r hμ
  refine ⟨m, hm.mono (fun _ hn => ⟨(mem_labelMembers.mp hn.1).2.2.1,
    (mem_labelMembers.mp hn.1).2.2.2⟩), ?_⟩
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds (show lam r < lam r + ε by linarith)),
    hU (eventually_gt_atTop 0)] with n hn hnpos
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hnpos
  exact (div_lt_iff₀ hn₀).mp hn |>.le

private theorem label_index {r : ZMod 7} (hr : r ≠ 0) (c : ZMod 7) :
    ∃ j : ℕ, j ≤ 6 ∧ (j : ZMod 7) * r = c := by
  let : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  refine ⟨(c / r).val, by have := ZMod.val_lt (c / r); omega, ?_⟩
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hr]

private theorem extra_target {b j : ℕ} (hb : b = 5 ∨ b = 6) (hj₀ : 2 ≤ j) (hj₁ : j ≤ 6) :
    ∃ k : Fin 3, ∃ q : Fin 3, (k : ℕ) ≠ 0 ∧
      ((q : ℕ) : ZMod 7) + ((k : ℕ) : ZMod 7) * (j : ZMod 7) = (b : ZMod 7) := by
  rcases hb with rfl | rfl <;> interval_cases j <;> decide +kernel

private theorem no_extra_orderSeven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hs₀ : 0 ≤ s) (hs₁ : s < 1 / 4) {r : ZMod 7} (hr : r ≠ 0)
    {b : ℕ} (hb : b = 5 ∨ b = 6)
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod 7) = (b : ZMod 7) * r)
    (htail : ∀ q : ℕ, q ≤ 2 → LabelTail U S 7 ((q : ZMod 7) * r) (1 / 2))
    {μ lam : ZMod 7 → ℝ} (hL : LabelProfile U S s 7 μ lam) (c : ZMod 7)
    (hc₀ : c ≠ 0) (hcr : c ≠ r) : μ c = 0 := by
  apply le_antisymm _ (labelMass_nonneg hL c)
  by_contra! hc
  have hcap := labelPacking (by decide : 0 < 7) hP hs₀ hL hc
  obtain ⟨j, hj₁, hjc⟩ := label_index hr c
  have hj₀ : 2 ≤ j := by
    by_contra! h
    interval_cases j
    · exact hc₀ (by simpa using hjc.symm)
    · exact hcr (by simpa using hjc.symm)
  obtain ⟨k, q, _, hword⟩ := extra_target hb hj₀ hj₁
  have hsum : ((q : ℕ) : ZMod 7) * r + ((k : ℕ) : ZMod 7) * c = (b : ZMod 7) * r := by
    rw [← hjc, ← mul_assoc, ← add_mul, hword]
  have hcst := labelCost_repeat (least_labelCost hP.le_atTop hL hc) (k : ℕ)
  have htarget := labelTail_add_labelCost (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (htail q (by omega)) hcst
  rw [hsum] at htarget
  have hlim := one_le_of_labelTail_target hP hres htarget
  have hk : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show (k : ℕ) ≤ 2 by omega)
  have hk₀ : (0 : ℝ) ≤ (k : ℕ) := by positivity
  have hlo := mul_le_mul_of_nonneg_left (show lam c ≤ s by linarith) hk₀
  have hhi := mul_le_mul_of_nonneg_right hk hs₀
  linarith

private theorem residual_no_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    {r : ZMod 7} {b : ℕ}
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod 7) = (b : ZMod 7) * r)
    {μ lam : ZMod 7 → ℝ} (hL : LabelProfile U S s 7 μ lam) (hr : 0 < μ r)
    {C : ℝ} (hC : 0 ≤ C) (hN : C < 1 - (b : ℝ) * lam r) :
    ¬ LabelTail U S 7 0 C := by
  intro ht
  let N := 1 - (b : ℝ) * lam r
  let ε := (N - C) / 2
  have hε : 0 < ε := by dsimp [ε, N]; linarith
  have hεN : C + ε < N := by dsimp [ε, N]; linarith
  obtain ⟨m, hm, hmlim⟩ := hL.least r hr
  have hcost : Tendsto (fun n => (b : ℝ) * ((m n : ℝ) / n)) U (𝓝 ((b : ℝ) * lam r)) :=
    tendsto_const_nhds.mul hmlim
  have hbudget : ∀ᶠ n : ℕ in U, (b : ℝ) * ((m n : ℝ) / n) < 1 - (C + ε) :=
    hcost.eventually (gt_mem_nhds (by dsimp [N] at hεN; linarith))
  have hfalse : ∀ᶠ n : ℕ in U, False := by
    filter_upwards [hbudget, hm, hres, hP.omits, ht ε hε, hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hm hnres hno htail hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hsc : (b : ℝ) * m n < (1 - (C + ε)) * n := by
      rw [← mul_div_assoc] at hn
      exact (div_lt_iff₀ hn').mp hn
    have hmn : b * m n ≤ n := by
      have h := mul_nonneg (show 0 ≤ C + ε by linarith) hn'.le
      exact_mod_cast (show (b : ℝ) * m n ≤ n by nlinarith)
    have hclass : ((n - b * m n : ℕ) : ZMod 7) = 0 := by
      rw [Nat.cast_sub hmn, Nat.cast_mul, hnres, (mem_labelMembers.mp hm.1).2.2.2, sub_self]
    have hlower : (C + ε) * n ≤ (n - b * m n : ℕ) := by
      rw [Nat.cast_sub hmn, Nat.cast_mul]
      nlinarith
    have hmiss := htail (n - b * m n) hclass hlower
    have hword : b * m n ∈ S n := (S n).nsmul_mem (mem_labelMembers.mp hm.1).2.2.1 b
    exact hno (by simpa only [Nat.add_sub_of_le hmn] using (S n).add_mem hword hmiss)
  exact hfalse.exists.elim fun _ h => h

/-- Three half-height tails and a target of label five or six give the order-seven ramp.
A missing zero-class residual of height N forbids a tail at 2N/b. The dense zero-class
bound then charges at least N/b against the zero-label width. -/
theorem orderSeven_tailCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hlo : 5 / 24 ≤ s) (hhi : s ≤ 37 / 150) {r : ZMod 7} (hr : r ≠ 0)
    {b : ℕ} (hb : b = 5 ∨ b = 6)
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod 7) = (b : ZMod 7) * r)
    (hdvd : ∀ᶠ n in U, 7 ∣ leastPositive (S n))
    (htail : ∀ q : ℕ, q ≤ 2 → LabelTail U S 7 ((q : ZMod 7) * r) (1 / 2)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  classical
  let : NeZero (7 : ℕ) := ⟨by decide⟩
  have hs : 0 ≤ s := by linarith
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs 7
  have hsum := sum_labelMass hP.toIsProfile hL
  have hsum' : ∑ c : ZMod 7, μ c = μ 0 + μ r := by
    rw [← Finset.sum_subset (show ({0, r} : Finset (ZMod 7)) ⊆ Finset.univ by simp)
      (fun c _ hc => ?_)]
    · simp [Ne.symm hr]
    · exact no_extra_orderSeven hP hs (by linarith) hr hb hres htail hL c
        (by intro h; exact hc (by simp [h])) (by intro h; exact hc (by simp [h]))
  rw [hsum'] at hsum
  norm_num at hsum
  have hzero : μ 0 ≤ s := by
    have h := labelMass_le_width (by decide : 0 < 7) hP hs hL (0 : ZMod 7)
    exact h.trans (max_le hs (by linarith))
  by_cases hpos : 0 < μ r
  swap
  · have h : μ r ≤ 0 := le_of_not_gt hpos
    linarith
  have hpacking := labelPacking (by decide : 0 < 7) hP hs hL hpos
  have hb₀ : (0 : ℝ) < b := by rcases hb with rfl | rfl <;> norm_num
  have hb₅ : (5 : ℝ) ≤ b := by rcases hb with rfl | rfl <;> norm_num
  have hb₆ : (b : ℝ) ≤ 6 := by rcases hb with rfl | rfl <;> norm_num
  have hcopyWord : ((2 : ℕ) : ZMod 7) * r + ((b - 2 : ℕ) : ZMod 7) * r = (b : ZMod 7) * r := by
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le (show 2 ≤ b by omega)]
  have hrep := labelCost_repeat (least_labelCost hP.le_atTop hL hpos) (b - 2)
  have htarget := labelTail_add_labelCost (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (htail 2 le_rfl) hrep
  rw [hcopyWord] at htarget
  have hcopy := one_le_of_labelTail_target hP hres htarget
  let N := 1 - (b : ℝ) * lam r
  have hN : N ≤ 1 / 4 := by
    dsimp [N]
    rcases hb with rfl | rfl <;> norm_num at hcopy ⊢ <;> linarith
  have hrecip : (1 / 6 : ℝ) ≤ 1 / b := one_div_le_one_div_of_le hb₀ hb₆
  by_cases hN₀ : 0 < N
  · let C := 2 * N / (b : ℝ)
    have hCN : C < N := by
      dsimp [C]
      rw [div_lt_iff₀ hb₀]
      nlinarith [mul_pos hN₀ (show 0 < (b : ℝ) - 2 by linarith)]
    have hC₀ : 0 ≤ C := by dsimp [C]; positivity
    have hno := residual_no_tail hP hres hL hpos hC₀ hCN
    have hZ := denseZeroClass_labelMass_le hP (by decide : 0 < 7) hs
      (by linarith [hpacking.1, hpacking.2]) hdvd hL hno
    have hcharge : μ 0 ≤ s - N / b := by
      refine hZ.trans (max_le ?_ ?_)
      · dsimp [C]
        ring_nf
        exact le_rfl
      · have hNsmall : N / (b : ℝ) ≤ 1 / 20 := by
          rw [div_le_iff₀ hb₀]
          linarith
        linarith
    have hidentity : N / (b : ℝ) + lam r = 1 / b := by
      dsimp [N]
      rw [sub_div, mul_comm (b : ℝ), mul_div_cancel_right₀ _ hb₀.ne', sub_add_cancel]
    linarith [hpacking.1]
  · have hcost : (1 / (b : ℝ)) ≤ lam r := (div_le_iff₀ hb₀).mpr (by
      dsimp [N] at hN₀
      linarith only [le_of_not_gt hN₀])
    linarith [hpacking.1]

private theorem fiber_card_seven {S : AddSubmonoid ℕ} {x T : ℕ}
    (hx : 0 < x) (h7 : 7 ∣ x) (r : ZMod 7) : (windowFiber S x 7 T r).card ≤ x / 7 := by
  classical
  have h := card_mul_le_of_same_label (lo := T + 1 - x) (hi := T) (by decide : 0 < 7)
    (windowFiber S x 7 T r) r (fun z hz => by
      obtain ⟨hzW, hzlabel, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzT, hlast⟩ := Shared.mem_lastWindow.mp hzW
      exact ⟨by omega, hzT, hzlabel⟩)
  have hdiv := Nat.div_mul_cancel h7
  omega

private theorem enough_seven_fibers {S : AddSubmonoid ℕ} {x T : ℕ} {r : ZMod 7}
    (hxS : x ∈ S) (hx : 0 < x) (h7 : 7 ∣ x) (hr : r ≠ 0)
    (hpair : ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 7)) = {0, r})
    (hm : (x : ℝ) / 4 < (rowResidues S x T).card)
    {u v : ZMod 7} (hu : u ∈ ({0, r} : Finset (ZMod 7))) (hv : v ∈ ({0, r} : Finset (ZMod 7))) :
    2 * (windowHoles S x 7 T u + windowHoles S x 7 T v) < x / 7 := by
  classical
  let R := rowResidues S x T
  let A := windowFiber S x 7 T 0
  let B := windowFiber S x 7 T r
  let L := x / 7
  have hmaps : (R : Set (ZMod x)).MapsTo (ZMod.cast : ZMod x → ZMod 7)
      ({0, r} : Finset (ZMod 7)) := by
    intro z hz
    exact hpair ▸ Finset.mem_image_of_mem _ hz
  have hR : R.card = A.card + B.card := by
    calc
      R.card = ∑ c ∈ ({0, r} : Finset (ZMod 7)), (windowFiber S x 7 T c).card :=
        (Finset.card_eq_sum_card_fiberwise hmaps).trans
          (Finset.sum_congr rfl fun c _ => (card_windowFiber_eq_card_rowResidues_filter hxS hx h7 c).symm)
      _ = A.card + B.card := by simp [A, B, Ne.symm hr]
  have hA : A.card ≤ L := fiber_card_seven hx h7 _
  have hB : B.card ≤ L := fiber_card_seven hx h7 _
  have hD : windowHoles S x 7 T 0 + windowHoles S x 7 T r = 2 * L - R.card := by
    change L - A.card + (L - B.card) = 2 * L - R.card
    omega
  have hcap : R.card ≤ 2 * L := by omega
  have hreal : (x : ℝ) = 7 * (L : ℝ) := by
    exact_mod_cast (show x = 7 * L by dsimp [L]; omega)
  have hhole : 4 * (windowHoles S x 7 T 0 + windowHoles S x 7 T r) < L := by
    rw [hD]
    have hstrict : (L : ℝ) * 7 / 4 < R.card := by linarith
    have hdiff : ((2 * L - R.card : ℕ) : ℝ) = 2 * (L : ℝ) - R.card := by
      rw [Nat.cast_sub hcap, Nat.cast_mul, Nat.cast_ofNat]
    exact_mod_cast (show (4 : ℝ) * ((2 * L - R.card : ℕ) : ℝ) < L by rw [hdiff]; linarith)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega

private theorem small_word_mem {G : Type} [AddCommMonoid G] [DecidableEq G]
    {C : Finset G} {r : G} (h0 : 0 ∈ C) (hr : r ∈ C) {h k : ℕ} (hk : k ≤ h) :
    k • r ∈ h • C := by
  induction h generalizing k with
  | zero =>
    have hk₀ : k = 0 := by omega
    simp [hk₀]
  | succ h ih =>
    rw [succ_nsmul]
    cases k with
    | zero => exact Finset.mem_add.mpr ⟨0, by simpa using ih (k := 0) (Nat.zero_le h),
        0, h0, by simp⟩
    | succ k =>
      rw [succ_nsmul]
      exact Finset.add_mem_add (ih (by omega)) hr

/-- A fixed order-seven quotient with two labels and more than a quarter of its
period occupied forces the actual prefix through s below the order-seven ramp. -/
theorem orderSeven_exception {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} {T : ℕ → ℕ} {h : ℕ} {C : Finset (ZMod 7)}
    (hP : StandingProfile U S P a) (hmin : ∀ᶠ n in U, 0 < leastPositive (S n))
    (ha : 0 < a) (hlo : 5 / 24 ≤ s) (hhi : s ≤ 37 / 150) (ht : 0 ≤ t)
    (hh : 4 ≤ h) (hbudget : (h : ℝ) * t ≤ 1 + a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hzero : (0 : ZMod 7) ∈ C) (hcard : C.card = 2)
    (hraw : ∀ᶠ n : ℕ in U,
      7 ∣ leastPositive (S n) ∧
      ((rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 7)) = C ∧
      (n : ZMod 7) ∉ h • C ∧
      ((leastPositive (S n) : ℝ) / 4 < (rowResidues (S n) (leastPositive (S n)) (T n)).card)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  classical
  obtain ⟨u, v, huv, hC⟩ := Finset.card_eq_two.mp hcard
  have hz : (0 : ZMod 7) = u ∨ (0 : ZMod 7) = v := by simpa [hC] using hzero
  obtain ⟨r, hr, hpair⟩ : ∃ r : ZMod 7, r ≠ 0 ∧ C = {0, r} := by
    rcases hz with rfl | rfl
    · exact ⟨v, Ne.symm huv, hC⟩
    · exact ⟨u, huv, hC.trans (by rw [Finset.pair_comm])⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U 7
  obtain ⟨k, hk₁, hkr⟩ := label_index hr b
  have hk₀ : 5 ≤ k := by
    by_contra! hk
    obtain ⟨n, hnr, hb'⟩ := (hraw.and hb).exists
    apply hnr.2.2.1
    rw [hb', ← hkr, ← nsmul_eq_mul]
    exact small_word_mem hzero (by simp [hpair]) (by omega)
  have hCases : k = 5 ∨ k = 6 := by omega
  have hperiod := leastPositive_actualPeriod hP ha
  have hcenter : 2 * t - 3 * a / 2 ≤ 1 / 2 := by
    have hh' : (4 : ℝ) ≤ h := by exact_mod_cast hh
    have hmul := mul_le_mul_of_nonneg_right hh' ht
    linarith
  have htail {u v : ZMod 7} (hu : u ∈ ({0, r} : Finset (ZMod 7)))
      (hv : v ∈ ({0, r} : Finset (ZMod 7))) : LabelTail U S 7 (u + v) (1 / 2) := by
    have hh' := windowFiberPair_tail_of_fewHoles hP.le_atTop (by decide : 0 < 7)
      hperiod hT hT (u := t) (v := t) (a := u) (b := v) (by
        filter_upwards [hraw, hmin, hperiod.mem] with n hn hminn hmem
        exact ⟨hn.1, enough_seven_fibers hmem hminn hn.1 hr (hn.2.1.trans hpair) hn.2.2.2 hu hv⟩)
    intro ε hε
    filter_upwards [hh'.2 ε hε] with n hn
    intro z hz hbound
    exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hbound)
  refine orderSeven_tailCap hP hlo hhi hr hCases (hb.mono fun n hn => hn.trans hkr.symm)
    (hraw.mono fun _ hn => hn.1) ?_
  intro q hq
  interval_cases q
  · simpa using htail (u := 0) (v := 0) (by simp) (by simp)
  · simpa using htail (u := 0) (v := r) (by simp) (by simp)
  · simpa [two_mul] using htail (u := r) (v := r) (by simp) (by simp)

end Erdos361.Row15
