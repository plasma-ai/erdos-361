module

public import Erdos361.UpperBound.Rows.Row26.TripledHeights
public import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile
import Erdos361.Exact.TenSideSmallZeroRanks
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Reverse pairing at zero minimum scale

The number of windows may grow without bound. Pair them before
taking limits. The strict excess over the reverse-pair rate supplies
a fixed quotient and a finite occupancy bound even at scale zero.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared A15 Row26

private theorem reverse_pair {S : AddSubmonoid ℕ} {x M : ℕ} {rate : ℝ}
    (hx : x ∈ S) (hx₀ : 0 < x) (hr : 0 ≤ rate)
    (hm : (x : ℝ) + rate / 2 * M < semigroupPrefixCard S M) :
    ∃ t u : ℕ, t ≤ u ∧ u ≤ M ∧ t + u ≤ M + 2 * x ∧
      rate * x < (rowResidues S x t).card + (rowResidues S x u).card := by
  let k := M / x
  have hk : k * x ≤ M := Nat.div_mul_le_self M x
  have hrem : M < k * x + x := by
    have h := Nat.lt_mul_div_succ M hx₀
    rwa [Nat.mul_succ, Nat.mul_comm x] at h
  by_contra! h
  have hp := Row2.finite_reverse (rate := rate) hx hx₀ hk (by
    intro i hi
    let j := k - 1 - i
    have hij : i * x + j * x + x = k * x := by
      rw [← Nat.add_mul, ← Nat.succ_mul, show (i + j).succ = k by dsimp [j]; omega]
    rcases le_total (i * x) (j * x) with hle | hle
    · rw [add_comm]
      exact h (M - j * x) (M - i * x) (by omega) (by omega) (by omega)
    · exact h (M - i * x) (M - j * x) (by omega) (by omega) (by omega))
  have hc : (semigroupPrefixCard S (M - k * x) : ℝ) ≤ x := by
    exact_mod_cast (semigroupPrefixCard_le_self S (M - k * x)).trans (by omega : M - k * x ≤ x)
  have hk' : ((k * x : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr hk
  linarith only [hp, hc, hm, mul_le_mul_of_nonneg_left hk' hr]

structure ZeroRampPair (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (e : ℕ) (s rate : ℝ) where
  T : ℕ → ℕ
  V : ℕ → ℕ
  target : ZMod e
  X : Finset (ZMod e)
  Y : Finset (ZMod e)
  left_zero : 0 ∈ X
  right_zero : 0 ∈ Y
  omits : target ∉ tripled X Y
  aperiodic : Aperiodic (tripled X Y)
  ranks : TripledRanks e (X + Y).card (X.card + Y.card)
  slot_excess : 48 * e < 133 * (X.card + Y.card)
  labels : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧ (n : ZMod e) = target ∧
    (rowResidues (S n) (leastPositive (S n)) (T n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = X ∧
    (rowResidues (S n) (leastPositive (S n)) (V n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Y
  budget : ∀ᶠ n : ℕ in U, T n ≤ V n ∧ 3 * (T n + V n) + 1 ≤ n + leastPositive (S n)
  bound : ∀ᶠ n : ℕ in U, V n ≤ ⌊s * n⌋₊ ∧
    T n + V n ≤ ⌊s * n⌋₊ + 2 * leastPositive (S n)
  excess : ∀ᶠ n : ℕ in U, rate * leastPositive (S n) <
    ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) +
      (rowResidues (S n) (leastPositive (S n)) (V n)).card

theorem zero_ramp_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s rate : ℝ} (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs : 0 ≤ s) (hu : s ≤ 11 / 36) (hr : 35 / 97 ≤ rate) (hm : rate / 2 * s < P s) :
    ∃ e, Nonempty (ZeroRampPair U S e s rate) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let M (n : ℕ) := ⌊s * n⌋₊
  have hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have hgap := (hP.tendsto s).sub (hP.scale.add (hM.const_mul (rate / 2)))
  have hpos : 0 < P s - (0 + rate / 2 * s) := by linarith
  have hpair : ∀ᶠ n in U, ∃ t u : ℕ, t ≤ u ∧ u ≤ M n ∧ t + u ≤ M n + 2 * x n ∧
      rate * x n < (rowResidues (S n) (x n) t).card +
        (rowResidues (S n) (x n) u).card := by
    filter_upwards [hS, hgap.eventually (lt_mem_nhds hpos),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn h hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    apply reverse_pair (rate := rate) (Row2.leastPositive_mem hn.2) hn.2 (by linarith only [hr])
    have hgt := sub_pos.mp h
    unfold prefixDensity at hgt
    rwa [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hn'] at hgt
  choose! T V hT hV hTV hfinite using fun n (h : ∃ t u : ℕ, t ≤ u ∧ u ≤ M n ∧
      t + u ≤ M n + 2 * x n ∧ rate * x n < (rowResidues (S n) (x n) t).card +
      (rowResidues (S n) (x n) u).card) => h
  have hbud : ∀ᶠ n in U, T n ≤ V n ∧ 3 * (T n + V n) + 1 ≤ n + x n := by
    filter_upwards [hpair, hP.scale.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn h hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hsmall : (x n : ℝ) < 1 / 100 * n := (div_lt_iff₀ hn').mp h
    have hsites : (M n : ℝ) ≤ 11 / 36 * n :=
      (Nat.floor_le (mul_nonneg hs hn'.le)).trans (mul_le_mul_of_nonneg_right hu hn'.le)
    have hsum : (T n : ℝ) + V n ≤ M n + 2 * (x n : ℝ) := by exact_mod_cast hTV n hn
    have hstrict : 3 * (T n + V n) < n := by
      exact_mod_cast (show 3 * ((T n : ℝ) + V n) < n by linarith)
    exact ⟨hT n hn, by omega⟩
  let good (n e : ℕ) := e < 51 ∧ ¬ e ∣ 4620 ∧
    ActualTripledQuotient (S n) n (x n) e (T n) (V n) ∧
    let X := (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)
    let Y := (rowResidues (S n) (x n) (V n)).image (ZMod.cast : ZMod (x n) → ZMod e)
    TripledRanks e (X + Y).card (X.card + Y.card) ∧ 48 * e < 133 * (X.card + Y.card)
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hS, hP.omits, hbud, hpair] with n hn hom hbu hv
    exact ten_finite_tripled_quotient hom (Row2.leastPositive_mem hn.2) hn.2 hn.1 hbu.2
      ((mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (x n))).trans_lt (hfinite n hv))
  choose! eₙ hgood using fun n (h : ∃ e, good n e) => h
  obtain ⟨e, -, hconst⟩ := boundedEventuallyConst U eₙ 50
    (hev.mono fun n h => Nat.le_of_lt_succ (hgood n h).1)
  have hgood' : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, hev] with n hc hg
    simpa only [hc] using hgood n hg
  have hQ : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (x n) e (T n) (V n) :=
    hgood'.mono fun _ hn => hn.2.2.1
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ := exists_fixed_tripled_labels hQ
  obtain ⟨n, hn, -, -, hXn, hYn⟩ := (hgood'.and hlabels).exists
  have hranks := hn.2.2.2
  dsimp only at hranks
  rw [hXn, hYn] at hranks
  exact ⟨e, ⟨T, V, b, X, Y, hX, hY, hmiss, haper, hranks.1, hranks.2, hlabels, hbud,
    hpair.mono fun n h => ⟨hV n h, hTV n h⟩, hpair.mono hfinite⟩⟩

/-- Together the projected windows omit fewer than one fiber of
their occupied classes. This supplies the unshortened tails. -/
theorem ZeroRampPair.tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {e : ℕ} {s rate : ℝ} (Q : ZeroRampPair U S e s rate)
    (hP : StandingProfile U S P 0)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hs : 0 ≤ s) (hu : s ≤ 11 / 36) (hrate : 35 / 97 ≤ rate) (he : e ∈ tripledOrders)
    (hslots : Q.X.card + Q.Y.card = (e + 1) / 3 + 1)
    {k : ℕ} (hk : 0 < k) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => Q.X + Q.Y)) :
    ProfileTail U S (1 : ZMod e) r (tailHeight e k s ((1 - 3 * s) / 5)) := by
  obtain ⟨he₀, -, -, -⟩ := tripledOrders_spec he
  have hsat : ∀ d ∈ tripledOrders, 97 * ((d + 1) / 3) ≤ 35 * d := by decide +kernel
  have hsat' : (97 : ℝ) * (((e + 1) / 3 : ℕ) : ℝ) ≤ 35 * e := by exact_mod_cast hsat e he
  have hrank : (((Q.X.card + Q.Y.card : ℕ) : ℝ) - 1) ≤ rate * (e : ℝ) := by
    rw [hslots, Nat.cast_add, Nat.cast_one]
    linarith only [hsat', mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) e)]
  have hheight : (k : ℝ) * s ≤ tailHeight e k s ((1 - 3 * s) / 5) := by
    have hf : (fiberRate e : ℝ) < 2 := by exact_mod_cast (fiberRate_bounds he).2
    unfold tailHeight
    split
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hf.le) (by linarith only [hu]))
    · linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) k),
        Nat.cast_nonneg (α := ℝ) k]
  intro ε hε
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have he' := (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  have hlim := ((hM.add (hP.scale.const_mul (2 : ℝ))).add he').const_mul (k : ℝ)
  simp only [mul_zero, add_zero] at hlim
  filter_upwards [hx, Q.labels, Q.excess, Q.bound,
    hlim.eventually (gt_mem_nhds (hheight.trans_lt (lt_add_of_pos_right _ hε))),
    hP.le_atTop (eventually_gt_atTop 0)] with n hn hlabel hv hb hbudget hn₀ z hz hz'
  rw [one_mul] at hz
  have hxS := Row2.leastPositive_mem hn
  obtain ⟨D, hD, -, hh⟩ := tripled_pair_holes (T := Q.T n) (V := Q.V n) hxS hn he₀ hlabel.1
    (by rw [hlabel.2.2.1, hlabel.2.2.2]) hrank hv
  rw [hlabel.2.2.1, hlabel.2.2.2] at hh
  have hholes (α : ZMod e) (hα : α ∈ Q.X) (β : ZMod e) (hβ : β ∈ Q.Y) :=
    (hh α hα β hβ).trans_lt hD
  apply repeated_core_tail hxS he₀ hlabel.1 hk hholes hr z hz
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  rw [← mul_div_assoc, ← add_div, ← add_div, ← mul_div_assoc] at hbudget
  have h := ((div_lt_iff₀ hn').mp hbudget).le.trans hz'
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb.2 e)).trans (by exact_mod_cast h)

theorem ZeroRampPair.orderEight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s rate : ℝ} (Q : ZeroRampPair U S 8 s rate)
    (hP : StandingProfile U S P 0) (hs : 0 ≤ s) (hr : 35 / 97 ≤ rate) :
    ∃ u, u ≤ s ∧ Nonempty (Row20.ActualOrderEightPair U S u) := by
  have hb : ∀ᶠ n in U, 0 ≤ (Q.V n : ℝ) / n ∧ (Q.V n : ℝ) / n ≤ s := by
    filter_upwards [Q.bound, hP.le_atTop (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by positivity, (div_le_iff₀ hn').mpr
      ((Nat.cast_le.mpr h.1).trans (Nat.floor_le (by positivity)))⟩
  obtain ⟨u, -, hu, hv⟩ := boundedTendsto U _ 0 s hb
  let R : Row20.ActualOrderEightPair U S u :=
    ⟨Q.T, Q.V, Q.target, Q.X, Q.Y, Q.left_zero, Q.right_zero, Q.omits, Q.aperiodic,
      by have := Q.slot_excess; omega, hv, Q.labels, Q.budget,
      Q.excess.mono fun _ h => (mul_le_mul_of_nonneg_right
        (by linarith only [hr] : (179 / 500 : ℝ) ≤ rate) (Nat.cast_nonneg _)).trans_lt h⟩
  exact ⟨u, hu, ⟨R⟩⟩

abbrev ThirteenZeroPair (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (e : ℕ) :=
  ZeroRampPair U S e (11 / 36) (48 / 133)

theorem thirteen_zero_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) (hm : P (11 / 36) = 1 / 18) :
    ∃ e, Nonempty (ThirteenZeroPair U S e) := by
  exact zero_ramp_pair (s := 11 / 36) (rate := 48 / 133) hP hS (by norm_num) le_rfl
    (by norm_num) (by linarith only [hm])

theorem ThirteenZeroPair.tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {e : ℕ} (Q : ThirteenZeroPair U S e) (hP : StandingProfile U S P 0)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (he : e ∈ tripledOrders)
    (hslots : Q.X.card + Q.Y.card = (e + 1) / 3 + 1)
    {k : ℕ} (hk : 0 < k) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => Q.X + Q.Y)) :
    ProfileTail U S (1 : ZMod e) r (tailHeight e k (11 / 36) ((1 - 3 * (11 / 36)) / 5)) := by
  exact ZeroRampPair.tail Q hP hx (by norm_num) le_rfl (by norm_num) he hslots hk hr

end Erdos361.Reciprocal
