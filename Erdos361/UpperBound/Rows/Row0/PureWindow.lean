module

public import Erdos361.UpperBound.Rows.Row0.GapVacancies
import Erdos361.UpperBound.Rows.Row0.PairForced
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0Ranges.CellRows
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row25.HighWords
import Erdos361.UpperBound.Rows.Row3.PurePower
import Mathlib.Tactic.Linarith

/-! # Pure-window bounds in the actual quotient -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- The rank, width and forced-word estimates for a pure window. The predicate
`ray` records the orders for which the zero fiber is at most half full. -/
structure PureWindowBounds (a t z : ℝ) (h e r : ℕ) (ray : ℕ → Prop) (least : ℝ := a) : Prop where
  order_pos : 0 < e
  order_omits : ¬ e ∣ 60060
  rank_pos : 1 ≤ r
  rank_le : h * (r - 1) + 2 ≤ e
  rank_even : Even h → h * (r - 1) + 2 + (2 - e % 2) ≤ e
  rank_nine : e = 9 → 6 ≤ h → r ≤ 1
  packing : (e : ℝ) * z ≤ (r : ℝ) * min a (t - least)
  low_six : (e = 8 ∨ e = 9) → 1 < r → 2 * ((r : ℝ) * a - e * z) < a →
    1 ≤ 6 * (t - a + ((r : ℝ) * a - e * z))
  half_zero : ray e → a / 2 ≤ (r : ℝ) * a - (e : ℝ) * z
  paired : e < r + h * (r - 1) → (r : ℝ) * a - e * z < a →
    1 ≤ ((h : ℝ) + 1) * (t - a) + h * ((r : ℝ) * a - e * z)
  forced : ∀ k l : ℕ, 1 ≤ k → k ≤ h → 1 ≤ l → l ≤ h →
    e < 2 + (k + l) * (r - 1) → 2 * ((r : ℝ) * a - (e : ℝ) * z) < a →
    1 ≤ (k + l : ℕ) * (t - a + ((r : ℝ) * a - (e : ℝ) * z))
  forced_zero : ray e → ∀ k l : ℕ, 1 ≤ k → k ≤ h → 1 ≤ l → l ≤ h →
    e < 2 + (k + l) * (r - 1) → (r : ℝ) * a - (e : ℝ) * z < a →
    1 ≤ (k + l : ℕ) * (t - a + ((r : ℝ) * a - (e : ℝ) * z) - a / 2)

/-- A window above its large-order bound has a fixed quotient. Its clipped width packs,
and two partial sumsets force the same target word in the plain and charged estimates. -/
theorem exists_pure_window_bounds_of_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t Y : ℝ} {x : ℕ → ℕ} {h : ℕ} {ray : ℕ → Prop}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n) (ha : 0 < a)
    (hy : IsActualPeriod U S x Y) (ht₀ : a ≤ t) (ht : Y ≤ t) (hh : 1 ≤ h) (hbudget : h * t ≤ 1 + Y)
    (hlarge : Y / h < windowMass P Y t)
    (hhalf : ∀ (e : ℕ) [NeZero e] (T : ℕ → ℕ) (b : ZMod e) (B : Finset (ZMod e)),
      0 < e → ray e → e < h * B.card → h * B.card + 2 ≤ e + h → 0 ∈ B → b ∉ h • B →
      (∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1)) →
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) →
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U
        (𝓝 (windowMass P Y t)) →
      (∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B) →
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
      ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e) :
    ∃ e r : ℕ, PureWindowBounds Y t (windowMass P Y t) h e r ray a := by
  classical
  have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨e, T, b, w, B, he, homit, hstrict, hrank, hodd, heven, h0, hw, hmiss, hgrow, hT, hz, hfix⟩ :=
    Row3.exists_powerIndex (β := 1 / (h : ℝ)) hP hy hdiv hh
      (by rw [one_div, mul_inv_cancel₀ hhR]) (ha.le.trans ht₀) hbudget
      (by simpa only [one_div_mul_eq_div] using hlarge)
  let _ : NeZero e := ⟨he.ne'⟩
  have hr : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hmul (j : ℕ) : j * (B.card - 1) + j = j * B.card := by
    simpa only [Nat.mul_add, Nat.mul_one] using congrArg (j * ·) (Nat.sub_add_cancel hr)
  have hmiss' : b ∉ B := fun hb => hmiss (by
    simpa using Row3.natCast_mul_mem_nsmul h0 hb (i := 1) hh)
  have hfix' := hfix.mono fun _ hn =>
    And.intro hn.2.1 (And.intro hn.2.2.1 (And.intro hn.2.2.2.1 hn.2.2.2.2.1))
  have hb := hfix.mono fun _ hn => hn.1
  have hdvd := hfix.mono fun _ hn => hn.2.2.2.1
  have hmass : (e : ℝ) * windowMass P Y t ≤ B.card * min Y (t - a) := by
    simpa only [mul_comm (e : ℝ)] using Row25.high_window_le_of_support hP ha.le
      hy.pos.le ht₀ hT (hfix'.mono fun _ hn => hn.2.2)
  have hplain := forced_cost_of_reserve hP hy he hT ht hz hfix' hb h0 hmiss'
    (v := fun _ => 0) (fee := 0) (by simp)
    (Eventually.of_forall fun _ => by positivity)
  have hsize : e < h * B.card := by
    rw [← div_eq_mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < h)] at hstrict
    rw [mul_comm] at hstrict
    exact_mod_cast hstrict
  have hcharged (ho : ray e) := forced_cost_of_reserve hP hy he hT ht hz hfix' hb h0 hmiss'
    (v := fun n => (x n : ℝ) / 2) (fee := Y / 2)
    (by
      convert hy.tendsto.div_const 2 using 1
      ext n
      ring)
    ((hdvd.and (hhalf e T b B he ho hsize hrank h0 hmiss hgrow hT hz hfix' hb)).mono
      fun _ hn => half_period_le_zero_holes hn.1 hn.2)
  have hit (k l : ℕ) (hk : 1 ≤ k) (hkh : k ≤ h) (hl : 1 ≤ l) (hlh : l ≤ h)
      (hs : e < 2 + (k + l) * (B.card - 1)) : b ∈ (k + l) • B := by
    apply mem_add_power_of_growth (hgrow _ hkh hk) (hgrow _ hlh hl)
    have hm := hmul (k + l)
    rw [Nat.add_mul k l B.card] at hm
    omega
  refine ⟨e, B.card, he, homit, hr, ?_, ?_, ?_, hmass, ?_, fun ho => (hcharged ho).1, ?_, ?_, ?_⟩
  · have := hmul h
    omega
  · intro hev
    rcases Nat.mod_two_eq_zero_or_one e with hpar | hpar
    · have := heven hev hpar
      have := hmul h
      omega
    · have := hodd hev hpar
      have := hmul h
      omega
  · rintro rfl hh₆
    obtain ⟨n, hn, hnD⟩ := (hb.and hdiv).exists
    have hne : b ≠ 0 := fun h => hmiss' (by simpa [h] using h0)
    have hnd : ¬ 9 ∣ n := fun hd => hne (hn.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
    have htarg := Row0Ranges.nine_target hnD hnd
    rw [hn] at htarg
    exact Row0Ranges.card_le_one_of_nine h0 hh₆ htarg hmiss
  · intro he₈₉ hcard hholes
    have hb₀ : b ≠ 0 := fun h => hmiss' (by simpa [h] using h0)
    obtain ⟨n, hn, hnD⟩ := (hb.and hdiv).exists
    have hD : Nat.gcd 4620 e ∣ b.val := by
      rw [← hn, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr
        ((Nat.gcd_dvd_left _ _).trans ((by decide : 4620 ∣ 60060).trans hnD))
    have hhit : b ∈ 6 • B := by
      by_contra hm
      have hc := Row25.high_short_rank (h := 6) (k := 0) hb₀ hD h0 (Finset.Subset.refl _)
        (by simpa using hm) he₈₉ (by decide)
      omega
    simpa using hplain.2 (show 0 < 6 by decide) hhit (by linarith)
  · exact forced_pair_cost_of_growth hP hy he hh hT hz hfix' hb hw
      (hfix.mono fun _ hn => hn.2.2.2.2.2) (hgrow h le_rfl hh)
  · intro k l hk hkh hl hlh hs hD
    have hx := hplain.2 (show 0 < k + l by omega) (hit k l hk hkh hl hlh hs) (by linarith)
    simpa using hx
  · intro ho k l hk hkh hl hlh hs hD
    exact (hcharged ho).2 (by omega) (hit k l hk hkh hl hlh hs) (by linarith)

/-- A forbidden zero tail gives the half-fiber bound for every charged order. -/
theorem exists_pure_window_bounds_of_period {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t Y : ℝ} {x : ℕ → ℕ} {h : ℕ} {ray : ℕ → Prop}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n) (ha : 0 < a)
    (hy : IsActualPeriod U S x Y) (ht₀ : a ≤ t) (ht : Y ≤ t) (hh : 1 ≤ h) (hbudget : h * t ≤ 1 + Y)
    (hlarge : Y / h < windowMass P Y t)
    (hno : ∀ {e : ℕ}, 0 < e → ray e → (∀ᶠ n in U, e ∣ x n) →
      ¬ LabelTail U S e 0 (2 * t - Y)) :
    ∃ e r : ℕ, PureWindowBounds Y t (windowMass P Y t) h e r ray a := by
  apply exists_pure_window_bounds_of_half hP hdiv ha hy ht₀ ht hh hbudget hlarge
  intro e _ T b B he ho _ _ _ _ _ hT _ hfix _
  have hdvd := hfix.mono fun _ hn => hn.2.2.1
  exact eventually_zeroFiber_le_half_of_noTail hP.le_atTop he hy hT hdvd le_rfl
    (hno he ho hdvd)

/-- The minimum period gives the single-window estimates. -/
theorem exists_pure_window_bounds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {h : ℕ} {ray : ℕ → Prop}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n) (ha : 0 < a)
    (ht : a ≤ t) (hh : 1 ≤ h) (hbudget : h * t ≤ 1 + a)
    (hlarge : a / h < windowMass P a t)
    (hno : ∀ {e : ℕ}, 0 < e → ray e → (∀ᶠ n in U, e ∣ leastPositive (S n)) →
      ¬ LabelTail U S e 0 (2 * t - a)) :
    ∃ e r : ℕ, PureWindowBounds a t (windowMass P a t) h e r ray :=
  exists_pure_window_bounds_of_period hP hdiv ha (leastPositive_actualPeriod hP ha) ht ht hh
    hbudget hlarge hno

end Erdos361.Row0
