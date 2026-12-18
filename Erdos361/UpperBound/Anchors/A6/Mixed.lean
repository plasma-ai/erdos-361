module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row18.TerminalGap
import Erdos361.UpperBound.Rows.Row18.ThreeWindows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Anchor A6: the short donor at large minima

On multiples of 420 with `3a < s ≤ 4a`, suppose `P(s) > B`. Write `z₀, z₁` for the windows of
length `a` through `s` and `s - a`, `p = P(s - 2a)`, `W = s - 3a`, `D = 4s - 1 - 6a` and
`R = 2B - 3a/2`. Then `V = 2z₀ + p ≤ a` and `U = z₀ + 2z₁ ≤ a`, so `3p ≥ 4P(s) - 3a > 4B - 3a`.

- The mixed triple `(s, s, s - 2a)` gives `V ≤ a`, since `5s - 1 - 10a ≤ 0`.
- If `U = a + δ` with `δ > 0`, the triple `(s, s - a, s - a)` saturates with order `e ≥ 8`, a
  repeated middle support `M ⊆ Γ₀` with `3|M| ≤ e + 1`, holes `a/e - δ` in all and purity
  height `H = 1 - 3s + 4a + eδ`. If `M = {0}`, then `U ≤ a/2 + 2a/e < a`. Otherwise a nonzero
  middle label has at least `a - (s - a - H)₊` of holes (in units of `n/e`) in each middle
  slot, so `H < s - 3a/2`.
- `V + 2U = 4P(s) - 3p` gives `3p + 2δ > 4B - 3a`. If `H < s - 2a`, purity packs the donor
  into the middle labels: `e p ≤ W + (e - 2)(D - eδ)/3`, which contradicts this when
  `W/8 + D/4 ≤ 4B/3 - a`. If `H ≥ s - 2a`, then `e p ≤ W`, and `P(s) ≤ 3a/4 + δ/2 + 3p/4`
  gives `eδ > 8R - 3W/2`, so `H ≥ s - 3a/2` under the last gate. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A6

open Shared

/-- **The donor floor at large minima.** On multiples of 420 with `3a < s ≤ 4a` and the budget
and packing gates below, a standing profile with `P(s) > B` has `2z₀ + p ≤ a` and
`z₀ + 2z₁ ≤ a`, where `z₀ = P(s) - P(s - a)`, `z₁ = P(s - a) - P(s - 2a)` and `p = P(s - 2a)`. -/
theorem donorFloor_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s B : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (h3a : 3 * a < s)
    (hs4 : s ≤ 4 * a) (h2s : 2 * s ≤ 1 + a) (hbud : 3 * s - 2 * a ≤ 1 + a)
    (hV : 5 * s - 1 ≤ 10 * a) (hD : (s - 3 * a) / 8 + (4 * s - 1 - 6 * a) / 4 ≤ 4 * B / 3 - a)
    (hR : 3 * a ≤ 4 * B)
    (hH : s - 3 * a / 2 ≤ 1 - 3 * s + 4 * a + 8 * (2 * B - 3 * a / 2) - 3 * (s - 3 * a) / 2)
    (hm : B < P s) :
    2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a ∧
      (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ a := by
  classical
  have ha : 0 < a := by linarith
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  have h3 : P (s - 2 * a - a) = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ (by linarith)
  -- `V ≤ a` by the mixed triple `(s, s, s - 2a)`.
  have hVa := Row18.mixedTriple_le_of_short (k := 2) hP
    (h420.mono fun n hn => (by norm_num : 210 ∣ 420).trans hn) ha (t := s)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hVa
  rw [max_eq_left (show 5 * s - 1 - 3 * (2 * a) - 4 * a ≤ 0 by linarith), zero_div,
    add_zero] at hVa
  simp only [windowMass, h3, sub_zero] at hVa
  refine ⟨by linarith, ?_⟩
  -- `z₀ ≤ a/2` by the two-slot bound.
  have hz₀ := twoSlots U S P a _ a hP hx s s (by linarith) (by linarith) (by linarith)
  simp only [windowMass] at hz₀
  -- Suppose `U > a`, and saturate the triple `(s, s - a, s - a)`.
  by_contra! hU
  set δ := (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a with hδdef
  have hδ : 0 < δ := by linarith
  set tv : Fin 3 → ℝ := ![s, s - a, s - a] with htv
  have ht0 : tv 0 = s := rfl
  have ht1 : tv 1 = s - a := rfl
  have ht2 : tv 2 = s - a := rfl
  have htvsum : ∑ i, tv i = 3 * s - 2 * a := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    ring
  obtain ⟨T, hTle, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 3 tv
    hP.toIsProfile hx (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp [htv] <;> linarith) (by rw [htvsum]; linarith)
  have hsum : ∑ i, windowMass P a (tv i) = a + δ := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    simp only [δ, windowMass, show s - a - a = s - 2 * a by ring]
    ring
  obtain ⟨e, b, A, θ, he, heδ, hθ, hev, ⟨-, he8⟩, ⟨hA0, hcardA, -, hnest⟩, ⟨hholes, hZA⟩, -,
    hpure⟩ := saturatedTriple U S P a y a δ tv T hP h420 hx hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have he8' : (8 : ℝ) ≤ e := by exact_mod_cast he8
  have heδ0 : 0 < (e : ℝ) * δ := mul_pos he' hδ
  rw [htvsum] at hpure
  set η := 1 - (3 * s - 2 * a) + 2 * a + e * δ with hηdef
  -- The middle supports agree and have rank `q` with `3q ≤ e + 1`.
  have hA12 : A 1 = A 2 := (hnest 1 2 (by rw [ht1, ht2])).antisymm (hnest 2 1 (by rw [ht1, ht2]))
  have hA10 : A 1 ⊆ A 0 := hnest 1 0 (by rw [ht0, ht1]; linarith)
  have hq3 : 3 * ((A 1).card : ℝ) ≤ e + 1 := by
    have := Finset.card_le_card hA10
    rw [Fin.sum_univ_three, ← hA12] at hcardA
    exact_mod_cast (by omega : 3 * (A 1).card ≤ e + 1)
  -- The middle support has a nonzero label, since otherwise `U ≤ a/2 + 2a/e < a`.
  obtain ⟨α, hα, hα0⟩ : ∃ α ∈ A 1, α ≠ 0 := by
    by_contra! hzero
    have hA1 : (A 1).card = 1 :=
      Finset.card_eq_one.mpr ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨hA0 1, hzero⟩⟩
    have hz₁ := hZA 1
    rw [ht1, hA1, Nat.cast_one, one_mul] at hz₁
    simp only [windowMass, show s - a - a = s - 2 * a by ring] at hz₁
    have : a / e ≤ a / 8 := div_le_div_of_nonneg_left ha.le (by norm_num) he8'
    linarith
  -- That label leaves more than half a period of holes in each middle slot, so `η < s - 3a/2`.
  have hcount : ∀ᶠ n in U, 2 * (y n : ℝ) ≤
      e * (∑ i, ∑ β ∈ A i, (windowHoles (S n) (y n) e (T i n) β : ℝ)) +
        2 * (max 0 ((s - a - η) * n + θ n) + e) := by
    filter_upwards [hev, hpure] with n hn hpn
    obtain ⟨hey, -, -, -⟩ := hn
    have hfib (i : Fin 3) (hi : tv i = s - a) (hαi : α ∈ A i) :
        (y n : ℝ) ≤ e * (windowHoles (S n) (y n) e (T i n) α : ℝ) +
          (max 0 ((s - a - η) * n + θ n) + e) := by
      have hTi : (T i n : ℝ) ≤ (s - a) * n := hi ▸ hTle i n
      have hcard := card_mul_le_of_same_label he (windowFiber (S n) (y n) e (T i n) α) α
        (lo := ⌈η * n - θ n⌉₊) (hi := T i n) fun z hz => by
          obtain ⟨hzW, hzα, hzS⟩ := Finset.mem_filter.mp hz
          have hzT := (mem_lastWindow.mp hzW).1
          have hzn : z ≤ n := by
            have h₁ := mul_le_mul_of_nonneg_right (show s - a ≤ 1 by linarith)
              (Nat.cast_nonneg (α := ℝ) n)
            have : (z : ℝ) ≤ n := (Nat.cast_le.mpr hzT).trans (by linarith)
            exact_mod_cast this
          exact ⟨Nat.ceil_le.mpr (hpn z hzS hzn (hzα ▸ hα0)).le, hzT, hzα⟩
      have hreal : (e : ℝ) * (windowFiber (S n) (y n) e (T i n) α).card ≤
          max 0 ((s - a - η) * n + θ n) + e := by
        have h₁ : ((e * (windowFiber (S n) (y n) e (T i n) α).card : ℕ) : ℝ) ≤
            ((T i n - ⌈η * n - θ n⌉₊ : ℕ) : ℝ) + e := by exact_mod_cast hcard
        push_cast at h₁
        have h₂ := natSub_ceil_le (T i n) (η * n - θ n)
        have h₃ : max 0 ((T i n : ℝ) - (η * n - θ n)) ≤ max 0 ((s - a - η) * n + θ n) :=
          max_le_max le_rfl (by linarith)
        linarith
      have hF := card_windowFiber_le_div (S := S n) he hey (T i n) α
      have hyφ : (y n : ℝ) = e * ((y n / e : ℕ) : ℝ) := by
        rw [Nat.cast_div hey he'.ne']
        field_simp
      unfold windowHoles
      rw [Nat.cast_sub hF]
      linarith
    have h₁ := hfib 1 ht1 hα
    have h₂ := hfib 2 ht2 (hA12 ▸ hα)
    have hs₀ : (0 : ℝ) ≤ ∑ β ∈ A 0, (windowHoles (S n) (y n) e (T 0 n) β : ℝ) := by positivity
    have hs₁ := Finset.single_le_sum (f := fun β => (windowHoles (S n) (y n) e (T 1 n) β : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hα
    have hs₂ := Finset.single_le_sum (f := fun β => (windowHoles (S n) (y n) e (T 2 n) β : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (hA12 ▸ hα)
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs₀ hs₁) hs₂) he'.le
    rw [Fin.sum_univ_three]
    linarith
  have hMlim : Tendsto (fun n => 2 * (max 0 ((s - a - η) * n + θ n) + e) / n) U
      (𝓝 (2 * (max 0 (s - a - η + 0) + 0))) := by
    have h₁ : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
    refine ((((tendsto_const_nhds (x := (0 : ℝ))).max
      (tendsto_const_nhds.add hθ)).add h₁).const_mul 2).congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mul_div_assoc, add_div, ← max_div_div_right hn'.le, zero_div, add_div,
      mul_div_cancel_right₀ _ hn'.ne']
  have hlim := le_of_tendsto_of_tendsto (hx.tendsto.const_mul 2)
    ((hholes.const_mul (e : ℝ)).add hMlim) (by
      filter_upwards [hcount, hl (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have := div_le_div_of_nonneg_right hn hn'.le
      convert this using 1 <;> ring)
  have he0 : (e : ℝ) ≠ 0 := he'.ne'
  have hea : (e : ℝ) * (a / e - δ) = a - e * δ := by field_simp
  rw [hea, add_zero, add_zero] at hlim
  have hηlt : η < s - 3 * a / 2 := by
    rcases max_cases 0 (s - a - η) with ⟨hmx, -⟩ | ⟨hmx, -⟩ <;> rw [hmx] at hlim <;> linarith
  -- `V + 2U = 4P(s) - 3p` gives `4B - 3a < 2δ + 3p`.
  have hB : 4 * B - 3 * a < 2 * δ + 3 * P (s - 2 * a) := by linarith
  -- Every label of the prefix through `s - 2a` is in the middle support.
  have hT1 := hTlim 1
  rw [ht1] at hT1
  have hs2 : 0 ≤ s - 2 * a := by linarith
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊(s - 2 * a) * n⌋₊ → (z : ZMod e) ∈ A 1 := by
    filter_upwards [hev, hT1.eventually (lt_mem_nhds (show s - 2 * a < s - a by linarith)),
      hl (eventually_gt_atTop 0)] with n hn hTn hn0
    obtain ⟨hey, -, hrow, -⟩ := hn
    intro z hz hzτ
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hzT : z ≤ T 1 n := by
      have h₁ : (z : ℝ) ≤ (s - 2 * a) * n :=
        (Nat.cast_le.mpr hzτ).trans (Nat.floor_le (mul_nonneg hs2 hn'.le))
      have h₂ : (s - 2 * a) * n < T 1 n := by rwa [lt_div_iff₀ hn'] at hTn
      exact_mod_cast (h₁.trans h₂.le)
    rw [← hrow 1, ← ZMod.cast_natCast hey z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  have hF := Row18.mul_profile_le_of_pure hP hs2 (by linarith) (hA0 1) hθ hlab hpure
  rw [max_eq_right (show (0 : ℝ) ≤ s - 2 * a - a by linarith)] at hF
  have hδB := mul_lt_mul_of_pos_left hB he'
  rcases max_cases 0 (s - 2 * a - η) with ⟨hmx, -⟩ | ⟨hmx, hg⟩
  · -- The donor is zero only: `e p ≤ W`, and `P(s) ≤ 3a/4 + δ/2 + 3p/4` lifts `η`.
    rw [hmx, mul_zero, add_zero] at hF
    have h₁ := mul_le_mul_of_nonneg_right he8' (show (0 : ℝ) ≤ 4 * B - 3 * a by linarith)
    linarith
  · -- The donor packs into the middle labels above `η`.
    rw [hmx] at hF
    have h₁ := mul_le_mul_of_nonneg_right (show ((A 1).card : ℝ) - 1 ≤ (e - 2) / 3 by linarith)
      hg.le
    have h₂ := mul_le_mul_of_nonneg_right he8' heδ0.le
    have h₃ := mul_le_mul_of_nonneg_right he8'
      (show (0 : ℝ) ≤ 4 * B - 3 * a - (4 * s - 1 - 6 * a) by linarith)
    linarith

/-- **The donor floor at ten twenty-thirds.** On multiples of 420 with `5/42 ≤ a ≤ 17/133`, if
`P(10/23) > 3/28`, then `P(10/23 - 2a) > 1/7 - a`. -/
theorem lt_donor_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 5 / 42 ≤ a)
    (ha' : a ≤ 17 / 133) (hm : 3 / 28 < P (10 / 23)) : 1 / 7 - a < P (10 / 23 - 2 * a) := by
  obtain ⟨hV, hU⟩ := donorFloor_large hP h420 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hm
  linarith

end Erdos361.A6
