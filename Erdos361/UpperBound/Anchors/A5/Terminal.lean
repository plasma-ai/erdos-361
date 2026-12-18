module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Anchor A5 at the terminal scales: the shell

Put `t = (1 + 2a)/3`, `W = (1 - 7a)/3`, `ℓ = s - t`, `r = s - (1 - a)/2`, the donor mass
`p = P(a + W)` and the vacancy `L = ℓ - P(s) + P(t)` of the shell `[t, s]`. The entry bound
gives `L < p` under excess. From `19/140` the reflection centre `(1 - a)/2 = t + W/2` gives
`L ≥ W/2`, so the donor has Lev type `(1,1)` and its sevenfold block straddles the target. Two
helpers serve the lower scales: a sequence of the filled class inside a block is a member, and
an even block whose reflection covers a shell vacates its even sites. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A5

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The shell.** Excess at `s = 37/84` makes the donor mass `p = P(a + W)` exceed the shell
vacancy `L = (s - t) - P(s) + P(t)`. -/
theorem shell_lt (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha₁ : 1 / 9 ≤ a)
    (ha₂ : a ≤ 1 / 4) (hm : 3 / 28 < P (37 / 84)) :
    37 / 84 - (1 + 2 * a) / 3 - P (37 / 84) + P ((1 + 2 * a) / 3) <
      P (a + (1 - 7 * a) / 3) := by
  have hentry := entry hP h420 ha₁ ha₂
  rw [show (1 - 4 * a) / 3 = a + (1 - 7 * a) / 3 by ring] at hentry
  linarith

/-- **The centred shell.** On `19/140 ≤ a ≤ 1/7`, `P(37/84) ≤ 3/28`. -/
theorem profile_le_centered (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 19 / 140 ≤ a) (ha₂ : a ≤ 1 / 7) : P (37 / 84) ≤ 3 / 28 := by
  by_contra! hm
  have hL := shell_lt hP h420 (by linarith) (by linarith) hm
  have hrefl := reflectedShell_minimum hP (by linarith) 1 (t := (1 + 2 * a) / 3) (s := 37 / 84)
    (by linarith) (by linarith)
  push_cast at hrefl
  rw [max_eq_right (by linarith)] at hrefl
  set p := P (a + (1 - 7 * a) / 3) with hpdef
  obtain ⟨w, d, j, ρ, -, hwt, hd, hj, hlo, -, -, hblock⟩ :=
    shortDonor_levBlock hP (t := a + (1 - 7 * a) / 3) (by linarith) (by linarith)
  -- The span is at most `W < 2p`, so `d = j = 1`.
  have hdj : d * j < 2 := by
    by_contra! h
    have h' : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ p by linarith)]
  obtain rfl : d = 1 := by have := Nat.le_mul_of_pos_right d hj; omega
  obtain rfl : j = 1 := by have := Nat.le_mul_of_pos_left j hd; omega
  obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod 1) = (7 : ℕ) * ρ :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  push_cast at hlo
  rcases one_le_or_le_one_of_block hP hres hA hZ hfill with h | h <;> push_cast at h <;> linarith

/-- A sequence of the filled class strictly inside a block is eventually a member. -/
theorem mem_of_block (hl : (U : Filter ℕ) ≤ atTop) {d : ℕ} {c : ZMod d} {A Z : ℕ → ℝ}
    {y : ℕ → ℕ} {α ζ Y : ℝ} (hA : Tendsto (fun n => A n / n) U (𝓝 α))
    (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ)) (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y))
    (hαY : α < Y) (hYζ : Y < ζ)
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = c → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    (hc : ∀ᶠ n in U, (y n : ZMod d) = c) : ∀ᶠ n in U, y n ∈ S n := by
  filter_upwards [hfill, hc, hA.eventually_lt hy hαY, hy.eventually_lt hZ hYζ,
    hl (eventually_gt_atTop 0)] with n hf hcn h₁ h₂ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_div_iff_of_pos_right hn'] at h₁ h₂
  exact hf _ hcn h₁.le h₂.le

/-- **Half-vacant shells.** On even targets, if every even site between `A n` and `Z n` is a
member, with `A n / n → α < 1 - s` and `Z n / n → ζ > 1 - t`, then the even sites of `(t, s]`
are vacant: `2 (P(s) - P(t)) ≤ s - t`. -/
theorem halfVacant (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n) {A Z : ℕ → ℝ}
    {α ζ t s : ℝ} (hA : Tendsto (fun n => A n / n) U (𝓝 α))
    (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = 0 → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) (hα : α < 1 - s) (hζ : 1 - t < ζ) :
    2 * (P s - P t) ≤ s - t := by
  classical
  have hl := hP.le_atTop
  have hfloor (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun n : ℕ => (⌊r * n⌋₊ : ℝ) / n) U (𝓝 r) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hr))
  have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hmass := (tendsto_const_nhds (x := (2 : ℝ))).mul ((hP.tendsto s).sub (hP.tendsto t))
  have hsites := ((hfloor s (ht.trans hts)).sub (hfloor t ht)).add h1n
  have hle : 2 * (P s - P t) ≤ s - t + 0 := by
    refine le_of_tendsto_of_tendsto hmass hsites ?_
    filter_upwards [hl (eventually_gt_atTop 0), hev, hfill, hP.omits,
      hA.eventually (gt_mem_nhds hα), hZ.eventually (lt_mem_nhds hζ)] with n hn he hf ho hAn hZn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hnr] at hAn
    rw [lt_div_iff₀ hnr] at hZn
    have hE : (⌊s * n⌋₊ : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (ht.trans hts) hnr.le)
    have hT : t * n < ⌊t * n⌋₊ + 1 := Nat.lt_floor_add_one _
    have hEn : ⌊s * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
    have hTE : ⌊t * n⌋₊ ≤ ⌊s * n⌋₊ := Nat.floor_le_floor (by nlinarith)
    let F := (Finset.Ioc ⌊t * n⌋₊ ⌊s * n⌋₊).filter (· ∈ S n)
    have hF {z : ℕ} (hz : z ∈ F) : ⌊t * n⌋₊ < z ∧ z ≤ ⌊s * n⌋₊ ∧ z ∈ S n := by
      simpa only [F, Finset.mem_filter, Finset.mem_Ioc, and_assoc] using hz
    have hodd {z : ℕ} (hz : z ∈ F) : z % 2 = 1 := by
      obtain ⟨hzT, hzE, hzS⟩ := hF hz
      have hzn := hzE.trans hEn
      by_contra h
      have hzmod : ((n - z : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
      have hlo : A n ≤ ((n - z : ℕ) : ℝ) := by
        have : ((z : ℕ) : ℝ) ≤ ⌊s * n⌋₊ := by exact_mod_cast hzE
        rw [Nat.cast_sub hzn]
        linarith
      have hhi : ((n - z : ℕ) : ℝ) ≤ Z n := by
        have : (⌊t * n⌋₊ : ℝ) + 1 ≤ z := by exact_mod_cast hzT
        rw [Nat.cast_sub hzn]
        linarith
      exact ho (by simpa only [Nat.sub_add_cancel hzn] using (S n).add_mem (hf _ hzmod hlo hhi) hzS)
    have hcard := mul_card_le_of_modEq (F := F) (A := (⌊t * n⌋₊ : ℤ) + 1) (B := ⌊s * n⌋₊)
      (e := 2) (fun z hz => ⟨by have := (hF hz).1; omega, by exact_mod_cast (hF hz).2.1⟩)
      (fun z hz z' hz' => (hodd hz).trans (hodd hz').symm)
    rw [max_eq_right (by omega : (0 : ℤ) ≤ ⌊s * n⌋₊ - ((⌊t * n⌋₊ : ℤ) + 1) + (2 : ℕ))] at hcard
    have hcardR := (Int.cast_le (R := ℝ)).mpr hcard
    push_cast at hcardR
    have hprefix := congrArg (fun k : ℕ => (k : ℝ)) (semigroupPrefixCard_eq_add (S n) hTE)
    push_cast at hprefix
    change (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) =
      semigroupPrefixCard (S n) ⌊t * n⌋₊ + F.card at hprefix
    change 2 * ((semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) / n -
      (semigroupPrefixCard (S n) ⌊t * n⌋₊ : ℝ) / n) ≤
        (⌊s * n⌋₊ : ℝ) / n - (⌊t * n⌋₊ : ℝ) / n + 1 / n
    rw [← sub_div, ← mul_div_assoc, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hnr]
    linarith
  linarith

end Erdos361.A5
