module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Terminal
import Erdos361.UpperBound.Anchors.A5.Types
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row14.NearHalf
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Row 14 near one half: the donor shell at thirteen twenty-ninths

On multiples of
30 with a cutoff `s₀`, put `t = (1 + 2a)/3`, `W = (1 - 7a)/3`, the donor mass
`p = P(a + W)` and the vacancy `L = (s₀ - t) - P(s₀) + P(t)` of the shell `[t, s₀]`. The pure
triple at period `2x` gives `L < p` under excess `P(s₀) > s₀ - 1/3`. Once
`5a ≥ 2 - 3s₀` the reflection centre `(1 - a)/2 = t + W/2` gives `L ≥ W/2`, so the donor has Lev
type `(1,1)` and its sevenfold block straddles the target. Below it a donor above `W/4` has type
`(1,1)` (`Row14.heavyDonor`). This is A5's terminal donor (`A5.shell_lt`,
`A5.profile_le_centered`, `A5.heavyDonor`) with the cutoff `37/84` replaced by any `s₀` and
`420 ∣ n` by `30 ∣ n`; every step is linear in `(s₀, a)`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row14

open Shared A5

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s₀ : ℝ}

/-- **Entry.** The pure triple at period `2 x_n` and cutoff `t = (1 + 2a)/3` on multiples of 30:
`P(t) - P(t - 2a) ≤ 2a/3` for `1/9 ≤ a ≤ 1/4`. -/
theorem donorEntry (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (ha₁ : 1 / 9 ≤ a)
    (ha₂ : a ≤ 1 / 4) : P ((1 + 2 * a) / 3) - P ((1 - 4 * a) / 3) ≤ 2 * a / 3 := by
  have hy := mulLeast_actualPeriod hP (by linarith) 2 (by norm_num)
  rw [Nat.cast_ofNat] at hy
  have htriple := T3.pureTriple (d := 30) (by norm_num) U S P a _ (2 * a) ((1 + 2 * a) / 3) hP
    h30 hy (by linarith) (by linarith) (by linarith)
  rwa [windowMass, show (1 + 2 * a) / 3 - 2 * a = (1 - 4 * a) / 3 by ring] at htriple

/-- **The shell.** Excess `P(s₀) > s₀ - 1/3` makes the donor mass `p = P(a + W)` exceed the shell
vacancy `L = (s₀ - t) - P(s₀) + P(t)`. -/
theorem donorShell_lt (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (ha₁ : 1 / 9 ≤ a)
    (ha₂ : a ≤ 1 / 4) (hm : s₀ - 1 / 3 < P s₀) :
    s₀ - (1 + 2 * a) / 3 - P s₀ + P ((1 + 2 * a) / 3) <
      P (a + (1 - 7 * a) / 3) := by
  have hentry := donorEntry hP h30 ha₁ ha₂
  rw [show (1 - 4 * a) / 3 = a + (1 - 7 * a) / 3 by ring] at hentry
  linarith

/-- **The centred shell.** On multiples of 30 with `1/9 ≤ a ≤ 1/7` and `5a ≥ 2 - 3s₀`,
`P(s₀) ≤ s₀ - 1/3`. -/
theorem profile_le_donorCentered (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (ha₁ : 1 / 9 ≤ a) (ha₂ : a ≤ 1 / 7) (hH : 2 - 3 * s₀ ≤ 5 * a) : P s₀ ≤ s₀ - 1 / 3 := by
  by_contra! hm
  have hL := donorShell_lt hP h30 (by linarith) (by linarith) hm
  have hrefl := reflectedShell_minimum hP (by linarith) 1 (t := (1 + 2 * a) / 3) (s := s₀)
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

/-- **The heavy donor.** On multiples of 30 with `37/84 ≤ s₀ ≤ 11/24`, `5a ≤ 2 - 3s₀`,
`19a ≥ 13 - 24s₀` and `25a > 7 - 9s₀`, under excess at `s₀`,
a donor mass `p = P(a + W)` above `W/4` has Lev type `(1,1)`: its prefix has a top `y_n` of
scale `b` with `p ≤ b - a ≤ 2p` and `P(b) = p`, no modulus above `1` puts the prefix in one
class, and for `h ≥ 2` the `h`-fold sum fills every site between the scales
`h a + 2(b - a) - 2p` and `h a + (h - 2)(b - a) + 2p`. The sevenfold blocks exclude `(1,2)` and
`(1,3)`; for `(3,1)` the pure triple at `(1 - a)/2` and for `(2,1)` the even double's period
`2a + 2(s₀ - t)` bound `P(s₀)`. -/
theorem heavyDonor (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hs₀ : 37 / 84 ≤ s₀) (hs₁ : s₀ ≤ 11 / 24) (hH : 5 * a ≤ 2 - 3 * s₀)
    (hW8 : 13 - 24 * s₀ ≤ 19 * a) (hgap : 7 - 9 * s₀ < 25 * a) (hm : s₀ - 1 / 3 < P s₀)
    (hp : (1 - 7 * a) / 12 < P (a + (1 - 7 * a) / 3)) :
    ∃ (y : ℕ → ℕ) (b : ℝ), b ≤ a + (1 - 7 * a) / 3 ∧ P b = P (a + (1 - 7 * a) / 3) ∧
      P (a + (1 - 7 * a) / 3) ≤ b - a ∧ b - a ≤ 2 * P (a + (1 - 7 * a) / 3) ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧ (∀ᶠ n in U, y n ∈ S n) ∧
      (∀ᶠ n in U, ∀ e : ℕ, (∀ z ∈ S n, 0 < z → z ≤ ⌊(a + (1 - 7 * a) / 3) * n⌋₊ →
        (z : ZMod e) = leastPositive (S n)) → e = 1) ∧
      ∀ h : ℕ, 2 ≤ h → ∃ A Z : ℕ → ℝ,
        Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * (b - a) - 2 * P (a + (1 - 7 * a) / 3))) ∧
        Tendsto (fun n => Z n / n) U
          (𝓝 (h * a + (h - 2) * (b - a) + 2 * P (a + (1 - 7 * a) / 3))) ∧
        ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n := by
  classical
  have hl := hP.le_atTop
  have hn2 : ∀ᶠ n in U, 2 ∣ n := h30.mono fun n h => (by norm_num : 2 ∣ 30).trans h
  have hL := donorShell_lt hP h30 (by linarith) (by linarith) hm
  have hsite := profile_sub_le hP.toIsProfile (show (1 - a) / 2 ≤ s₀ by linarith)
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  set W := (1 - 7 * a) / 3 with hW
  set p := P (a + W) with hpdef
  obtain ⟨y, b, d, j, ρ, -, hbt, hPb, hd, hj, hlo, hhi, hbLim, hyS, hcls, hgcd, hblock⟩ :=
    prefixLevBlock hP (t := a + W) (by linarith) (by linarith)
  have hdj : d * j < 4 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ p by linarith)]
  have hd3 : d ≤ 3 := by have := Nat.le_mul_of_pos_right d hj; omega
  obtain rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · -- Unit step: the sevenfold blocks of parameters two and three straddle the target.
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod 1) = (7 : ℕ) * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · push_cast at hlo hhi
      refine ⟨y, b, hbt, hPb, by linarith, by linarith, hbLim, hyS, ?_, fun h hh => ?_⟩
      · filter_upwards [hgcd] with n hn e he
        exact Nat.dvd_one.mp (hn e he)
      · obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h (by omega)
        refine ⟨A, Z, ?_, ?_, ?_⟩
        · convert hA using 2
          push_cast
          ring
        · convert hZ using 2
          push_cast
          ring
        · filter_upwards [hfill] with n hn z hAz hzZ
          exact hn z (Subsingleton.elim _ _) hAz hzZ
    all_goals
      exfalso
      obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
      push_cast at hlo hhi
      rcases one_le_or_le_one_of_block hP hres hA hZ hfill with h | h <;> push_cast at h <;>
        linarith
  · -- Step two.
    exfalso
    obtain rfl : j = 1 := by omega
    push_cast at hlo hhi
    -- The target is even, so an even least member puts the sevenfold block on it.
    have hρ : ρ = 1 := by
      refine ((show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) ρ).resolve_left fun h0 => ?_
      subst h0
      obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
      have hres : ∀ᶠ n : ℕ in U, (n : ZMod 2) = (7 : ℕ) * (0 : ZMod 2) := by
        filter_upwards [hn2] with n hn
        rw [mul_zero]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hn
      rcases one_le_or_le_one_of_block hP hres hA hZ hfill with h | h <;> push_cast at h <;>
        linarith
    subst hρ
    have heven (k : ℕ) (hk : 2 ∣ k) : ((k : ℕ) : ZMod 2) * 1 = 0 := by
      rw [mul_one]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hk
    -- The even fourfold block vacates the even sites of the shell.
    obtain ⟨A₄, Z₄, hA₄, hZ₄, hfill₄⟩ := hblock 4 (by norm_num)
    have hfill₄' : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = 0 → A₄ n ≤ z → (z : ℝ) ≤ Z₄ n →
        z ∈ S n := by
      filter_upwards [hfill₄] with n hn z hz
      exact hn z (hz.trans (heven 4 (by norm_num)).symm)
    have hvac (u : ℝ) (htu : (1 + 2 * a) / 3 ≤ u) (hus : u ≤ s₀) :
        2 * (P s₀ - P u) ≤ s₀ - u :=
      halfVacant hP hn2 hA₄ hZ₄ hfill₄' (by linarith) hus (by linarith)
        (by push_cast; linarith)
        (by push_cast; linarith)
    have hhalf := hvac _ le_rfl (by linarith)
    set ℓ := s₀ - (1 + 2 * a) / 3 with hℓ
    -- The even double holds an actual period of scale `Y = 2a + 2ℓ`.
    obtain ⟨A₂, Z₂, hA₂, hZ₂, hfill₂⟩ := hblock 2 (by norm_num)
    set Y := 2 * a + 2 * ℓ with hY
    have hyY : Tendsto (fun n : ℕ => ((2 * ⌊(a + ℓ) * n⌋₊ : ℕ) : ℝ) / n) U (𝓝 Y) := by
      have h := (tendsto_div_of_abs_sub_le hl (Eventually.of_forall
        (abs_floor_sub_le (show (0 : ℝ) ≤ a + ℓ by linarith)))).const_mul (2 : ℝ)
      rw [show 2 * (a + ℓ) = Y by rw [hY]; ring] at h
      exact h.congr fun n => by push_cast; ring
    have hyS' := mem_of_block hl hA₂ hZ₂ hyY (by push_cast; linarith) (by push_cast; linarith)
      hfill₂ (Eventually.of_forall fun n => by
        rw [heven 2 (by norm_num)]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right 2 _))
    have htri := T3.pureTriple (d := 30) (by norm_num) U S P a _ Y ((1 + Y) / 3) hP h30
      ⟨hyS', hyY, by linarith⟩
      (by linarith) (by linarith) (by linarith)
    rw [windowMass] at htri
    have hvac' := hvac ((1 + Y) / 3) (by linarith) (by linarith)
    -- The prefix below `(1 + Y)/3 - Y` is odd.
    have hodd := mul_profile_le_of_class hP (e := 2) (κ := 1) (c := (1 + Y) / 3 - Y)
      (by linarith) (by
        filter_upwards [hcls] with n hn z hz hz0 hzc
        exact hn.2 z hz hz0 (hzc.trans (Nat.floor_le_floor
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))))
    have hmax : max 0 ((1 + Y) / 3 - Y - a) ≤ ℓ / 3 := max_le (by linarith) (by linarith)
    push_cast at hodd
    linarith
  · -- Step three.
    exfalso
    obtain rfl : j = 1 := by omega
    push_cast at hlo hhi
    obtain ⟨A₂, Z₂, hA₂, hZ₂, hfill₂⟩ := hblock 2 (by norm_num)
    set Y := 2 * a + 3 * (W / 2) with hY
    have hyY : Tendsto (fun n => ((2 * leastPositive (S n) + 3 * ⌊W / 2 * n⌋₊ : ℕ) : ℝ) / n) U
        (𝓝 Y) := by
      have h := (hP.scale.const_mul (2 : ℝ)).add ((tendsto_div_of_abs_sub_le hl
        (Eventually.of_forall (abs_floor_sub_le (show (0 : ℝ) ≤ W / 2 by linarith)))).const_mul
          (3 : ℝ))
      exact h.congr fun n => by push_cast; ring
    have hyS' := mem_of_block hl hA₂ hZ₂ hyY (by push_cast; linarith) (by push_cast; linarith)
      hfill₂ (by
        filter_upwards [hcls] with n hn
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hn.1,
          show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul, add_zero])
    have htri := T3.pureTriple (d := 30) (by norm_num) U S P a _ Y ((1 - a) / 2) hP h30
      ⟨hyS', hyY, by linarith⟩
      (by linarith) (by linarith) (by linarith)
    rw [windowMass, show (1 - a) / 2 - Y = a by rw [hY, hW]; ring, hzero] at htri
    linarith

end Erdos361.Row14
