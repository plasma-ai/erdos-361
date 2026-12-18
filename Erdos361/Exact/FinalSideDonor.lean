module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Rows.Row6.SideZones
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Strict donor bounds at the second switch -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The even blocks and the fifth block restrict the last two windows to five zones. -/
private theorem final_parity_zones (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n)
    {p w : ℝ} (hblock : ∀ h : ℕ, 2 ≤ h → ∃ A Z : ℕ → ℝ,
      Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * w - 4 * p)) ∧
      Tendsto (fun n => Z n / n) U (𝓝 (h * a + (h - 2) * w + 4 * p)) ∧
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = h → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    (hp : P (37 / 84 - 2 * a) = p) (ha' : a < 1 / 8) (hpa : 1 / 7 - a ≤ p)
    (hZ₆ : 6 * a + 4 * w + 4 * p ≤ 1) (hA₈ : 1 ≤ 8 * a + 2 * w - 4 * p) :
    P (37 / 84) < 3 / 28 := by
  obtain ⟨A₂, Z₂, hA₂, hZ₂, hf₂⟩ := hblock 2 le_rfl
  obtain ⟨A₄, Z₄, hA₄, hZ₄, hf₄⟩ := hblock 4 (by norm_num)
  obtain ⟨A₅, Z₅, hA₅, hZ₅, hf₅⟩ := hblock 5 (by norm_num)
  push_cast at hA₂ hZ₂ hA₄ hZ₄ hA₅ hZ₅
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 - 2 * a - 4 * p) / 3 := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = (1 - 2 * a - 2 * w + 4 * p) / 3 := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : ℝ, f₁ = (1 - 2 * a - 4 * p) / 2 := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ℝ, g₁ = (1 - 2 * a - 2 * w + 4 * p) / 2 := ⟨_, rfl⟩
  -- `(s - 2 a, q]` is vacant: block four, twice.
  have hv₀ := mul_ne_of_block hP hev hA₄ hZ₄ hf₄ 2 (t₁ := 37 / 84 - 2 * a)
    (t₂ := q + 1 / 10000) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hP₀ := profile_le_of_vacant hP (t₁ := 37 / 84 - 2 * a) (t₂ := q + 1 / 10000)
    (by linarith) (by linarith) (by
      filter_upwards [hv₀] with n hn z hz h₁ h₂
      have h := hn z hz h₁ h₂
      generalize (z : ZMod 2) = x at h
      revert x
      decide)
  -- `(q, e₁]` is vacant: its members are odd by block two, thrice, and even by block five.
  have hv₁ := mul_ne_of_block hP hev hA₂ hZ₂ hf₂ 3 (t₁ := q + 1 / 10000)
    (t₂ := e₁ - 1 / 10000) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hv₁' := mul_ne_of_block hP hev hA₅ hZ₅ hf₅ 1 (t₁ := q + 1 / 10000)
    (t₂ := e₁ - 1 / 10000) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hP₁ := profile_le_of_vacant hP (t₁ := q + 1 / 10000) (t₂ := e₁ - 1 / 10000)
    (by linarith) (by linarith) (by
      filter_upwards [hv₁, hv₁'] with n hn hn' z hz h₁ h₂
      have h := hn z hz h₁ h₂
      have h' := hn' z hz h₁ h₂
      generalize (z : ZMod 2) = x at h h'
      revert x
      decide)
  -- `(e₁, f₁]` holds only even members: block five.
  have hv₂ := mul_ne_of_block hP hev hA₅ hZ₅ hf₅ 1 (t₁ := e₁ - 1 / 10000)
    (t₂ := f₁ + 1 / 10000) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hP₂ := twice_sub_le_of_class hP (κ := 0) (t₁ := e₁ - 1 / 10000) (t₂ := f₁ + 1 / 10000)
    (by linarith) (by linarith) (by
      filter_upwards [hv₂] with n hn z hz h₁ h₂
      have h := hn z hz h₁ h₂
      generalize (z : ZMod 2) = x at h ⊢
      revert x
      decide)
  -- `(f₁, g₁]` is vacant: block two, twice.
  have hv₃ := mul_ne_of_block hP hev hA₂ hZ₂ hf₂ 2 (t₁ := f₁ + 1 / 10000)
    (t₂ := g₁ - 1 / 10000) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hP₃ := profile_le_of_vacant hP (t₁ := f₁ + 1 / 10000) (t₂ := g₁ - 1 / 10000)
    (by linarith) (by linarith) (by
      filter_upwards [hv₃] with n hn z hz h₁ h₂
      have h := hn z hz h₁ h₂
      generalize (z : ZMod 2) = x at h
      revert x
      decide)
  -- `(g₁, s]` holds only odd members: block four.
  have hv₄ := mul_ne_of_block hP hev hA₄ hZ₄ hf₄ 1 (t₁ := g₁ - 1 / 10000) (t₂ := 37 / 84)
    (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hP₄ := twice_sub_le_of_class hP (κ := 1) (t₁ := g₁ - 1 / 10000) (t₂ := 37 / 84)
    (by linarith) (by linarith) (by
      filter_upwards [hv₄] with n hn z hz h₁ h₂
      have h := hn z hz h₁ h₂
      generalize (z : ZMod 2) = x at h ⊢
      revert x
      decide)
  linarith

/-- For a step-one donor of rank three, count pairs at the omitted target `n - 2 x`. -/
private theorem final_type_one_three (hP : StandingProfile U S P a) (hcap : WindowPairCap P a)
    (ha : 5 / 42 ≤ a) (ha' : a < 1 / 8) {b p : ℝ} (hPb : P b = p) (hpw : 3 * p ≤ b - a)
    (hws : b - a ≤ 37 / 84 - 3 * a)
    (hF : 3 * p ≤ P (2 * b) - P (2 * a)) : p < 1 / 7 - a := by
  by_contra! hpa
  have hl := hP.le_atTop
  have ha0 : 0 < a := by linarith
  have hzero : P (b - a) = 0 :=
    Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (b - a)
      (by linarith)
  -- The pair cap at `u` and `b`, with `2 (u + b) = 1 + a`.
  have hcapU := hcap ((1 - a) / 2 - (b - a)) b (by linarith) (by linarith) (by linarith)
  simp only [windowMass] at hcapU
  rw [hPb, hzero] at hcapU
  generalize hu : (1 - a) / 2 - (b - a) = u at hcapU
  -- The profile grows by at most `(u - 3 a)₊` on `[2 a, u - a]`.
  have hA : P (u - a) - P (2 * a) ≤ 0 ∧ u - a ≤ 2 * a ∨
      P (u - a) - P (2 * a) ≤ u - 3 * a ∧ 2 * a ≤ u - a := by
    rcases le_total (2 * a) (u - a) with h | h
    · exact Or.inr ⟨by linarith [profile_sub_le hP.toIsProfile h], h⟩
    · exact Or.inl ⟨by linarith [profile_monotone hP.toIsProfile h], h⟩
  -- The pair count at the omitted targets `n - 2 x_n`.
  have hx := leastPositive_actualPeriod hP ha0
  have h2x : Tendsto (fun n => ((2 * leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (2 * a)) :=
    (hP.scale.const_mul 2).congr fun n => by push_cast; ring
  obtain ⟨hxn, hNlim⟩ := A5.tendsto_target_sub hl h2x (by linarith)
  have hNS : ∀ᶠ n in U, n - 2 * leastPositive (S n) ∉ S n := by
    filter_upwards [hx.mem, hxn, hP.omits] with n hxS hxn' ho hN
    have hxS' : leastPositive (S n) ∈ S n := hxS
    apply ho
    have h := (S n).add_mem hN ((S n).add_mem hxS' hxS')
    rwa [← two_mul, Nat.sub_add_cancel hxn'] at h
  have hpair (α : ℝ) (hα : 0 ≤ α) (hαν : α ≤ (1 - 2 * a) / 2) :
      P (1 - 2 * a - α) - P α ≤ (1 - 2 * a) / 2 - α := by
    have h := A5.pairCount_of_omitted hP.toIsProfile hl hNlim hNS hα hαν (by linarith)
    rw [show 1 - 2 * a - (1 - 2 * a) / 2 = (1 - 2 * a) / 2 by ring] at h
    linarith
  -- The piece `[u, 2 b]`.
  rcases le_or_gt (2 * b) u with hbu | hbu
  · have h₁ := profile_monotone hP.toIsProfile hbu
    rcases hA with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> linarith
  · rcases le_or_gt (1 - 2 * a - 2 * b) u with hJ | hJ
    · rcases le_or_gt u ((1 - 2 * a) / 2) with hK | hK
      · have h₁ := hpair u (by linarith) hK
        have h₂ := profile_sub_le hP.toIsProfile (show 1 - 2 * a - u ≤ 2 * b by linarith)
        rcases hA with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> linarith
      · have h₁ := profile_sub_le hP.toIsProfile hbu.le
        rcases hA with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> linarith
    · rcases le_or_gt (1 - 2 * a - 2 * b) ((1 - 2 * a) / 2) with hK | hK
      · have h₁ := hpair (1 - 2 * a - 2 * b) (by linarith) hK
        rw [show 1 - 2 * a - (1 - 2 * a - 2 * b) = 2 * b by ring] at h₁
        have h₂ := profile_sub_le hP.toIsProfile hJ.le
        rcases hA with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> linarith
      · have h₁ := profile_sub_le hP.toIsProfile hbu.le
        rcases hA with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> linarith

/-- A prefix of mass at least `1/7 - a` forces a strict gap at the switch. -/
theorem final_side_donor (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hcap : WindowPairCap P a) (ha : 5 / 42 ≤ a) (ha' : a < 1 / 8)
    (hpa : 1 / 7 - a ≤ P (37 / 84 - 2 * a)) : P (37 / 84) < 3 / 28 := by
  by_contra! hexcess
  have hev : ∀ᶠ n in U, 2 ∣ n := hclass.mono fun _ hn => (by norm_num : 2 ∣ 4620).trans hn
  have hev₃ : ∀ᶠ n in U, 3 ∣ n := hclass.mono fun _ hn => (by norm_num : 3 ∣ 4620).trans hn
  obtain ⟨b, d, j, ρ, hab, hbt, hPb, hd, hj, hlo, hhi, hfr, hblock⟩ :=
    donorBlock hP (t := 37 / 84 - 2 * a) (by linarith) (by linarith)
  generalize hp : P (37 / 84 - 2 * a) = p at hpa hPb hlo hhi hfr hblock
  have hp0 : 0 < p := by linarith
  -- `d j ≤ 3`, since `37/84 - 3 a < 4 (1/7 - a)`.
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h4 : (4 : ℝ) ≤ d * j := by exact_mod_cast (show 4 ≤ d * j by omega)
    nlinarith [mul_le_mul_of_nonneg_right h4 hp0.le]
  -- Each block of the target's class has `A_h ≥ 1` or `Z_h ≤ 1`.
  have hstraddle (h : ℕ) (hh : 2 * j ≤ h) (hc : ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ) :
      1 ≤ h * a + 2 * j * (b - a) - j * (j + 1) * d * p ∨
        h * a + (h - 2 * j) * (b - a) + j * (j + 1) * d * p ≤ 1 := by
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h hh
    exact one_le_or_le_one_of_block hP hc hA hZ hfill
  have hd3 : d ≤ 3 := le_trans (Nat.le_mul_of_pos_right d hj) hdj
  obtain rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · -- Difference step one: every block has the target's class.
    have hc (h : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = h * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · -- Type `(1, 1)`: blocks two through nine.
      have h2 := hstraddle 2 (by norm_num) (hc 2)
      have h3 := hstraddle 3 (by norm_num) (hc 3)
      have h4 := hstraddle 4 (by norm_num) (hc 4)
      have h5 := hstraddle 5 (by norm_num) (hc 5)
      have h6 := hstraddle 6 (by norm_num) (hc 6)
      have h7 := hstraddle 7 (by norm_num) (hc 7)
      have h8 := hstraddle 8 (by norm_num) (hc 8)
      have h9 := hstraddle 9 (by norm_num) (hc 9)
      push_cast at hlo hhi h2 h3 h4 h5 h6 h7 h8 h9
      rcases h2 with h2 | h2
      · linarith
      rcases h3 with h3 | h3
      · linarith
      rcases h4 with h4 | h4
      · linarith
      rcases h5 with h5 | h5
      · linarith
      rcases h6 with h6 | h6
      · linarith
      rcases h7 with h7 | h7
      · linarith
      rcases h8 with h8 | h8
      · linarith
      rcases h9 with h9 | h9 <;> linarith
    · -- Type `(1, 2)`: blocks four through nine.
      have h4 := hstraddle 4 (by norm_num) (hc 4)
      have h5 := hstraddle 5 (by norm_num) (hc 5)
      have h6 := hstraddle 6 (by norm_num) (hc 6)
      have h7 := hstraddle 7 (by norm_num) (hc 7)
      have h8 := hstraddle 8 (by norm_num) (hc 8)
      have h9 := hstraddle 9 (by norm_num) (hc 9)
      push_cast at hlo hhi h4 h5 h6 h7 h8 h9
      rcases h4 with h4 | h4
      · linarith
      rcases h5 with h5 | h5
      · linarith
      rcases h6 with h6 | h6
      · linarith
      rcases h7 with h7 | h7
      · linarith
      rcases h8 with h8 | h8
      · linarith
      rcases h9 with h9 | h9 <;> linarith
    · -- Type `(1, 3)` uses the pair bound and doubling.
      push_cast at hlo hhi
      simp only [Nat.cast_one, div_one] at hfr
      rw [min_eq_left (by linarith)] at hfr
      exact absurd (final_type_one_three hP hcap ha ha' hPb (by linarith) (by linarith) hfr)
        (not_lt.mpr hpa)
  · -- Difference step two, so `j = 1`.
    obtain rfl : j = 1 := by omega
    obtain rfl | rfl : ρ = 0 ∨ ρ = 1 := by
      have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact h ρ
    · -- Even least member: blocks two through ten.
      have hc (h : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod 2) = h * 0 := hev.mono fun n hn => by
        rw [mul_zero]
        exact (ZMod.natCast_eq_zero_iff n 2).mpr hn
      have h2 := hstraddle 2 (by norm_num) (hc 2)
      have h3 := hstraddle 3 (by norm_num) (hc 3)
      have h4 := hstraddle 4 (by norm_num) (hc 4)
      have h5 := hstraddle 5 (by norm_num) (hc 5)
      have h6 := hstraddle 6 (by norm_num) (hc 6)
      have h7 := hstraddle 7 (by norm_num) (hc 7)
      have h8 := hstraddle 8 (by norm_num) (hc 8)
      have h9 := hstraddle 9 (by norm_num) (hc 9)
      have h10 := hstraddle 10 (by norm_num) (hc 10)
      push_cast at hlo hhi h2 h3 h4 h5 h6 h7 h8 h9 h10
      rcases h2 with h2 | h2
      · linarith
      rcases h3 with h3 | h3
      · linarith
      rcases h4 with h4 | h4
      · linarith
      rcases h5 with h5 | h5
      · linarith
      rcases h6 with h6 | h6
      · linarith
      rcases h7 with h7 | h7
      · linarith
      rcases h8 with h8 | h8
      · linarith
      rcases h9 with h9 | h9
      · linarith
      rcases h10 with h10 | h10 <;> linarith
    · -- Odd least member: even blocks, then parity zones.
      have hc (h : ℕ) (hh : (h : ZMod 2) = 0) : ∀ᶠ n : ℕ in U, (n : ZMod 2) = h * 1 :=
        hev.mono fun n hn => by
          rw [hh, zero_mul]
          exact (ZMod.natCast_eq_zero_iff n 2).mpr hn
      have h2 := hstraddle 2 (by norm_num) (hc 2 (by decide))
      have h4 := hstraddle 4 (by norm_num) (hc 4 (by decide))
      have h6 := hstraddle 6 (by norm_num) (hc 6 (by decide))
      have h8 := hstraddle 8 (by norm_num) (hc 8 (by decide))
      have h10 := hstraddle 10 (by norm_num) (hc 10 (by decide))
      push_cast at hlo hhi h2 h4 h6 h8 h10
      rcases h2 with h2 | h2
      · linarith
      rcases h4 with h4 | h4
      · linarith
      rcases h6 with h6 | h6
      · linarith
      rcases h8 with h8 | h8
      · refine absurd (final_parity_zones hP hev (p := p) (w := b - a) (fun h hh => ?_) hp
          ha' hpa (by linarith) (by linarith))
          (not_lt.mpr hexcess)
        obtain ⟨A, Z, hA, hZ, hf⟩ := hblock h (by omega)
        refine ⟨A, Z, ?_, ?_, ?_⟩
        · convert hA using 2
          push_cast
          ring
        · convert hZ using 2
          push_cast
          ring
        · filter_upwards [hf] with n hn z hz
          exact hn z (by rw [hz, mul_one])
      rcases h10 with h10 | h10 <;> linarith
  · -- Difference step three, so `j = 1`; the blocks three, six and nine have the target's
    -- class.
    obtain rfl : j = 1 := by omega
    have hc (h : ℕ) (hh : (h : ZMod 3) = 0) : ∀ᶠ n : ℕ in U, (n : ZMod 3) = h * ρ :=
      hev₃.mono fun n hn => by
        rw [hh, zero_mul]
        exact (ZMod.natCast_eq_zero_iff n 3).mpr hn
    have h3 := hstraddle 3 (by norm_num) (hc 3 (by decide))
    have h6 := hstraddle 6 (by norm_num) (hc 6 (by decide))
    have h9 := hstraddle 9 (by norm_num) (hc 9 (by decide))
    push_cast at hlo hhi h3 h6 h9
    rcases h3 with h3 | h3
    · linarith
    rcases h6 with h6 | h6
    · linarith
    rcases h9 with h9 | h9 <;> linarith


end Erdos361.Reciprocal
