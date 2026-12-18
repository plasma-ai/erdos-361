module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.JoinReflection
public import Erdos361.Certificates.A4WedgeTernary.Cover
import Erdos361.UpperBound.General.JoinBlocks
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.JoinLabeledPath
import Erdos361.UpperBound.General.JoinPhasePath
import Erdos361.UpperBound.General.PhaseCounting
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Anchor A4 on the wedge `[7/60, 23/196]`

At `u = 59/140`, `B = 1/10` on multiples of 420 with excess, the donor through `q = (1 - 4a)/3`
has mass `p > c₀ + L` with `c₀ = 1/84` and the shell vacancy `L ≥ 0`, so
`d j < 28 (1 - 7a) ≤ 77/15`. This file excludes the types that need no certificate beyond the
wedge cover:

- `(5,1)`: the word `4 D_n` fills the class `4 x_n` modulo 5 across the reflection of the shell
  `(t n, u n]`, so a fifth of the shell is vacant, and `5 p ≤ W` fails.
- `(2,1)`: the words `8 D_n` and `6 D_n` give `12 p ≤ 10 a - 1`, and `4 D_n` leaves half of
  the shell vacant, so `p > c₀ + (u - t)/2`, which is too large below `117/980` (the first
  case of `not_donorType_two_one_join`).
- `(1,2)`: the two gaps from donor words allow reflection through the omitted target
  minus three copies of the least positive member (`not_donorType_one_two_wedge`).
- `(3,1)`: if `3 ∣ x_n` the word `7 D_n` straddles `n`; otherwise the ternary path on the wedge
  (`A4WedgeTernary.ternary_cover`) bounds `P(u)` below `1/10` (`not_donorType_three_one_phase`).

The types `(1,1)` and `(4,1)` are excluded by `not_donorType_one_one` and
`not_donorType_four_one` directly, so `donorType_wedge` leaves `(2,2)`, `(1,3)`, `(1,4)` and
`(1,5)`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A4

open Shared PhaseCounting Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Type `(5,1)` on the wedge.** On the wedge, a donor of type `(5,1)` leaves a fifth of the
shell `(t n, u n]` vacant, and then `5 p ≤ W` fails since `a > 39/350`. -/
theorem not_donorType_five_one_wedge (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a ≤ 23 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 5 1 := by
  classical
  intro hType
  have hl := hP.le_atTop
  have ha₀ : 0 < a := by linarith
  obtain ⟨-, hL0, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  unfold shellVacancy at hL0 hp
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, -, hq⟩ := donorType_bounds hP ha₀ (by linarith) hp₀ hType hβ
  push_cast at hlo
  set t := (1 + 2 * a) / 3 with htdef
  have hT : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hE : Tendsto (fun n : ℕ => (⌊(59 / 140 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (59 / 140)) :=
    ((tendsto_nat_floor_mul_div_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hts : t < 59 / 140 := by linarith
  -- A fifth of the shell is vacant: a shell member of class `n - 4 x_n` would complete the
  -- word `4 D_n`, which straddles the reflection of the shell.
  have hfifth : (59 / 140 - t) / 5 ≤ (59 / 140 - t) - P (59 / 140) + P t := by
    by_contra hlt
    push Not at hlt
    obtain ⟨z, ζ, hz, hzζ, hζt, hζu⟩ := exists_shell_residue (m := 5) hP hT hE hts
      (fun n => (n : ZMod 5) - 4 * (leastPositive (S n) : ZMod 5)) (by push_cast; linarith)
    have h4 := donorWord_omitted hP ha₀ (by linarith) hp₀ hType hβ (h := 4) (by norm_num)
      (hz.mono fun n hn => hn.1) hzζ (by
        filter_upwards [hz] with n hzn
        have hzc : (z n : ZMod 5) = (n : ZMod 5) - 4 * (leastPositive (S n) : ZMod 5) := hzn.2
        push_cast
        rw [hzc]
        ring)
    push_cast at h4
    rcases h4 with h4 | h4 <;> linarith
  -- Packing: `5 (c₀ + (u - t)/5) < 5 p ≤ w ≤ W`.
  linarith

/-- **Type `(2,1)` on the wedge.** A donor of type `(2,1)` has `12 p ≤ 10 a - 1` from the words
`8 D_n` and `6 D_n`, and `p > c₀ + (u - t)/2` from the half-vacant shell; below `117/980` these
conflict. -/
theorem not_donorType_two_one_wedge (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a ≤ 23 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 2 1 := by
  classical
  intro hType
  have hl := hP.le_atTop
  have ha₀ : 0 < a := by linarith
  obtain ⟨-, hL0, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  unfold shellVacancy at hL0 hp
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, -, hq⟩ := donorType_bounds hP ha₀ (by linarith) hp₀ hType hβ
  push_cast at hlo
  have h2 : ∀ᶠ n in U, 2 ∣ n := h420.mono fun n hn => dvd_trans (by norm_num) hn
  have hn2 : ∀ᶠ n in U, ((n : ℕ) : ZMod 2) = 0 :=
    h2.mono fun n hn => (ZMod.natCast_eq_zero_iff n 2).mpr hn
  have hw (h : ℕ) (hh : 2 ≤ h) (heven : ((h : ℕ) : ZMod 2) = 0) :=
    donorWord_omitted hP ha₀ (by linarith) hp₀ hType hβ (h := h) (γ := 0)
      (by omega) (Eventually.of_forall fun n => (S n).zero_mem)
      (tendsto_const_nhds.congr fun n => by simp) (by
        filter_upwards [hn2] with n hn
        rw [hn, add_zero, Nat.cast_mul, heven, zero_mul])
  set p := P ((1 - 4 * a) / 3)
  -- `Z₈ > 1` gives `A₈ ≥ 1`, and `A₆ < 1` gives `Z₆ ≤ 1`.
  have h8 := hw 8 (by norm_num) (by decide)
  have h6 := hw 6 (by norm_num) (by decide)
  push_cast at h8 h6
  have hA8 : 1 ≤ 6 * a + 2 * β - 4 * p := by rcases h8 with h8 | h8 <;> linarith
  have hZ6 : 2 * a + 4 * β + 4 * p ≤ 1 := by rcases h6 with h6 | h6 <;> linarith
  -- The shell `(t n, u n]` is half vacant: `4 D_n` fills the even lattice across its
  -- reflection, so it has no even members.
  set t := (1 + 2 * a) / 3 with htdef
  have hT : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hE : Tendsto (fun n : ℕ => (⌊(59 / 140 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (59 / 140)) :=
    ((tendsto_nat_floor_mul_div_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hts : t < 59 / 140 := by linarith
  have hhalf : (59 / 140 - t) / 2 ≤ (59 / 140 - t) - P (59 / 140) + P t := by
    by_contra hlt
    push Not at hlt
    obtain ⟨z, ζ, hz, hzζ, hζt, hζu⟩ := exists_shell_residue (m := 2) hP hT hE hts
      (fun _ => 0) (by push_cast; linarith)
    have h4 := donorWord_omitted hP ha₀ (by linarith) hp₀ hType hβ (h := 4) (by norm_num)
      (hz.mono fun n hn => hn.1) hzζ (by
        filter_upwards [hn2, hz] with n hn hzn
        have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
        rw [hn, Nat.cast_add, Nat.cast_mul, h4, zero_mul, zero_add, hzn.2])
    push_cast at h4
    rcases h4 with h4 | h4 <;> linarith
  -- The mass bound `p > c₀ + (u - t)/2 ≥ (10 a - 1)/12` contradicts `12 p ≤ 10 a - 1`.
  linarith

/-- Reflection excludes type `(1,2)` on the wedge. -/
theorem not_donorType_one_two_wedge (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a ≤ 23 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 1 2 := by
  exact not_donorType_one_two_reflection hP h420 hB ha₁ (by linarith) hβ

/-- **The ternary path on the wedge.** A donor of type `(3,1)` with `3 ∣ x_n` has its word
`7 D_n` straddle `n`; otherwise `(a, β)` lies in a box of the ternary wedge cover, whose ternary
phase-path bound is below `1/10`. -/
theorem not_donorType_three_one_wedge (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a ≤ 23 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 3 1 := by
  intro hType
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, -, hq⟩ := donorType_bounds hP (by linarith) (by linarith) hp₀ hType hβ
  have h3 : ∀ᶠ n in U, 3 ∣ n := h420.mono fun n hn => dvd_trans (by norm_num) hn
  have hn0 : ∀ᶠ n in U, ((n : ℕ) : ZMod 3) = 0 :=
    h3.mono fun n hn => (ZMod.natCast_eq_zero_iff n 3).mpr hn
  have hw (h : ℕ) (hh : 2 ≤ h)
      (hcl : ∀ᶠ n in U, ((n : ℕ) : ZMod 3) = ((h * leastPositive (S n) + 0 : ℕ) : ZMod 3)) :=
    donorWord_omitted hP (by linarith) (by linarith) hp₀ hType hβ (h := h) (γ := 0)
      (by omega) (Eventually.of_forall fun n => (S n).zero_mem)
      (tendsto_const_nhds.congr fun n => by simp) hcl
  push_cast at hlo
  set p := P ((1 - 4 * a) / 3)
  have hmass : (1 : ℝ) / 84 < p := by linarith
  by_cases h3x : ∀ᶠ n in U, 3 ∣ leastPositive (S n)
  · -- The word `7 D_n` lies on `3ℤ ∋ n` and straddles `n`.
    have h7 := hw 7 (by norm_num) (by
      filter_upwards [hn0, h3x] with n hn hx
      rw [hn, add_zero, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ 3).mpr hx, mul_zero])
    push_cast at h7
    rcases h7 with h7 | h7 <;> linarith
  -- Scale the residues by `ι = x_n⁻¹`.
  obtain ⟨r, hr⟩ : ∃ r : ZMod 3, ∀ᶠ n in U, (leastPositive (S n) : ZMod 3) = r := by
    by_contra hnone
    push Not at hnone
    obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr hnone).exists
    exact hn _ rfl
  have hr0 : r ≠ 0 := fun h0 => h3x (hr.mono fun n hn =>
    (ZMod.natCast_eq_zero_iff _ 3).mp (hn.trans h0))
  have hinv : ∀ r : ZMod 3, r ≠ 0 → r⁻¹ * r = 1 := by decide +kernel
  have hunit : IsUnit r⁻¹ := ⟨⟨r⁻¹, r, hinv r hr0, by rw [mul_comm]; exact hinv r hr0⟩, rfl⟩
  have hι : ∀ᶠ n in U, r⁻¹ * (leastPositive (S n) : ZMod 3) = 1 :=
    hr.mono fun n hn => by rw [hn]; exact hinv r hr0
  have hf : ∀ᶠ n in U, r⁻¹ * (((donor (S n) n).sup id : ℕ) : ZMod 3) = 1 := by
    filter_upwards [donor_extrema (donorCard_tendsto hP (by linarith) (by linarith)) hp₀,
      hType, hι] with n hn hT hιn
    rw [LabeledPath.donor_cast hn.2.1 hT.1]
    exact hιn
  -- The word `6 D_n` gives `Z₆ ≤ 1`.
  have h6 := hw 6 (by norm_num) (by
    filter_upwards [hn0] with n hn
    rw [hn, add_zero, Nat.cast_mul, show ((6 : ℕ) : ZMod 3) = 0 by decide, zero_mul])
  push_cast at h6
  have hZ6 : 2 * a + 4 * β + 6 * p ≤ 1 := by rcases h6 with h6 | h6 <;> linarith
  have hmin : ((Wedge.minMass : ℚ) : ℝ) = 1 / 84 := by norm_num [Wedge.minMass]
  obtain ⟨B, ha0, ha1, hb0, hb1, hbelow⟩ := A4WedgeTernary.ternary_cover (a := a) (β := β)
    ⟨ha₁, ha₂, by rw [hmin]; linarith, by rw [hmin]; linarith⟩
  have hcut : ((Cert11A.ternary.cutoff : ℚ) : ℝ) = 59 / 140 := by
    norm_num [Cert11A.ternary, Cert11A.donorPath, Wedge.cutoff]
  have : NeZero Cert11A.ternary.labels := ⟨by decide⟩
  have hlt := LabeledPath.lt_of_below (Φ := Cert11A.ternary) (ι := r⁻¹) hP
    (h420.mono fun n hn => dvd_trans (by decide) hn) (by rw [hcut]; norm_num) (by linarith)
    hβ (by linarith) (by rw [hcut]; linarith) hunit
    (hι.mono fun n hn => hn.trans Int.cast_one.symm)
    (hf.mono fun n hn => hn.trans Int.cast_one.symm)
    ha0 ha1 hb0 hb1 (fun χ y hy => LabeledPath.inHost hP (by linarith) (by linarith) hp₀ hType
      hβ h3 (by norm_num) hunit (hι.mono fun n hn => hn.trans Nat.cast_one.symm)
      (by norm_num [Wedge.cutoff]) ha0 ha1 hb0 hb1 (by rw [hmin]; exact hmass) hy) hbelow
  rw [hcut] at hlt
  push_cast at hlt
  linarith

/-- **The donor types left on the wedge.** At `u = 59/140`, `B = 1/10` on eventual multiples
of 420 with excess and `7/60 ≤ a ≤ 23/196`, a donor of eventual type `(d, j)` is `(2,2)` or
has `d = 1` and `3 ≤ j ≤ 5`. -/
theorem donorType_wedge (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : 1 / 10 < P (59 / 140)) (ha₁ : 7 / 60 ≤ a) (ha₂ : a ≤ 23 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) {d j : ℕ}
    (hType : DonorType U S d j) :
    (d = 2 ∧ j = 2) ∨ (d = 1 ∧ 3 ≤ j ∧ j ≤ 5) := by
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨hd, hj, hlo, -, hq⟩ := donorType_bounds hP (by linarith) (by linarith) hp₀ hType hβ
  -- Packing: `d j / 84 < d j p ≤ w ≤ (1 - 7a)/3 ≤ 11/180`.
  have hdj : d * j ≤ 5 := by
    have hpos : (0 : ℝ) < d * j := by positivity
    have := mul_lt_mul_of_pos_left (show 1 / 84 < P ((1 - 4 * a) / 3) by linarith) hpos
    have : ((d * j : ℕ) : ℝ) < 6 := by push_cast; linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hd5 : d ≤ 5 := le_trans (Nat.le_mul_of_pos_right d hj) hdj
  have hj5 : j ≤ 5 := le_trans (Nat.le_mul_of_pos_left j hd) hdj
  interval_cases d <;> interval_cases j <;> simp only [Nat.reduceMul] at hdj <;>
    try omega
  · exact absurd hType (not_donorType_one_one hP h420 hB (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hβ)
  · exact absurd hType (not_donorType_one_two_wedge hP h420 hB ha₁ ha₂ hβ)
  · exact absurd hType (not_donorType_two_one_wedge hP h420 hB ha₁ ha₂ hβ)
  · exact absurd hType (not_donorType_three_one_wedge hP h420 hB ha₁ ha₂ hβ)
  · exact absurd hType (not_donorType_four_one hP h420 hB (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hβ)
  · exact absurd hType (not_donorType_five_one_wedge hP h420 hB ha₁ ha₂ hβ)

end Erdos361.A4
