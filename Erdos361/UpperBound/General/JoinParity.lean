module

public import Erdos361.UpperBound.General.JoinLabeledPath
public import Erdos361.Certificates.Parity59.Cover
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.JoinPeriods
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The parity path at the join

The terminal proof at `59/140` excludes the donor type `(2, 1)` on `[23/196, 25/196]`. Every
even word `h D_n` lies on the even lattice, which contains `n`. The word `8 D_n` gives
`A₈ ≥ 1` and `6 D_n` gives `Z₆ ≤ 1`, so `12 p ≤ 10 a - 1`. Then `4 D_n` fills the even lattice
across the reflection of the shell `(t n, u n]`, so no even member lies in the shell, and the
shell's vacancy is at least half its length: `p > F(a) = c₀ + (u - t)/2`.

- For `a ≤ 117/980`, `F(a) ≥ (10 a - 1)/12` contradicts `12 p ≤ 10 a - 1`.
- For `a ≥ 17/140`, the word `2 D_n` contains members of scale `u - a ≤ 3/10`, a forbidden
  period (`not_period_of_excess`).
- Between, `(a, β)` lies in the box of the parity path `Parity59.parity e`, where `e` is the
  parity of `x_n`, and `LabeledPath.lt_of_below` gives `P(u) < 1/10`.
-/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared PhaseCounting Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The word `2 D_n` fills its class.** For a donor of type `(d, 1)` with mass `p`, every
scale `Y > 2a` strictly between the limiting ends `2β - 2dp` and `2a + 2dp` of the word
`2 D_n` is the limiting scale of members of `S_n`. -/
theorem exists_donorWord_two (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
    (hp : 0 < P ((1 - 4 * a) / 3)) {d : ℕ} (hType : DonorType U S d 1) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) {Y : ℝ}
    (h2a : 2 * a < Y) (hA : 2 * β - 2 * d * P ((1 - 4 * a) / 3) < Y)
    (hZ : Y < 2 * a + 2 * d * P ((1 - 4 * a) / 3)) :
    ∃ z : ℕ → ℕ, (∀ᶠ n in U, z n ∈ S n) ∧ Tendsto (fun n => (z n : ℝ) / n) U (𝓝 Y) := by
  classical
  obtain ⟨ρ, hd, -, hρ, -, -, hfill, hlim⟩ := donorLevBlock hP ha₀ ha hp hType hβ
  obtain ⟨hAlim, hZlim⟩ := hlim 2
  push_cast at hAlim hZlim
  have hl := hP.le_atTop
  -- The members: the greatest integer of the class of `2 x_n` up to `Y n`.
  set m := fun n : ℕ => ⌊Y * n⌋₊
  set z := fun n : ℕ => 2 * leastPositive (S n) + (m n - 2 * leastPositive (S n)) / d * d
  have hm : Tendsto (fun n => (m n : ℝ) / n) U (𝓝 Y) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left
      hl
  have hx₂ : Tendsto (fun n => ((2 * leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (2 * a)) :=
    (hP.scale.const_mul 2).congr fun n => by push_cast; ring
  have hm2 : ∀ᶠ n in U, 2 * leastPositive (S n) ≤ m n := by
    filter_upwards [hx₂.eventually_lt hm h2a, hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hn).le
  have hzY : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 Y) := by
    refine tendsto_div_of_abs_sub_le (K := d) hl ?_
    filter_upwards [hm2] with n hn
    have hq₁ := Nat.div_mul_le_self (m n - 2 * leastPositive (S n)) d
    have hq₂ := Nat.lt_div_mul_add (a := m n - 2 * leastPositive (S n)) (b := d) hd
    have h₁ : z n ≤ m n := by simp only [z]; omega
    have h₂ : m n + 1 ≤ z n + d := by simp only [z]; omega
    have hY0 : 0 ≤ Y := by linarith
    have hf₁ : (m n : ℝ) ≤ Y * n := Nat.floor_le (by positivity)
    have hf₂ : Y * n < m n + 1 := Nat.lt_floor_add_one _
    have h₁' : (z n : ℝ) ≤ m n := by exact_mod_cast h₁
    have h₂' : (m n : ℝ) + 1 ≤ z n + d := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  -- The word `2 D_n` contains them.
  refine ⟨z, ?_, hzY⟩
  filter_upwards [hfill 2 le_rfl, hρ, hAlim.eventually_lt hzY (by linarith),
    hzY.eventually_lt hZlim (by linarith), hl (eventually_gt_atTop 0)] with n hfn hρn hzA hzZ hpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  refine mem_of_mem_nsmul (fun x hx => (Finset.mem_filter.mp hx).2) (hfn (z n) ?_ ?_ ?_)
  · simp only [z]
    push_cast
    rw [hρn, ZMod.natCast_self]
    ring
  · exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hzA).le
  · have h := hzZ
    rw [← sub_div, div_lt_div_iff_of_pos_right hn', lt_sub_iff_add_lt] at h
    exact_mod_cast h.le

/-- **The parity path at the join (Terminal59).** At `σ = 59/140`, `B = 1/10` on eventual
multiples of 420 with excess and `23/196 ≤ a ≤ 25/196`, the donor is not of type `(2, 1)`. -/
theorem not_donorType_two_one_join (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 23 / 196 ≤ a)
    (ha₂ : a ≤ 25 / 196) {β : ℝ}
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
  have hF : 1 / 84 + (59 / 140 - t) / 2 < p := by linarith
  -- Below `117/980` the mass bound contradicts `12 p ≤ 10 a - 1`.
  rcases le_or_gt a (117 / 980) with hlow | hlow
  · linarith
  rcases le_or_gt (17 / 140) a with hhigh | hmid
  · -- The word `2 D_n` supplies a forbidden period of scale `σ - a`.
    obtain ⟨z, hz, hzY⟩ := exists_donorWord_two hP ha₀ (by linarith) hp₀ hType hβ
      (Y := 59 / 140 - a) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    exact not_period_of_excess hP h420 hB hz hzY (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  -- The parity `e` of `x_n`, and the box of the parity path.
  obtain ⟨r, hr⟩ : ∃ r : ZMod 2, ∀ᶠ n in U, (leastPositive (S n) : ZMod 2) = r := by
    by_contra hnone
    push Not at hnone
    obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr hnone).exists
    exact hn _ rfl
  have he : ∀ᶠ n in U, (1 : ZMod 2) * (leastPositive (S n) : ZMod 2) = (r.val : ℕ) :=
    hr.mono fun n hn => by rw [one_mul, hn, ZMod.natCast_zmod_val]
  have hf : ∀ᶠ n in U, (1 : ZMod 2) * (((donor (S n) n).sup id : ℕ) : ZMod 2) = (r.val : ℕ) := by
    filter_upwards [donor_extrema (donorCard_tendsto hP ha₀ (by linarith)) hp₀, hType, he]
      with n hn hT hen
    rw [LabeledPath.donor_cast hn.2.1 hT.1]
    exact hen
  have hbox : (Parity59.box.a0 : ℝ) = 117 / 980 ∧ (Parity59.box.a1 : ℝ) = 17 / 140 ∧
      (Parity59.box.b0 : ℝ) = 1 / 6 ∧ (Parity59.box.b1 : ℝ) = 128 / 735 := by
    norm_num [Parity59.box]
  have hmass : ((Parity59.parityMass : ℚ) : ℝ) = 13 / 840 := by norm_num [Parity59.parityMass]
  have hcut : (((Parity59.parity r.val).cutoff : ℚ) : ℝ) = 59 / 140 := by
    norm_num [Parity59.parity, Cert11A.donorPath, Wedge.cutoff]
  have hlab : (Parity59.parity r.val).labels = 2 := rfl
  have : NeZero (Parity59.parity r.val).labels := ⟨by rw [hlab]; norm_num⟩
  have hlt := LabeledPath.lt_of_below (Φ := Parity59.parity r.val) (ι := 1) hP
    (h420.mono fun n hn => dvd_trans (by rw [hlab]; norm_num) hn) (by rw [hcut]; norm_num) ha₀
    hβ (by linarith) (by rw [hcut]; linarith) isUnit_one
    (he.mono fun n hn => hn.trans (Int.cast_natCast _).symm)
    (hf.mono fun n hn => hn.trans (Int.cast_natCast _).symm)
    (by rw [hbox.1]; linarith) (by rw [hbox.2.1]; linarith) (by rw [hbox.2.2.1]; linarith)
    (by rw [hbox.2.2.2]; linarith)
    (fun χ y hy => LabeledPath.inHost hP ha₀ (by linarith) hp₀ hType hβ h2 (ZMod.val_lt r)
      isUnit_one he (by norm_num [Wedge.cutoff]) (by rw [hbox.1]; linarith)
      (by rw [hbox.2.1]; linarith) (by rw [hbox.2.2.1]; linarith) (by rw [hbox.2.2.2]; linarith)
      (by rw [hmass]; linarith) hy)
    (Parity59.parity_below (ZMod.val_lt r))
  rw [hcut] at hlt
  push_cast at hlt
  linarith

end Erdos361
