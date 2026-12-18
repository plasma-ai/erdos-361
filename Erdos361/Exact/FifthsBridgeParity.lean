module

public import Erdos361.UpperBound.General.JoinLabeledPath
public import Erdos361.Certificates.Parity59.Cover
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.JoinPeriods
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public import Erdos361.Exact.FifthsBridgeStrips
public import Erdos361.Exact.FifthsBridgeHost
import Erdos361.UpperBound.General.JoinParity

/-! # Exclusion of the even donor -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared PhaseCounting Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem fifths_bridge_parity (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : P (59 / 140) = 1 / 10) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a < 37 / 280) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 2 1 := by
  classical
  intro hType
  have hl := hP.le_atTop
  have ha₀ : 0 < a := by linarith
  obtain ⟨-, hL0, hp⟩ := fifths_bridge_join_entry hP h420 hB (by linarith) (by linarith) (by linarith)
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
  have hF : 1 / 84 + (59 / 140 - t) / 2 ≤ p := by linarith
  -- Below `117/980` the mass bound contradicts `12 p ≤ 10 a - 1`.
  rcases lt_or_ge a (117 / 980) with hlow | hlow
  · linarith
  rcases lt_or_ge (17 / 140) a with hhigh | hmid
  · -- The word `2 D_n` supplies a forbidden period of scale `σ - a`.
    obtain ⟨z, hz, hzY⟩ := exists_donorWord_two hP ha₀ (by linarith) hp₀ hType hβ
      (Y := 59 / 140 - a) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    exact not_period_of_excess hP h420 (show (59 / 140 - a) / 3 < P (59 / 140) by linarith) hz hzY (by linarith) (by linarith) (by linarith)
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
    (fun χ y hy => LabeledPath.fifths_bridge_host hP ha₀ (by linarith) hp₀ hType hβ h2 (ZMod.val_lt r)
      isUnit_one he (by norm_num [Wedge.cutoff]) (by rw [hbox.1]; linarith)
      (by rw [hbox.2.1]; linarith) (by rw [hbox.2.2.1]; linarith) (by rw [hbox.2.2.2]; linarith)
      (by rw [hmass]; linarith) hy)
    (Parity59.parity_below (ZMod.val_lt r))
  rw [hcut] at hlt
  push_cast at hlt
  linarith

end Erdos361.Reciprocal
