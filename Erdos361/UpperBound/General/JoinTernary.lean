module

public import Erdos361.UpperBound.General.JoinLabeledPath
public import Erdos361.Certificates.Cert11A.Cover
import Erdos361.UpperBound.Shared.DonorPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The ternary path at the join

Phase counting with labels modulo `3` excludes the donor type `(3, 1)` at the join. If
`3 ∣ x_n`, the word `7 D_n` lies on `3ℤ ∋ n` and straddles `n`. Otherwise the residues are
scaled by `ι = x_n⁻¹`, so that `x_n` and every donor element have label `1` and `n` has label
`0`. The word `6 D_n` gives `Z₆ ≤ 1`, which with `w ≥ 3p` puts `(a, β)` in the range covered by
`Cert11A`. The ternary path is `Cert11A.donorPath 3 2 1`, so `LabeledPath.inHost` gives its
hosts, and `LabeledPath.lt_of_below` gives `P(59/140) < 1/10` for `23/196 ≤ a < 17/140`. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared PhaseCounting Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The ternary path at the join.** At `σ = 59/140`, `B = 1/10` on eventual multiples of 420
with excess and `23/196 ≤ a < 17/140`, the donor is not of type `(3, 1)`. -/
theorem not_donorType_three_one_phase (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 23 / 196 ≤ a)
    (ha₂ : a < 17 / 140) {β : ℝ}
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
  obtain ⟨B, ha0, ha1, hb0, hb1, hbelow⟩ := Cert11A.ternary_cover (a := a) (β := β)
    ⟨ha₁, ha₂.le, by rw [hmin]; linarith, by rw [hmin]; linarith⟩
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

end Erdos361
