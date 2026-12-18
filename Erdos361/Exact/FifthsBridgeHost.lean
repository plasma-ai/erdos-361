module

public import Erdos361.Certificates.Cert11A.Donor
public import Erdos361.Certificates.Cert11A.Phase
public import Erdos361.UpperBound.General.JoinPhasePath
import Erdos361.Certificates.Cert11A.Sound
import Erdos361.UpperBound.Shared.DonorPacking
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public import Erdos361.UpperBound.General.JoinLabeledPath

/-! # The path bounds allow equality in the donor mass -/

@[expose] public section

open Filter Topology

namespace Erdos361.LabeledPath

open Shared PhaseCounting Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem fifths_bridge_host (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
    (hp : 0 < P ((1 - 4 * a) / 3)) {d : ℕ} (hType : DonorType U S d 1) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β))
    (hd : ∀ᶠ n in U, d ∣ n) {e : ℕ} (hed : e < d) {ι : ZMod d} (hι : IsUnit ι)
    (he : ∀ᶠ n in U, ι * (leastPositive (S n) : ZMod d) = e) {N : ℕ} {σ c : ℚ}
    (hσ : (0 : ℝ) ≤ σ) {B : Wedge.Box} (ha0 : (B.a0 : ℝ) ≤ a) (ha1 : a ≤ B.a1)
    (hb0 : (B.b0 : ℝ) ≤ β) (hb1 : β ≤ B.b1) (hc : (c : ℝ) ≤ P ((1 - 4 * a) / 3))
    {χ : ZMod d} {y : ℝ} (hy : MemberLimit U S σ ι χ y) :
    (Cert11A.donorPath d N e σ c).InHost B χ.val y := by
  classical
  have : NeZero d := ⟨by omega⟩
  obtain ⟨z, hz, hzy⟩ := hy
  -- Members lie at or above `x_n`.
  have hleast : ∀ᶠ n in U, leastPositive (S n) ≤ z n := hz.mono fun n hn => by
    obtain ⟨⟨h1, -⟩, hS⟩ := mem_prefixMembers.mp hn.1
    exact Nat.sInf_le ⟨h1, hS⟩
  -- A member below `q` is a donor element.
  have hdonor (hq : y < (1 - 4 * a) / 3) : ∀ᶠ n in U, z n ∈ donor (S n) n := by
    filter_upwards [hz, hleast, hzy.eventually_lt (donorUpperCutoff_tendsto hP.le_atTop
      hP.scale ha) hq, hP.le_atTop (eventually_gt_atTop 0)] with n hn hle hlt hpos
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_lt_div_iff_of_pos_right hpos'] at hlt
    unfold donor
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle, by exact_mod_cast hlt.le⟩,
      (mem_prefixMembers.mp hn.1).2⟩
  refine ⟨?_, ?_, fun code l r hcode => ?_⟩
  · have : a ≤ y := le_of_tendsto_of_tendsto hP.scale hzy (hleast.mono fun n hn =>
      div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg n))
    linarith
  · refine le_of_tendsto hzy ?_
    filter_upwards [hz, hP.le_atTop (eventually_gt_atTop 0)] with n hn hpos
    obtain ⟨⟨-, hE⟩, -⟩ := mem_prefixMembers.mp hn.1
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    calc (z n : ℝ) ≤ (⌊(σ : ℝ) * (n : ℝ)⌋₊ : ℕ) := by exact_mod_cast hE
      _ ≤ σ * n := Nat.floor_le (by positivity)
  rintro ⟨h₁, h₂⟩
  simp only [Cert11A.donorPath, Cert11A.donorHole] at hcode
  by_cases hc0 : code = 0
  · -- The donor gap: members below `q` are donor elements, of label `e` and at most `β_n`.
    simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcode
    obtain ⟨hl, rfl⟩ := hcode
    have hq : y < (1 - 4 * a) / 3 := by
      push_cast at h₂
      linarith
    by_cases hχ : χ.val = e
    · simp only [hχ, ↓reduceIte] at hl
      subst hl
      have : y ≤ β := le_of_tendsto_of_tendsto hzy hβ ((hdonor hq).mono fun n hn =>
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.le_sup (f := id) hn)
          (Nat.cast_nonneg n))
      linarith
    · obtain ⟨n, hzn, hD, hT, hen⟩ := (hz.and ((hdonor hq).and (hType.and he))).exists
      have : χ = e := by rw [← hzn.2, donor_cast hD hT.1, hen]
      exact hχ (by rw [this, ZMod.val_cast_of_lt hed])
  · -- The words `h D_n + k z_n` with `h e + k χ ≡ 0 (mod d)` do not straddle `n`.
    simp only [hc0, ↓reduceIte] at hcode
    split_ifs at hcode with hcd
    simp only [Option.some.injEq, Prod.mk.injEq] at hcode
    obtain ⟨rfl, rfl⟩ := hcode
    obtain ⟨h, hh⟩ : ∃ h, h = 2 + (code - 1) / 8 := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = 1 + (code - 1) % 8 := ⟨_, rfl⟩
    rw [← hh, ← hk] at h₁ h₂ hcd
    have hk1 : 1 ≤ k := by omega
    have hh2 : 2 ≤ h := by omega
    have hcl : ((h * e + k * χ.val : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ d).mpr (Nat.dvd_of_mod_eq_zero hcd.2)
    push_cast at hcl
    rw [ZMod.natCast_zmod_val] at hcl
    have hw := donorWord_omitted hP ha₀ ha hp hType hβ (h := h) (by omega)
      (g := fun n => k * z n) (γ := k * y)
      (hz.mono fun n hn => by simpa using (S n).nsmul_mem (mem_prefixMembers.mp hn.1).2 k)
      ((hzy.const_mul (k : ℝ)).congr fun n => by push_cast; ring) (by
        filter_upwards [hd, hz, he] with n hn hzn hen
        rw [(ZMod.natCast_eq_zero_iff _ d).mpr hn]
        push_cast
        have : ι * (h * (leastPositive (S n) : ZMod d) + k * (z n : ZMod d)) = 0 := by
          linear_combination (h : ZMod d) * hen + (k : ZMod d) * hzn.2 + hcl
        exact (hι.mul_right_eq_zero.mp this).symm)
    simp only [Cert11A.donorUpper, Cert11A.donorLower] at h₁ h₂
    push_cast at h₁ h₂ hw
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [div_lt_iff₀ hk'] at h₁
    rw [lt_div_iff₀ hk'] at h₂
    have h2 : (0 : ℝ) ≤ h - 2 := by
      have : (2 : ℝ) ≤ h := by exact_mod_cast hh2
      linarith
    have m₁ := mul_le_mul_of_nonneg_left ha1 h2
    have m₂ := mul_le_mul_of_nonneg_left hb0 h2
    have m₃ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    rcases hw with hw | hw <;> nlinarith

end Erdos361.LabeledPath
