module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Z2
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Rows.T7.Shadow
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Class masses for the large donor boxes of Row 4 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row4

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The classwise prefix limits for the donor's difference step. -/
theorem exists_classMass (hP : IsProfile U S P) {d : ℕ} [NeZero d] :
    ∃ Q : ZMod d → ℝ → ℝ,
      (∀ q (t : ℝ), Tendsto (fun n => ((labelMembers (S n) ⌊t * n⌋₊ d q).card : ℝ) / n) U (𝓝 (Q q t))) ∧
      ∀ t, P t = ∑ q : ZMod d, Q q t := by
  classical
  have hQex (q : ZMod d) (t : ℝ) : ∃ L : ℝ, Tendsto
      (fun n => ((labelMembers (S n) ⌊t * n⌋₊ d q).card : ℝ) / n) U (𝓝 L) := by
    have hbd (n : ℕ) : ((labelMembers (S n) ⌊t * n⌋₊ d q).card : ℝ) / n ≤ max 0 t := by
      have hsub : labelMembers (S n) ⌊t * n⌋₊ d q ⊆ prefixMembers (S n) ⌊t * n⌋₊ := by
        intro z hz
        obtain ⟨h₁, h₂, h₃, _⟩ := Erdos361.mem_labelMembers.mp hz
        exact mem_prefixMembers.mpr ⟨⟨h₁, h₂⟩, h₃⟩
      have hcard : ((labelMembers (S n) ⌊t * n⌋₊ d q).card : ℝ) / n ≤ prefixDensity (S n) n t := by
        rw [prefixDensity, ← card_prefixMembers]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg n)
      rcases le_total t 0 with ht | ht
      · rw [prefixDensity_of_nonpos _ _ ht] at hcard
        exact hcard.trans (le_max_left _ _)
      · exact hcard.trans ((prefixDensity_le _ _ ht).trans (le_max_right _ _))
    obtain ⟨L, -, -, hL⟩ := boundedTendsto U _ 0 (max 0 t)
      (Eventually.of_forall fun n => ⟨by positivity, hbd n⟩)
    exact ⟨L, hL⟩
  choose Q hQ using hQex
  refine ⟨Q, hQ, fun t => ?_⟩
  refine tendsto_nhds_unique (hP.tendsto t)
    ((tendsto_finsetSum Finset.univ fun q _ => hQ q t).congr fun n => ?_)
  simp only [prefixDensity, ← Finset.sum_div, ← Nat.cast_sum, sum_labelMembers_card]

/-- Reflecting a window into a filled Lev interval forces its compatible class mass to vanish.
The count uses inward cutoffs and therefore also applies at equality in either endpoint gate. -/
theorem classMass_le_of_block (hP : StandingProfile U S P a) {d h k : ℕ} (hd : 0 < d)
    {ρ r : ZMod d} {Q : ℝ → ℝ} {A Z l u : ℝ}
    (hQ : ∀ t : ℝ, Tendsto (fun n => ((labelMembers (S n) ⌊t * n⌋₊ d r).card : ℝ) / n) U (𝓝 (Q t)))
    (hfill : ∀ L R : ℝ, A < L → R < Z → ∀ᶠ n : ℕ in U, ∀ z : ℕ,
      (z : ZMod d) = h * ρ → L * n ≤ z → (z : ℝ) ≤ R * n → z ∈ S n)
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * r + h * ρ)
    (hk : 0 < k) (h₁ : 1 - Z ≤ k * l) (h₂ : k * u ≤ 1 - A) (hu : k * u ≤ 1) :
    Q u ≤ Q l := by
  have hcount (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in U, ((labelMembers (S n) ⌊(u - ε) * n⌋₊ d r).card : ℝ) -
        (labelMembers (S n) ⌊(l + ε) * n⌋₊ d r).card ≤ (0 + ε) * n := by
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hkε := mul_pos hkR hε
    have hblock := hfill (1 - k * (u - ε)) (1 - k * (l + ε))
      (by linarith only [h₂, hkε]) (by linarith only [h₁, hkε])
    filter_upwards [hblock, hres, hP.omits] with n hn hmod hnot
    have hsub : labelMembers (S n) ⌊(u - ε) * n⌋₊ d r ⊆
        labelMembers (S n) ⌊(l + ε) * n⌋₊ d r := by
      intro z hz
      obtain ⟨hz₁, hzupper, hzS, hzmod⟩ := Erdos361.mem_labelMembers.mp hz
      refine Erdos361.mem_labelMembers.mpr ⟨hz₁, ?_, hzS, hzmod⟩
      by_contra! hzlower
      have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hzU := mul_le_mul_of_nonneg_left (T7.le_of_le_floor hz₁ hzupper) hkR.le
      have hzL := mul_le_mul_of_nonneg_left (Nat.lt_of_floor_lt hzlower).le hkR.le
      have hkn : k * z ≤ n := by
        have h := mul_le_mul_of_nonneg_right
          (show (k : ℝ) * (u - ε) ≤ 1 by linarith only [hu, hkε]) hnR
        have hzN : (k : ℝ) * z ≤ n := by linarith only [hzU, h]
        exact_mod_cast hzN
      have hz' := hn (n - k * z) (by rw [Nat.cast_sub hkn, Nat.cast_mul, hzmod, hmod]; ring)
        (by rw [Nat.cast_sub hkn, Nat.cast_mul]; linarith only [hzU])
        (by rw [Nat.cast_sub hkn, Nat.cast_mul]; linarith only [hzL])
      have hkz : k * z ∈ S n := by simpa using (S n).nsmul_mem hzS k
      exact hnot (by simpa only [Nat.sub_add_cancel hkn] using (S n).add_mem hz' hkz)
    have hle : ((labelMembers (S n) ⌊(u - ε) * n⌋₊ d r).card : ℝ) ≤
        (labelMembers (S n) ⌊(l + ε) * n⌋₊ d r).card := by exact_mod_cast Finset.card_le_card hsub
    rw [zero_add]
    exact (sub_nonpos.mpr hle).trans (mul_nonneg hε.le (Nat.cast_nonneg n))
  have h := A2.classMass_sub_le hd hQ hP.le_atTop hcount
  rw [mul_zero] at h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (Nat.cast_pos.mpr hd))

end Erdos361.Row4
