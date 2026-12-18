module

public import Erdos361.Exact.OuterProfileData
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Positivity

/-! # Shapes of the full progressions on the outer bands -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {k : ℕ}

/-- At the baseline the multiples of k+2 would give strictly more mass
if k+2 did not divide the target. -/
private theorem outer_large_dvd (D : OuterProfileData U S P a s k)
    (hm : P s = bandBaseline k) : ∀ᶠ n : ℕ in U, k + 2 ∣ n := by
  by_contra hd
  have hmul := D.hmul (k + 2) le_rfl (by omega) (Ultrafilter.eventually_not.mpr hd)
  rw [hm, bandBaseline, Nat.cast_add, Nat.cast_ofNat, ← div_div] at hmul
  exact D.hl.not_ge ((div_le_div_iff_of_pos_right (by positivity : 0 < (k : ℝ) + 2)).mp hmul)

/-- The active interval starts at the least scale. -/
theorem outer_large_active (D : OuterProfileData U S P a s k) (h : bandJoin k ≤ s)
    (hm : P s = s - 1 / ((k : ℝ) + 1)) (ha : a = 1 / ((k : ℝ) + 1)) :
    OuterProfileShape U S P s k :=
  Or.inl ⟨h, hm, Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ ha.ge⟩

/-- When the largest prefix member tends to the upper endpoint of the
plateau, the entire mass is between the two reciprocal endpoints. -/
theorem outer_large_plateau (D : OuterProfileData U S P a s k) (h : s ≤ bandJoin k)
    (hm : P s = bandBaseline k) (ha : a = 1 / ((k : ℝ) + 2)) {y : ℕ → ℕ}
    (hb : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 (1 / ((k : ℝ) + 1))))
    (hy : ∀ᶠ n in U, ∀ x ∈ prefixMembers (S n) ⌊s * n⌋₊, x ≤ y n) :
    OuterProfileShape U S P s k := by
  refine Or.inr (Or.inl ⟨h, outer_large_dvd D hm, hm, ?_⟩)
  rw [Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ ha.ge,
    sub_zero, ← hm]
  refine le_antisymm (Shared.profile_monotone D.hP.toIsProfile D.hl.le) ?_
  apply le_of_tendsto_of_tendsto (D.hP.tendsto s)
    (Shared.profileAlongCutoffs U S P D.hP.toIsProfile y _ hb)
  filter_upwards [hy] with n hn
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Nat.cast_le.mpr
  rw [← card_prefixMembers, ← card_prefixMembers]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨⟨hx1, _⟩, hxS⟩ := mem_prefixMembers.mp hx
  exact mem_prefixMembers.mpr ⟨⟨hx1, hn x hx⟩, hxS⟩

/-- At the join, a full progression of odd terms has twice the baseline
as its scaled odd-label mass. Its first term is at the lower endpoint. -/
theorem outer_large_odd (D : OuterProfileData U S P a s k) (h : s = bandJoin k)
    (hm : P s = bandBaseline k) (ha : a = 1 / ((k : ℝ) + 2)) (hk : 2 ∣ k)
    (hodd : ∀ᶠ n in U, ∀ x ∈ prefixMembers (S n) ⌊s * n⌋₊, Odd x) :
    OuterProfileShape U S P s k := by
  have hs : 0 ≤ s := D.ha.trans D.hs
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs 2
  have hzero : μ 0 = 0 := by
    apply le_antisymm _ (labelMass_nonneg hL 0)
    by_contra! hpos
    obtain ⟨x, hx, _⟩ := hL.least 0 hpos
    obtain ⟨n, hxn, hn⟩ := (hx.and hodd).exists
    obtain ⟨hx1, hxN, hxS, hx0⟩ := mem_labelMembers.mp hxn.1
    obtain ⟨m, hm⟩ := hn _ (mem_prefixMembers.mpr ⟨⟨hx1, hxN⟩, hxS⟩)
    have := (ZMod.natCast_eq_zero_iff (x n) 2).mp hx0
    omega
  have hmass : μ 1 = 2 * bandBaseline k := by
    have hsum := sum_labelMass D.hP.toIsProfile hL
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, hm] at hsum
    simpa [hzero] using hsum
  have hpos : 0 < μ 1 := by rw [hmass, bandBaseline]; positivity
  have hfirst := (labelPacking (by decide : 0 < 2) D.hP hs hL hpos).2
  exact Or.inr (Or.inr (Or.inr (Or.inr
    ⟨h, hk, outer_large_dvd D hm, hm, μ, lam, hL, hmass, ha.ge.trans hfirst⟩)))

end Erdos361.Reciprocal
