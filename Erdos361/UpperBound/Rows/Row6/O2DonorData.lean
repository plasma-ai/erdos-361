module

public import Erdos361.UpperBound.Anchors.A10.Donor
public import Erdos361.UpperBound.Rows.Row6.O1Purity
public import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.Reciprocal.LevGrowth
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The actual donor top and difference step on O2 -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

open Shared

/-- Above the limiting top of a donor of difference step below `8`, the prefix cannot lie in
one class modulo an index of at least `8`. -/
theorem smallStep_above_prefixTop {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b t : ℝ} (hP : StandingProfile U S P a) {y : ℕ → ℕ}
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b)) {d : ℕ} (hd : 1 ≤ d) (hd' : d < 8)
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊t * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊t * n⌋₊) (leastPositive (S n)) = d) :
    ∀ c : ℝ, b < c → O1SmallStep U S c := by
  intro c hc
  filter_upwards [hdata, hy.eventually (gt_mem_nhds hc), hP.le_atTop (eventually_gt_atTop 0)]
    with n hD htop hn
  intro e he hclass
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at htop
  have hed : e ∣ d := by
    rw [← hD.2]
    refine Finset.dvd_gcd fun z hz => ?_
    obtain ⟨⟨hz₀, -⟩, hzS⟩ := mem_prefixMembers.mp hz
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hD.1 hz)
    have hz' : z ≤ ⌊c * n⌋₊ := Nat.le_floor ((Nat.cast_le.mpr hhi).trans htop.le)
    exact (Nat.modEq_iff_dvd' hlo).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp
      (hclass z hzS hz₀ hz')).symm
  exact (not_le_of_gt hd') (he.trans (Nat.le_of_dvd hd hed))

/-- The positive O2 donor with the actual greatest prefix member and both Lev span bounds. -/
structure O2Donor (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ)
    extends A10.PrefixDonor U S P a (37 / 84 - 3 * a) where
  top : ℕ → ℕ
  top_limit : Tendsto (fun n => (top n : ℝ) / n) U (𝓝 b)
  members : ∀ᶠ n in U,
    leastPositive (S n) ∈ prefixMembers (S n) ⌊(37 / 84 - 3 * a) * n⌋₊ ∧
    top n ∈ prefixMembers (S n) ⌊(37 / 84 - 3 * a) * n⌋₊ ∧
    prefixMembers (S n) ⌊(37 / 84 - 3 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (top n)
  step_const : ∀ᶠ n in U, differenceStep (prefixMembers (S n) ⌊(37 / 84 - 3 * a) * n⌋₊)
    (leastPositive (S n)) = d
  span_hi : b - a ≤ (d : ℝ) * (k + 1) * P (37 / 84 - 3 * a)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Extract the O2 donor and its actual top from the same finite prefix. -/
theorem exists_o2Donor (hP : StandingProfile U S P a) (ht : 0 ≤ 37 / 84 - 3 * a)
    (hp : 0 < P (37 / 84 - 3 * a)) : Nonempty (O2Donor U S P a) := by
  obtain ⟨y, b, hab, hb, hmass, hy, hw, hext⟩ := exists_prefixTop hP ht hp
  let X (n : ℕ) := prefixMembers (S n) ⌊(37 / 84 - 3 * a) * n⌋₊
  let lo (n : ℕ) := leastPositive (S n)
  obtain ⟨d, k, r, hd, hk, -, -, hdata, hspan, hspan', hmem, hlim⟩ := levLimitingBlock U X lo y
    (P (37 / 84 - 3 * a)) a (b - a) hP.le_atTop hext (hP.tendsto _) hp hP.scale hw
  let γ (n : ℕ) := levEndpoint ((y n - lo n) / d) (X n).card
  let L (h n : ℕ) := h * lo n + d * γ n
  let R (h n : ℕ) : ℝ := (h * y n : ℕ) - (d * γ n : ℕ)
  have hclass : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ≤ ⌊(37 / 84 - 3 * a) * n⌋₊ →
      z ∈ S n → (z : ZMod d) = r := by
    filter_upwards [hdata] with n hn
    intro z hz₀ hz₁ hzS
    have hz : z ∈ X n := mem_prefixMembers.mpr ⟨⟨hz₀, hz₁⟩, hzS⟩
    have hdvd : d ∣ z - lo n := by
      rw [← hn.1]
      exact Finset.gcd_dvd hz
    have hz' := (ZMod.natCast_eq_zero_iff (z - lo n) d).mpr hdvd
    rw [Nat.cast_sub (leastPositive_le_of_mem_prefixMembers hz), hn.2.2, sub_eq_zero] at hz'
    exact hz'
  refine ⟨{
    toPrefixDonor := ⟨b, d, k, r, hab, hb, hmass.symm, hd, hk, hspan, hdata.mono (fun _ h => h.2.2),
      hclass, L, R, fun h => (hlim h).1, fun h => ?_, fun h hh => ?_⟩
    top := y
    top_limit := hy
    members := hext
    step_const := hdata.mono (fun _ h => h.1)
    span_hi := hspan' }⟩
  · simpa only [R, sub_div] using (hlim h).2
  · filter_upwards [hmem h hh] with n hn
    intro z hz hzL hzR
    have hzR' : z + d * γ n ≤ h * y n := by
      have hz' : (z : ℝ) + (d * γ n : ℕ) ≤ (h * y n : ℕ) := by dsimp [R] at hzR; linarith
      exact_mod_cast hz'
    obtain ⟨xs, -, hxs, rfl⟩ := Reciprocal.mem_repeatedSumset.mp (hn z hz hzL hzR')
    exact (S n).list_sum_mem fun x hx => (mem_prefixMembers.mp (hxs x hx)).2

/-- The donor top is an actual semigroup period. -/
theorem O2Donor.actualPeriod (D : O2Donor U S P a) (ha : 0 < a) : IsActualPeriod U S D.top D.b :=
  ⟨D.members.mono (fun _ hn => (mem_prefixMembers.mp hn.2.1).2), D.top_limit, ha.trans_le D.b_ge⟩

/-- A donor of difference step below eight excludes purity above its actual top. -/
theorem O2Donor.smallStep (D : O2Donor U S P a) (hP : StandingProfile U S P a) (hd : D.d < 8) :
    ∀ c : ℝ, D.b < c → O1SmallStep U S c :=
  smallStep_above_prefixTop hP D.top_limit D.d_pos hd (by
    filter_upwards [D.members, D.step_const] with n h₁ h₂
    exact ⟨h₁.2.2, h₂⟩)

end Erdos361.Row6
