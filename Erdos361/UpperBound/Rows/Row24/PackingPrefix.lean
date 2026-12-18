module

public import Erdos361.UpperBound.Rows.Row24.PackingRows
import Erdos361.Reciprocal.LevGrowth
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Row 24: actual extrema of the short packing donor -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row24

open Shared

/-- The positive packing donor with the actual greatest prefix member and both Lev span bounds. -/
structure PackingPrefix (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a t : ℝ)
    extends A10.PrefixDonor U S P a t where
  top : ℕ → ℕ
  top_limit : Tendsto (fun n => (top n : ℝ) / n) U (𝓝 b)
  members : ∀ᶠ n in U,
    leastPositive (S n) ∈ prefixMembers (S n) ⌊t * n⌋₊ ∧
    top n ∈ prefixMembers (S n) ⌊t * n⌋₊ ∧
    prefixMembers (S n) ⌊t * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (top n)
  step_const : ∀ᶠ n in U, differenceStep (prefixMembers (S n) ⌊t * n⌋₊)
    (leastPositive (S n)) = d
  span_hi : b - a ≤ (d : ℝ) * (k + 1) * P t

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- Extract the packing donor and its actual top from the same finite prefix. -/
theorem exists_packingPrefix (hP : StandingProfile U S P a) (ht : 0 ≤ t)
    (hp : 0 < P t) : Nonempty (PackingPrefix U S P a t) := by
  obtain ⟨y, b, hab, hb, hmass, hy, hw, hext⟩ := exists_prefixTop hP ht hp
  let X (n : ℕ) := prefixMembers (S n) ⌊t * n⌋₊
  let lo (n : ℕ) := leastPositive (S n)
  obtain ⟨d, k, r, hd, hk, -, -, hdata, hspan, hspan', hmem, hlim⟩ := levLimitingBlock U X lo y
    (P t) a (b - a) hP.le_atTop hext (hP.tendsto _) hp hP.scale hw
  let γ (n : ℕ) := levEndpoint ((y n - lo n) / d) (X n).card
  let L (h n : ℕ) := h * lo n + d * γ n
  let R (h n : ℕ) : ℝ := (h * y n : ℕ) - (d * γ n : ℕ)
  have hclass : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ≤ ⌊t * n⌋₊ →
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
theorem PackingPrefix.actualPeriod (D : PackingPrefix U S P a t) (ha : 0 < a) : IsActualPeriod U S D.top D.b :=
  ⟨D.members.mono (fun _ hn => (mem_prefixMembers.mp hn.2.1).2), D.top_limit, ha.trans_le D.b_ge⟩

end Erdos361.Row24
