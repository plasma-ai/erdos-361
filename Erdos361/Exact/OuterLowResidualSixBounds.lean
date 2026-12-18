module

public import Erdos361.Exact.OuterLowData
public import Erdos361.UpperBound.Outer.Bands.PhysicalRows
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Outer.Bands.Sampling
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Erdos361.UpperBound.Outer.LowBands.Band7Donor
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Passing the strict row estimates to the sixth and seventh joins -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
  {a s : ℝ} {k : ℕ}

/-- A single correction threshold suffices. If the last window violates
the reciprocal density bound, all rank witnesses eventually lie below
some fixed order. Otherwise every order can use that bound. -/
theorem outer_low_residual_cut (D : OuterProfileData U S P a s k) (ha : a < bandJoin k)
    {q : ℝ} (hq : q < bandBaseline k) :
    ∃ K : ℕ, 1 ≤ K ∧ q + bandJoin k / K < bandBaseline k ∧
      ∀ᶠ n : ℕ in U, ∀ d : ℕ, d ∣ leastPositive (S n) →
        k * ((rowResidues (S n) d ⌊bandJoin k * n⌋₊).card - 1) + 2 ≤ d →
        K ≤ d → P (bandJoin k) ≤ a / k + P (bandJoin k - a) := by
  have hbounded : ∃ M : ℕ, ∀ᶠ n : ℕ in U, ∀ d : ℕ, d ∣ leastPositive (S n) →
      k * ((rowResidues (S n) d ⌊bandJoin k * n⌋₊).card - 1) + 2 ≤ d →
      M ≤ d → P (bandJoin k) ≤ a / k + P (bandJoin k - a) := by
    by_cases h : ∀ M : ℕ, ∀ᶠ n : ℕ in U, ∃ d, M ≤ d ∧ d ∣ leastPositive (S n) ∧
        k * ((rowResidues (S n) d ⌊bandJoin k * n⌋₊).card - 1) + 2 ≤ d
    · have hk : 0 < k := lt_of_lt_of_le (by decide) D.hk
      exact ⟨0, Eventually.of_forall fun _ _ _ _ _ => profile_le_add_of_topCap D.hP hk ha D.hx h⟩
    obtain ⟨M, hM⟩ := not_forall.mp h
    exact ⟨M, (Ultrafilter.eventually_not.mpr hM).mono fun _ hn d hx hr hd =>
      (hn ⟨d, hd, hx, hr⟩).elim⟩
  obtain ⟨M, hM⟩ := hbounded
  obtain ⟨K, hK⟩ := exists_nat_gt (max (bandJoin k / (bandBaseline k - q)) M)
  have hMK : M < K := by exact_mod_cast (le_max_right _ _).trans_lt hK
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hj := (div_lt_iff₀ (sub_pos.mpr hq)).mp ((le_max_left _ _).trans_lt hK)
  refine ⟨K, by omega, ?_, hM.mono fun _ hn d hx hr hd => hn d hx hr (hMK.le.trans hd)⟩
  have hsmall : bandJoin k / K < bandBaseline k - q := by
    rw [div_lt_iff₀ hk, mul_comm]
    exact hj
  linarith only [hsmall]

/-- The correction proportional to the join fits inside the strict gap.
The remaining error is constant in the unscaled count. -/
theorem outer_low_residual_limit (D : OuterProfileData U S P a s k) {q : ℝ} {K : ℕ}
    (hq : q + bandJoin k / K < bandBaseline k)
    (hrows : ∀ᶠ n : ℕ in U,
      let x := leastPositive (S n)
      ∑ i ∈ Finset.range ⌊bandJoin k / ((x : ℝ) / n)⌋₊,
        correctedBandRowMass (S n) k n x ⌊bandJoin k * n⌋₊ K i ≤ q) : False := by
  apply hq.not_ge
  refine D.hj.trans (profile_le_of_eventually_card_le (C := K) D.hP.toIsProfile ?_)
  filter_upwards [D.hx, D.hP.le_atTop (eventually_gt_atTop 0), hrows] with n hx hn hsum
  let x := leastPositive (S n)
  let E := ⌊bandJoin k * n⌋₊
  have hxS : x ∈ S n := leastPositive_mem hx
  have hmin (y : ℕ) (hy : y ∈ S n) (hy₀ : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy₀, hy⟩
  have h := sum_bandRowMass_le_corrected (S := S n) (k := k) (E := E) (D := K) hn hx
  dsimp only at h hsum
  rw [sum_bandRowMass_eq (k := k) hn hx hxS hmin le_rfl] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h' := h.trans (add_le_add (add_le_add hsum le_rfl) le_rfl)
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm (q + bandJoin k / K)] at h'
  exact h'

/-- Above half the join, the single row lies in the final strip. -/
theorem outer_low_fixed_strip {x cap : ℝ} {B C mass : ℕ → ℝ}
    (hx : 0 < x) (hl : x ≤ bandJoin k) (hu : bandJoin k < 2 * x)
    (hm : ScalarRowModel k x B C cap cap mass) :
    (∑ i ∈ Finset.range ⌊bandJoin k / x⌋₊, mass i) ≤ (bandJoin k - x) * cap := by
  have hfloor : ⌊bandJoin k / x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (div_nonneg (hx.le.trans hl) hx.le), le_div_iff₀ hx, div_lt_iff₀ hx]
    norm_num
    constructor <;> linarith
  have h := hm.2 (by rw [hfloor]; decide)
  rw [hfloor, Nat.sub_self, Nat.cast_one, one_mul] at h
  rw [hfloor, Finset.sum_range_one]
  exact h.trans ((min_le_right _ _).trans (min_le_left _ _))

/-- At the sixth reciprocal-density endpoint the width permits only
three steps or parameters. Eight or nine summands reach the target. -/
theorem outer_low_six_endpoint (D : OuterProfileData U S P a s 6)
    (ha : a = 6 / 56) : False := by
  have hm : 1 / 56 ≤ P (9 / 56) := by
    have h := D.hj; norm_num [bandJoin, bandBaseline] at h ⊢; exact h
  have hp : 0 < P (9 / 56) := by linarith
  obtain ⟨L⟩ := A10.exists_prefixDonor D.hP (by norm_num) hp
  have hw := L.b_le
  have hspan := L.span
  have hdk : L.d * L.k ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ L.d * (L.k : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hp.le]
  have hd := L.d_pos
  have hk := L.k_pos
  have hd₃ := (Nat.le_mul_of_pos_right L.d hk).trans hdk
  have hk₃ := (Nat.le_mul_of_pos_left L.k hd).trans hdk
  have hmiss (h : ℕ) (hh : 6 ≤ h) (hdh : L.d ∣ h) :
      1 ≤ L.left h ∨ L.right h ≤ 1 := by
    by_contra! hbad
    exact L.no_straddle_of_dvd D.hP (by omega) hdh (D.hd.mono fun _ hn => hn L.d hd (by omega)) hbad
  interval_cases hd' : L.d
  · have h₈ := hmiss 8 (by decide) (by decide)
    have h₉ := hmiss 9 (by decide) (by decide)
    interval_cases hk' : L.k <;>
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at hspan h₈ h₉ <;>
      rcases h₈ with h | h <;> rcases h₉ with h' | h' <;> linarith
  · have hk' : L.k = 1 := by omega
    have h₈ := hmiss 8 (by decide) (by decide)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at hspan h₈
    rcases h₈ with h | h <;> linarith
  · have hk' : L.k = 1 := by omega
    have h₉ := hmiss 9 (by decide) (by decide)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at hspan h₉
    rcases h₉ with h | h <;> linarith

end Erdos361.Reciprocal
