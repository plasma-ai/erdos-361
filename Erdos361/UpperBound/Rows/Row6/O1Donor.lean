module

public import Erdos361.UpperBound.Rows.Row6.O1Lev
public import Erdos361.UpperBound.Rows.Row6.O1Purity
public import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.Reciprocal.LevGrowth
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The positive donor on O1

The donor is the positive prefix through `37/84 - 4a`. Its top and least member determine its
span. The same difference step and Lev parameter give the density, purity, mass and block facts
used in the respective O1 branches. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

open Shared

/-- The finite O1 donor. -/
noncomputable def o1DonorMembers (S : ℕ → AddSubmonoid ℕ) (a : ℝ) (n : ℕ) : Finset ℕ :=
  prefixMembers (S n) ⌊(37 / 84 - 4 * a) * n⌋₊

/-- The top, mass and translated Lev data of a positive O1 donor. -/
structure O1Donor (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) where
  hi : ℕ → ℕ
  b : ℝ
  d : ℕ
  k : ℕ
  r : ZMod d
  b_ge : a ≤ b
  b_le : b ≤ 37 / 84 - 4 * a
  mass_pos : 0 < P (37 / 84 - 4 * a)
  d_pos : 1 ≤ d
  k_pos : 1 ≤ k
  span_lo : (d : ℝ) * k * P (37 / 84 - 4 * a) ≤ b - a
  span_hi : b - a ≤ (d : ℝ) * (k + 1) * P (37 / 84 - 4 * a)
  top_limit : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 b)
  members : ∀ᶠ n in U, leastPositive (S n) ∈ o1DonorMembers S a n ∧ hi n ∈ o1DonorMembers S a n ∧
    o1DonorMembers S a n ⊆ Finset.Icc (leastPositive (S n)) (hi n)
  type_const : ∀ᶠ n in U, differenceStep (o1DonorMembers S a n) (leastPositive (S n)) = d ∧
    (leastPositive (S n) : ZMod d) = r
  intervals : ∀ h : ℕ, 2 * k ≤ h → ∃ A Z : ℕ → ℝ,
    Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * k * (b - a) - k * (k + 1) * d * P (37 / 84 - 4 * a))) ∧
    Tendsto (fun n => Z n / n) U
      (𝓝 (h * a + (h - 2 * (k : ℝ)) * (b - a) + k * (k + 1) * d * P (37 / 84 - 4 * a))) ∧
    ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * r → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Extract the actual O1 donor, along the standing profile's ultrafilter. -/
theorem exists_o1Donor (hP : StandingProfile U S P a) (hc : 0 ≤ 37 / 84 - 4 * a)
    (hp : 0 < P (37 / 84 - 4 * a)) : Nonempty (O1Donor U S P a) := by
  obtain ⟨hi, b, hab, hbc, -, hbLim, hwLim, hext⟩ := exists_prefixTop hP hc hp
  let X := o1DonorMembers S a
  let lo (n : ℕ) := leastPositive (S n)
  obtain ⟨d, k, r, hd, hk, -, -, htype, hlo, hhi, hfill, hlim⟩ := levLimitingBlock U X lo hi
    (P (37 / 84 - 4 * a)) a (b - a) hP.le_atTop hext (hP.tendsto _) hp hP.scale hwLim
  refine ⟨⟨hi, b, d, k, r, hab, hbc, hp, hd, hk, hlo, hhi, hbLim, hext,
    htype.mono (fun _ hn => ⟨hn.1, hn.2.2⟩), fun h hh => ?_⟩⟩
  let γ (n : ℕ) := levEndpoint ((hi n - lo n) / d) (X n).card
  refine ⟨fun n => ((h * lo n + d * γ n : ℕ) : ℝ),
    fun n => ((h * hi n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ), (hlim h).1,
    (hlim h).2.congr (fun n => (sub_div _ _ _).symm), ?_⟩
  filter_upwards [hfill h hh] with n hn
  intro z hz hA hZ
  have hA' : h * lo n + d * γ n ≤ z := by exact_mod_cast hA
  have hZ' : z + d * γ n ≤ h * hi n := by
    have h : ((z + d * γ n : ℕ) : ℝ) ≤ ((h * hi n : ℕ) : ℝ) := by push_cast at hZ ⊢; linarith
    exact_mod_cast h
  obtain ⟨xs, -, hxs, rfl⟩ := Reciprocal.mem_repeatedSumset.mp (hn z hz hA' hZ')
  exact (S n).list_sum_mem fun x hx => (mem_prefixMembers.mp (hxs x hx)).2

/-- The donor's class modulo its difference step. -/
theorem O1Donor.prefixClass (D : O1Donor U S P a) :
    ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ ⌊(37 / 84 - 4 * a) * n⌋₊ → (z : ZMod D.d) = D.r := by
  filter_upwards [D.type_const] with n hn
  intro z hz hz₀ hz₁
  have hzX : z ∈ o1DonorMembers S a n := mem_prefixMembers.mpr ⟨⟨hz₀, hz₁⟩, hz⟩
  have hleast := leastPositive_le_of_mem_prefixMembers hzX
  have hdvd : D.d ∣ z - leastPositive (S n) :=
    hn.1 ▸ Finset.gcd_dvd (f := fun w => w - leastPositive (S n)) hzX
  have hzmod := (ZMod.natCast_eq_zero_iff _ D.d).mpr hdvd
  rw [Nat.cast_sub hleast, hn.2, sub_eq_zero] at hzmod
  exact hzmod

/-- A donor of step below `8` excludes a pure prefix of index at least `8`. -/
theorem O1Donor.smallStep (D : O1Donor U S P a) (hd : D.d < 8) :
    O1SmallStep U S (37 / 84 - 4 * a) := by
  filter_upwards [D.type_const] with n hn
  intro e he hclass
  have hed : e ∣ D.d := by
    rw [← hn.1]
    refine Finset.dvd_gcd fun z hz => ?_
    obtain ⟨⟨hz₀, hz₁⟩, hzS⟩ := mem_prefixMembers.mp hz
    have hle := leastPositive_le_of_mem_prefixMembers hz
    exact (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp
      (hclass z hzS hz₀ hz₁)).symm
  exact (not_le_of_gt hd) (he.trans (Nat.le_of_dvd D.d_pos hed))

/-- Lev product at least `8` gives the O1 mass cap. -/
theorem O1Donor.massCap (D : O1Donor U S P a) (hdk : 8 ≤ D.d * D.k) :
    P (37 / 84 - 4 * a) ≤ (37 / 84 - 5 * a) / 8 := by
  have hdk' : (8 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast hdk
  have h := (mul_le_mul_of_nonneg_right hdk' D.mass_pos.le).trans D.span_lo
  linarith [D.b_le]

/-- The actual donor block yields a checked low-product type and its Lev constraints. -/
theorem O1Donor.levType (D : O1Donor U S P a) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 0 ≤ a) (hdk : D.d * D.k ≤ 7) :
    ∃ g t : ℕ, (D.d, D.k, g, t) ∈ Certificates.Row6O1.levTypes ∧
      ∀ r ∈ Certificates.Row6O1.levCons D.d D.k g t, 0 ≤ r.real a (P (37 / 84 - 4 * a)) (D.b - a) :=
  o1_lev_type_of_intervals hP hclass ha (sub_nonneg.mpr D.b_ge) D.d_pos D.k_pos hdk D.intervals

end Erdos361.Row6
