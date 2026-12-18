module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Erdos361.Exact.RigidLev
import Erdos361.Exact.RigidPositiveDouble
import Erdos361.Exact.RigidPositiveLattice
import Erdos361.Exact.RigidPositiveTrim

/-!
# Positive minimum scales at a reciprocal cutoff

Trim the initial part of zero limiting density. The retained positive
prefix has strictly smaller doubling than the prefix with zero adjoined.
Freiman's bound then forces the full length of a single progression.
The Lev intervals exclude every step above one.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- A prefix containing twice its least member has difference step one
when its members have gcd one. -/
private theorem step_one_of_double {S : AddSubmonoid ℕ} {E x d : ℕ}
    (hmin : x ∈ prefixMembers S E) (hlo : ∀ z ∈ prefixMembers S E, x ≤ z)
    (hstep : differenceStep (prefixMembers S E) x = d)
    (hgcd : (prefixMembers S E).gcd id = 1) (hdbl : x + x ≤ E) : d = 1 := by
  obtain ⟨⟨hx, -⟩, hxS⟩ := mem_prefixMembers.mp hmin
  have hdiv (z : ℕ) (hz : z ∈ prefixMembers S E) : d ∣ z - x := by
    rw [← hstep, differenceStep]
    exact Finset.gcd_dvd hz
  have hxdiv : d ∣ x := by
    simpa using hdiv (x + x) (mem_prefixMembers.mpr ⟨⟨by omega, hdbl⟩, S.add_mem hxS hxS⟩)
  apply Nat.eq_one_of_dvd_one
  rw [← hgcd]
  apply Finset.dvd_gcd
  intro z hz
  simpa only [Nat.sub_add_cancel (hlo z hz), id_eq] using dvd_add (hdiv z hz) hxdiv

/-- Freiman's lower bound and the complementary upper bound force
the span to be exactly the progression step times the mass. -/
private theorem positive_width {a c m q : ℝ} {d j : ℕ}
    (hm : 0 < m) (hcm : 3 * m ≤ c) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hpack : d * j * m ≤ c - a) (hsmall : q < 3 * m)
    (hbound : q ≤ 2 * m + max (c - 2 * a) 0)
    (hfr : min (3 * m) (m + (c - a) / d) ≤ q)
    (hunit : 2 * a < c → d = 1) : d * m = c - a := by
  have hlow := (min_le_iff.mp hfr).resolve_left hsmall.not_ge
  have hhigh : c ≤ 2 * a := by
    by_contra! h
    rw [hunit h, Nat.cast_one, div_one] at hlow
    rw [max_eq_left (by linarith)] at hbound
    linarith
  rw [max_eq_right (by linarith)] at hbound
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hle : (c - a) / d ≤ m := by linarith
  have hmul := (div_le_iff₀ hd').mp hle
  have hpack' := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd'.le hj') hm.le
  linarith

/-- After trimming, the difference step is at most k by packing.
The squeeze on the sumset with zero adjoined then gives the maximum
and doubling limits needed for the positive prefix. -/
private theorem positive_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {k : ℕ} (hP : StandingProfile U S P a) (hk : 2 ≤ k)
    (hdiv : ∀ᶠ n : ℕ in U, ∀ h : ℕ, 0 < h → h ≤ k → h ∣ n)
    (ha : 0 < a) (hm : 1 / ((k : ℝ) * (k + 1)) ≤ P (1 / (k : ℝ)))
    (htrim : 0 < P (min (1 / (k : ℝ)) (2 * a))) :
    1 / ((k : ℝ) + 1) ≤ a := by
  let c := 1 / (k : ℝ)
  let C (n : ℕ) := prefixMembers (S n) ⌊c * n⌋₊
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hmpos : 0 < P c := lt_of_lt_of_le (by positivity) hm
  have hlim : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  obtain ⟨d, j, ρ, y, b, hd, hj, -, hbc, -, hpack, -, hy, hw, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP hc.le hmpos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hmass : ((k : ℝ) + 1) * (1 / ((k : ℝ) * (k + 1))) = c := by
    dsimp [c]
    field_simp
  have hr : c ≤ ((k : ℝ) + 1) * P c :=
    hmass.ge.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hdk : d < k + 1 := by
    have hle := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd'.le hj') hmpos.le
    by_contra! h
    have h' : (k : ℝ) + 1 ≤ d := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hmpos.le]
  -- The gcd divides the difference step, ruling out the pure multiples case.
  have hgood : ∀ᶠ n in U, (∀ i : ℕ, 0 < i → i ≤ k → i ∣ n) ∧ n ∉ S n ∧
      C n ⊆ Finset.Icc 1 (n / k) ∧ (∀ x ∈ C n, x ∈ S n) ∧ (C n).gcd id ≠ k + 1 := by
    filter_upwards [hdiv, hP.omits, hblock] with n hn hmiss h
    have hfloor : ⌊c * n⌋₊ = n / k := by
      rw [show c * n = (n : ℝ) / k by dsimp [c]; ring, Nat.floor_div_eq_div]
    refine ⟨hn, hmiss, fun x hx => ?_, fun _ hx => (mem_prefixMembers.mp hx).2, ?_⟩
    · rw [← hfloor]
      exact Finset.mem_Icc.mpr (mem_prefixMembers.mp hx).1
    · intro hg
      have hsub : (C n).gcd id ∣ d := by
        rw [← h.2.2.1, differenceStep]
        apply Finset.dvd_gcd
        intro z hz
        exact Nat.dvd_sub (Finset.gcd_dvd (f := id) hz) (Finset.gcd_dvd (f := id) h.2.2.2.1)
      rw [hg] at hsub
      exact hdk.not_ge (Nat.le_of_dvd hd hsub)
  obtain ⟨heq, hgcd, hsup, htwo⟩ := rigid_lev hP.le_atTop hk hm hlim hgood
  have hb : b = c := by
    refine tendsto_nhds_unique hy (hsup.congr' ?_)
    filter_upwards [hblock] with n h
    have htop : (C n).sup id = y n := le_antisymm
      (Finset.sup_le fun z hz => (Finset.mem_Icc.mp (h.2.2.2.2 hz)).2)
      (Finset.le_sup (f := id) h.1)
    rw [htop]
  subst b
  obtain ⟨q, hq, hq₁, hq₂⟩ := positive_double hP hc hmpos htrim htwo
  have hfr := Shared.limitingFreiman U C d (P c) (c - a) q (fun n => leastPositive (S n)) y (by
    filter_upwards [hblock] with n h
    exact ⟨h.2.2.2.1, h.1, h.2.2.2.2, h.2.2.1⟩) hd hP.le_atTop hlim hmpos hw hq
  -- When the least term is below half the cutoff, its double is in the prefix.
  have hunit (h : 2 * a < c) : d = 1 := by
    have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
    obtain ⟨n, hb, hg, hn, hlt⟩ :=
      (hblock.and (hgcd.and (hpos.and
        ((hP.scale.const_mul 2).eventually (gt_mem_nhds h))))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hbound : leastPositive (S n) + leastPositive (S n) ≤ ⌊c * n⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_add, ← two_mul]
      rw [← mul_div_assoc, div_lt_iff₀ hn'] at hlt
      exact hlt.le
    exact step_one_of_double hb.2.2.2.1
      (fun _ hz => (Finset.mem_Icc.mp (hb.2.2.2.2 hz)).1) hb.2.2.1 hg hbound
  have hcm : 3 * P c ≤ c := by
    rw [heq, ← hmass]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hwidth := positive_width hmpos hcm hd hj hpack hq₁ hq₂ hfr hunit
  rw [heq] at hpack hwidth hfill
  exact positive_lattice (ρ := ρ) hP hk hdiv ha hd hj hpack hwidth hfill

/-- On targets divisible by every positive integer through k, a positive
minimum scale and competitive mass at 1/k force zero mass through 1/(k+1). -/
theorem rigid_positive {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {k : ℕ} (hP : StandingProfile U S P a) (hk : 2 ≤ k)
    (hdiv : ∀ᶠ n : ℕ in U, ∀ h : ℕ, 0 < h → h ≤ k → h ∣ n)
    (ha : 0 < a) (hm : 1 / ((k : ℝ) * (k + 1)) ≤ P (1 / (k : ℝ))) :
    P (1 / ((k : ℝ) + 1)) = 0 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc : 0 < 1 / (k : ℝ) := by positivity
  obtain ⟨T, b, hT, hb, htrim⟩ := positive_trim hP ha hc (lt_of_lt_of_le (by positivity) hm)
  have hscale := positive_donor hT hk hdiv hb hm htrim
  exact Shared.profileZeroBelowScale (U : Filter ℕ) T P b hT.toIsProfile hT.scale _ hscale

end Erdos361.Reciprocal
