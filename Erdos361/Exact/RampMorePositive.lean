module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Erdos361.Exact.RigidPositiveDouble

/-!
# Excluding a positive minimum past one third

A competitive prefix has more than a quarter of the available sites.
After trimming, packing and Freiman's inequality force step one.
Three copies of the resulting interval hit the omitted target.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- If the minimum and its double both occur, the difference step
divides the gcd of the whole prefix. -/
private theorem ramp_more_step_one {S : AddSubmonoid ℕ} {E x d : ℕ}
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

/-- Beyond one third, the progression has step one, parameter one
and the full limiting width. -/
private theorem ramp_more_width {a c m q : ℝ} {d j : ℕ}
    (hc : 1 / 3 < c) (hc' : c ≤ 3 / 8) (hm : m = (2 * c - 1 / 4) / 5)
    (hd : 1 ≤ d) (hj : 1 ≤ j) (hpack : d * j * m ≤ c - a)
    (hsmall : q < 3 * m) (hbound : q ≤ 2 * m + max (c - 2 * a) 0)
    (hfr : min (3 * m) (m + (c - a) / d) ≤ q)
    (hunit : 2 * a < c → d = 1) :
    d = 1 ∧ j = 1 ∧ m = c - a ∧ 3 * a < 1 := by
  have hmpos : 0 < m := by linarith
  have hlow := (min_le_iff.mp hfr).resolve_left hsmall.not_ge
  have hhigh : c ≤ 2 * a := by
    by_contra! h
    rw [hunit h, Nat.cast_one, div_one] at hlow
    rw [max_eq_left (by linarith)] at hbound
    linarith
  have hprod : d * j < 2 := by
    by_contra! h
    have h' : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hmpos.le]
  have hd1 : d = 1 := by
    have := Nat.le_mul_of_pos_right d hj
    omega
  subst d
  rw [one_mul] at hprod
  have hj1 : j = 1 := by omega
  subst j
  rw [max_eq_right (by linarith)] at hbound
  simp only [Nat.cast_one, one_mul, div_one] at hlow hpack
  exact ⟨rfl, rfl, by linarith, by linarith⟩

/-- A trimmed positive minimum with the extremal doubling and
diameter bounds is impossible on the second order-five interval. -/
theorem ramp_more_no_positive_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hc : 1 / 3 < c) (hc' : c ≤ 3 / 8)
    (heq : P c = (2 * c - 1 / 4) / 5) (htrim : 0 < P (min c (2 * a)))
    (hgcd : ∀ᶠ n in U, (prefixMembers (S n) ⌊c * n⌋₊).gcd id = 1)
    (hsup : Tendsto (fun n => (((prefixMembers (S n) ⌊c * n⌋₊).sup id : ℕ) : ℝ) / n) U (𝓝 c))
    (htwo : Tendsto (fun n => (((insert 0 (prefixMembers (S n) ⌊c * n⌋₊)) +
      (insert 0 (prefixMembers (S n) ⌊c * n⌋₊))).card : ℝ) / n) U (𝓝 (3 * P c))) :
    False := by
  let C (n : ℕ) := prefixMembers (S n) ⌊c * n⌋₊
  have hc0 : 0 < c := by linarith
  have hmpos : 0 < P c := by linarith
  have hlim : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  obtain ⟨d, j, ρ, y, b, hd, hj, -, -, -, hpack, -, hy, hw, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP hc0.le hmpos
  have hb : b = c := by
    refine tendsto_nhds_unique hy (hsup.congr' ?_)
    filter_upwards [hblock] with n h
    have htop : (C n).sup id = y n := le_antisymm
      (Finset.sup_le fun z hz => (Finset.mem_Icc.mp (h.2.2.2.2 hz)).2)
      (Finset.le_sup (f := id) h.1)
    exact congrArg (fun x : ℕ => (x : ℝ) / n) htop
  subst b
  obtain ⟨q, hq, hq₁, hq₂⟩ := positive_double hP hc0 hmpos htrim htwo
  have hfr := Shared.limitingFreiman U C d (P c) (c - a) q (fun n => leastPositive (S n)) y (by
    filter_upwards [hblock] with n h
    exact ⟨h.2.2.2.1, h.1, h.2.2.2.2, h.2.2.1⟩) hd hP.le_atTop hlim hmpos hw hq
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
    exact ramp_more_step_one hb.2.2.2.1
      (fun _ hz => (Finset.mem_Icc.mp (hb.2.2.2.2 hz)).1) hb.2.2.1 hg hbound
  obtain ⟨rfl, rfl, hwid, hlow⟩ := ramp_more_width hc hc' heq hd hj hpack hq₁ hq₂ hfr hunit
  have hhit := hfill 3 (by decide) 1 1 (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨n, hn, hmiss⟩ := (hhit.and hP.omits).exists
  exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))

end Erdos361.Reciprocal
