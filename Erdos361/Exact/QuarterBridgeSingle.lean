module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.Reflect
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public import Erdos361.Exact.QuarterBridgeParity
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.Row6.SideZones
import Mathlib.Tactic.NormNum

/-!
# Reflecting two short intervals in a single parity

Two intervals straddling the centers of complementary pairs
cannot both have half their sites occupied when sums across
the intervals are forbidden in the even class.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem quarter_bridge_single {α β Y : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hy : ∀ᶠ n in U, y n ∈ S n) (hY : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y)) (hα : 0 < α)
    (hlt : α < β) (hsym : α + β = 1 - Y) (he : ∀ᶠ n in U, 2 ∣ n ∧ 2 ∣ y n)
    (hc : ∀ᶠ n in U, ∃ c : ZMod 2, ∀ z ∈ S n, α * n < z → (z : ℝ) ≤ β * n →
      (z : ZMod 2) = c) : 4 * (P β - P α) ≤ β - α := by
  classical
  have hl := hP.le_atTop
  have hβ0 : 0 ≤ β := by linarith
  -- The reflection target `N n = n - y n`.
  let N (n : ℕ) : ℕ := n - y n
  have hylt : ∀ᶠ n in U, (y n : ℝ) / n < 1 := hY.eventually (gt_mem_nhds (by linarith))
  have hNcast : ∀ᶠ n in U, (N n : ℝ) = n - (y n : ℝ) ∧ y n ≤ n := by
    filter_upwards [hylt, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hle : (y n : ℝ) ≤ n := ((div_lt_one hn').mp hn).le
    have hle' : y n ≤ n := by exact_mod_cast hle
    exact ⟨by rw [Nat.cast_sub hle'], hle'⟩
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (1 - Y)) := by
    have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
      tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
    refine (hone.sub hY).congr' ?_
    filter_upwards [hNcast] with n hn
    rw [hn.1, sub_div]
  -- The members in `(α n, β n]` and their count.
  let A (n : ℕ) : Finset ℕ := (Finset.Ioc ⌊α * n⌋₊ ⌊β * n⌋₊).filter (· ∈ S n)
  have hAcard (n : ℕ) :
      ((A n).card : ℝ) / n = prefixDensity (S n) n β - prefixDensity (S n) n α := by
    have hfl : ⌊α * n⌋₊ ≤ ⌊β * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg n))
    rw [prefixDensity, prefixDensity, ← sub_div, semigroupPrefixCard_eq_add (S n) hfl]
    push_cast
    ring
  have hA : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 (P β - P α)) := by
    simp only [hAcard]
    exact (hP.tendsto β).sub (hP.tendsto α)
  have hu : Tendsto (fun n : ℕ => ((⌊α * n⌋₊ + 1 : ℕ) : ℝ) / n) U (𝓝 α) :=
    tendsto_div_of_abs_sub_le (K := 3) hl (Eventually.of_forall fun n => by
      have := abs_floor_sub_le hα.le n
      push_cast
      rw [abs_le] at this ⊢
      constructor <;> linarith)
  have hv : Tendsto (fun n : ℕ => (⌊β * n⌋₊ : ℝ) / n) U (𝓝 β) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hβ0))
  have hreflect := mass_le_of_reflect hl (S := S) (A := A) (N := N)
    (u := fun n => ⌊α * n⌋₊ + 1) (v := fun n => ⌊β * n⌋₊) (e := 2) (by decide) hA hN hu hv (by
      have hgap : ∀ᶠ n : ℕ in U, ((⌊α * n⌋₊ + 1 : ℕ) : ℝ) / n < β :=
        hu.eventually (gt_mem_nhds hlt)
      have hvN : ∀ᶠ n : ℕ in U, 0 < (N n : ℝ) / n - (⌊β * n⌋₊ : ℝ) / n :=
        (hN.sub hv).eventually (lt_mem_nhds (by linarith))
      filter_upwards [hP.omits, hNcast, hgap, hvN, hy, he, hc, hl (eventually_gt_atTop 0)]
        with n hnS hNn hgapn hvNn hyn hen hcn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      obtain ⟨c, hcn⟩ := hcn
      refine ⟨fun hNS => hnS ?_, ?_, ?_, c, ?_, fun z hz => ?_⟩
      · have := (S n).add_mem hNS hyn
        rwa [Nat.sub_add_cancel hNn.2] at this
      · have h₁ : ((⌊α * n⌋₊ + 1 : ℕ) : ℝ) < β * n := (div_lt_iff₀ hn').mp hgapn
        exact Nat.le_floor h₁.le
      · have h₁ : (⌊β * n⌋₊ : ℝ) / n < N n / n := by linarith
        exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp h₁).le
      · rw [(ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_sub hen.1 hen.2)]
        exact (by decide : ∀ c : ZMod 2, 0 = c + c) c
      · obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hzI
        refine ⟨hzS, hz₁, hz₂, hcn z hzS ?_ ?_⟩
        · exact Nat.lt_of_floor_lt hz₁
        · exact (Nat.cast_le.mpr hz₂).trans (Nat.floor_le (mul_nonneg hβ0 hn'.le)))
  rw [show 1 - Y - β = α by linarith, show 1 - Y - α = β by linarith, min_self,
    max_self] at hreflect
  push_cast at hreflect
  linarith

theorem quarter_bridge_cross {b ε l r : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n) (ha : 0 < a)
    (hy : IsActualPeriod U S y b) (hf : QuarterBridgeFill U S l r 0)
    (hε : 0 < ε) (hb : a ≤ b) (ht : b + ε < 1 / 2) (hl : 0 ≤ l)
    (hlo : l < a + b - 2 * ε) (hhi : a + b + 2 * ε < r) :
    P (1 / 2 - b + ε) - P (1 / 2 - b - ε) +
      (P (1 / 2 - a + ε) - P (1 / 2 - a - ε)) < 2 * ε := by
  have hleft := T3.profile_sub_le_of_reflect_mem (α := 1 / 2 - b - ε) (β := 1 / 2 - b + ε)
    (y := fun n => y n + y n) (Y := b + b) hP (hy.mem.mono fun n hn => (S n).add_mem hn hn)
    ((hy.tendsto.add hy.tendsto).congr fun n => by rw [Nat.cast_add, add_div])
    (by linarith) (by linarith) (by ring)
  have hright := T3.profile_sub_le_of_reflect (α := 1 / 2 - a - ε) (β := 1 / 2 - a + ε)
    (j := 2) hP (by linarith) (by linarith) (by push_cast; ring)
  by_contra! h
  have hmem : ∀ᶠ n in U, ∃ z ∈ S n, (1 / 2 - b - ε) * n < z ∧
      (z : ℝ) ≤ (1 / 2 - b + ε) * n := by
    by_contra hfail
    have hzero := Row6.profile_le_of_vacant (t₁ := 1 / 2 - b - ε) (t₂ := 1 / 2 - b + ε)
      hP (by linarith) (by linarith) (by
        filter_upwards [Ultrafilter.eventually_not.mpr hfail] with n hn z hz ht hu
        exact hn ⟨z, hz, ht, hu⟩)
    linarith
  have havoid := quarter_bridge_exclude hP hev hf hl
    (show l < 1 - (1 - a - b + 2 * ε) by linarith)
    (show 1 - (1 - a - b - 2 * ε) < r by linarith)
  have hx := leastPositive_actualPeriod hP ha
  have hm := quarter_bridge_single (α := 1 / 2 - a - ε) (β := 1 / 2 - a + ε)
    (y := fun n => leastPositive (S n) + leastPositive (S n)) (Y := a + a) hP
    (hx.mem.mono fun n hn => (S n).add_mem hn hn)
    ((hx.tendsto.add hx.tendsto).congr fun n => by rw [Nat.cast_add, add_div])
    (by linarith) (by linarith) (by ring)
    (hev.mono fun n hn => ⟨hn, by simp [← two_mul]⟩) (by
      filter_upwards [hmem, havoid] with n hn hav
      obtain ⟨z, hz, hz₁, hz₂⟩ := hn
      refine ⟨z + 1, ?_⟩
      intro w hw hw₁ hw₂
      have hne := hav (z + w) ((S n).add_mem hz hw)
        (by rw [Nat.cast_add]; linarith) (by rw [Nat.cast_add]; linarith)
      rw [Nat.cast_add] at hne
      exact (by decide : ∀ x y : ZMod 2, x + y ≠ 0 → y = x + 1) _ _ hne)
  linarith

end Erdos361.Reciprocal
