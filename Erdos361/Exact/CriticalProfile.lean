module

public import Erdos361.Exact.CoreProfile
public import Erdos361.Exact.CriticalShape
public import Erdos361.Exact.IntervalLower
import Erdos361.Exact.CriticalLimitInterval
import Erdos361.Exact.CriticalLimitMultiples
import Erdos361.Exact.RigidLev
import Erdos361.Exact.RigidPositive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The profile of a counterexample at the reciprocal cutoff

A positive minimum scale forces the interval case. If the entire prefix
has gcd k + 1, the multiples case applies. All remaining counterexamples
have vanishing minimum scale and eventually have gcd one.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

private theorem reciprocal_cutoff_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((n / k : ℕ) : ℝ) / n) atTop (𝓝 (1 / (k : ℝ))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : Tendsto (fun n : ℕ => (⌊(1 / (k : ℝ)) * n⌋₊ : ℝ) / n) atTop
      (𝓝 (1 / (k : ℝ))) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by positivity)))
  simpa only [div_mul_eq_mul_div, one_mul, Nat.floor_div_eq_div] using h

/-- Along a family that violates the proposed count and escapes all
three bounds, the only remaining case is a vanishing minimum scale. -/
theorem critical_profile {k : ℕ} {U : Ultrafilter ℕ} {A : ℕ → Finset ℕ}
    (hk : 2 ≤ k) (hU : (U : Filter ℕ) ≤ atTop)
    (hgood : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n ∧ A n ⊆ Finset.Icc 1 (n / k) ∧
      n / k - intervalFloor k n + k - 2 < (A n).card)
    (hbad : ∀ᶠ n in (U : Filter ℕ), Avoids (A n) n ∧ ¬ CriticalShape k (n / k) n (A n)) :
    ∃ (S : ℕ → AddSubmonoid ℕ) (B : ℕ → Finset ℕ) (P : ℝ → ℝ),
      StandingProfile U S P 0 ∧ 1 / ((k : ℝ) * (k + 1)) ≤ P (1 / (k : ℝ)) ∧
      (∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n ∧ 0 < leastPositive (S n)) ∧
      (∀ᶠ n in (U : Filter ℕ), ((Finset.Icc 1 (n / k)).filter (· ∈ S n)).gcd id = 1) ∧
      (∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n) ∧
      Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0) := by
  have hk0 : 0 < k := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hM := (reciprocal_cutoff_limit hk0).mono_left hU
  have hf := hM.sub ((reciprocal_cutoff_limit (Nat.succ_pos k)).mono_left hU)
  rw [Nat.cast_add_one, show 1 / (k : ℝ) - 1 / (k + 1) = 1 / (k * (k + 1 : ℝ)) by
    field_simp
    ring] at hf
  have hsets : ∀ᶠ n in (U : Filter ℕ), n / k ≤ n ∧ A n ⊆ Finset.Icc 1 (n / k) ∧
      Avoids (A n) n :=
    (hgood.and hbad).mono fun n hn => ⟨Nat.div_le_self n _, hn.1.2.1, hn.2.1⟩
  have hsize : ∀ᶠ n in (U : Filter ℕ),
      ((n / k : ℕ) : ℝ) / n - ((n / (k + 1) : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hgood] with n hg
    have hi : intervalFloor k n ≤ n / (k + 1) := Nat.div_le_div_right (Nat.sub_le _ _)
    have h : n / k ≤ (A n).card + n / (k + 1) := by omega
    rw [sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)
  obtain ⟨S, B, P, a, hP, ha, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hsets hM (by positivity) hf hsize
  have hdiv : ∀ᶠ n : ℕ in U, ∀ j : ℕ, 0 < j → j ≤ k → j ∣ n :=
    hgood.mono fun _ h _ hj hjk => dvd_of_lt_leastNondivisor hj (hjk.trans_lt h.1)
  have ha0 : a = 0 := by
    by_contra h
    have hlow := rigid_positive hP hk hdiv (lt_of_le_of_ne ha (Ne.symm h)) hm
    obtain ⟨_, hbad', hs⟩ :=
      (hbad.and (critical_interval_limit hk hP hgood hB hloss hlow)).exists
    exact hbad'.2 hs
  let C (n : ℕ) := (Finset.Icc 1 (n / k)).filter (· ∈ S n)
  have hne : ∀ᶠ n in (U : Filter ℕ), (C n).gcd id ≠ k + 1 := by
    apply Ultrafilter.eventually_not.mpr
    intro heq
    obtain ⟨_, hbad', hs⟩ :=
      (hbad.and (critical_gcd_limit hk hU hgood hB hloss heq)).exists
    exact hbad'.2 hs
  have hlim : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P (1 / (k : ℝ)))) :=
    Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ hM
  obtain ⟨_, hgcd, _⟩ := rigid_lev (S := S) hU hk hm hlim (by
    filter_upwards [hdiv, hP.omits, hne] with n hd hn hg
    exact ⟨hd, hn, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, hg⟩)
  exact ⟨S, B, P, ha0 ▸ hP, hm, (hgood.mono fun _ h => h.1).and hx, hgcd, hB, hloss⟩

end Erdos361.Reciprocal
