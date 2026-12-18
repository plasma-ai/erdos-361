module

public import Erdos361.UpperBound.Outer.Bands.ScalarRows
public import Erdos361.Exact.OuterActiveRoom
import Erdos361.Exact.OuterOddPrefix
import Erdos361.Exact.OuterOddEven
import Erdos361.Exact.OuterOddLow
import Erdos361.Exact.OuterOddHigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The odd progression at an outer join

On multiples of (k + 1)(k + 2) the join is an integral cutoff.
The prefix on the complementary side ends one site earlier.
The same positive allowance for missing odd sites handles both.
-/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- The error for a count of H missing sites is linear in H.
Double it to pay for the complementary cutoff. -/
private theorem outer_odd_room (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, n = (k + 1) * (k + 2) * D →
      ∀ H : ℕ, (H : ℝ) ≤ ε * n → ∃ T : ℕ, 1000 * (k + 2) * (2 * T) ≤ D ∧
        10 * (k + 2) * ((k + 2) * (H + k + 2)) ≤ T := by
  let K := (k + 1) * (k + 2) * (1000 * (k + 2)) * 2 * (10 * (k + 2)) * (k + 2)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨1 / (2 * (K : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * K * (k + 2))] with n hn
  intro D hd H hh
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hh
  have hh' : H * (2 * K) ≤ n := by exact_mod_cast hh
  have h : K * (H + k + 2) ≤ n := by
    rw [Nat.add_assoc, Nat.mul_add]
    rw [Nat.mul_comm H, Nat.mul_assoc] at hh'
    rw [Nat.mul_assoc] at hn
    omega
  refine ⟨_, ?_, le_rfl⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (k + 1) * (k + 2) by positivity)
  rw [← hd]
  exact le_trans (le_of_eq (by unfold K; ac_rfl)) h

/-- A dense odd progression at the join cannot beat the active
interval in either column. -/
theorem outer_odd_local {k : ℕ} (hk : 6 ≤ k) (hke : 2 ∣ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (k + 1) * (k + 2) ∣ n →
      let U := n / (k + 2)
      let V := n / (k + 1)
      let M := ⌊bandJoin k * n⌋₊
      let N := M - 1
      (∀ A ⊆ Icc 1 M, Avoids A n →
        (((Ioc U M).filter (fun x => x % 2 = 1) \ A).card : ℝ) ≤ ε * n →
        A.card ≤ outerActiveLow k M n) ∧
      (∀ A ⊆ Icc 1 (n - N - 1), Avoids A n →
        (((Ioc U N).filter (fun x => x % 2 = 1) \ A).card : ℝ) ≤ ε * n →
        A.card ≤ n / 2 - N + (V - U)) := by
  obtain ⟨ε, hε, hr⟩ := outer_odd_room k
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hr, eventually_gt_atTop 0] with n h hn₀
  intro hd U V M N
  obtain ⟨D, hn⟩ := hd
  have hD : 0 < D := Nat.pos_of_ne_zero fun he => by rw [he, Nat.mul_zero] at hn; omega
  have hU : n = (k + 2) * U :=
    (Nat.mul_div_cancel' ((dvd_mul_left (k + 2) (k + 1)).trans ⟨D, hn⟩)).symm
  have hu : U = (k + 1) * D := Nat.eq_of_mul_eq_mul_left (show 0 < k + 2 by omega)
    (hU.symm.trans (hn.trans (by ac_rfl)))
  have hv : V = U + D := by
    unfold V
    rw [hn, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.succ_pos _), hu, Nat.succ_mul (k + 1)]
  have hM : M = U + 2 * D := by
    have he : bandJoin k * n = ((U + 2 * D : ℕ) : ℝ) := by
      rw [bandJoin, bandBaseline, hn, hu]
      push_cast
      field_simp
      ring
    unfold M
    rw [he, Nat.floor_natCast]
  have hN : N + 1 = U + 2 * D := by unfold N; omega
  have hprefix {A : Finset ℕ} {R T : ℕ} (h₁ : U + 2 * D ≤ R + 1) (h₂ : R ≤ U + 2 * D)
      (ha : Avoids A n) (hT : 1000 * (k + 2) * (2 * T) ≤ D)
      (hH : 10 * (k + 2) * ((k + 2) * (((Ioc U R).filter (fun x => x % 2 = 1) \ A).card +
        k + 2)) ≤ T) :=
    outer_odd_prefix hk hke hU hu h₁ h₂ ha
      (le_trans (show T ≤ 2 * T by omega)
        ((Nat.le_mul_of_pos_left _ (by omega)).trans hT)) hH
  constructor
  · intro A hA ha hh
    obtain ⟨T, hT, hH⟩ := h D hn _ hh
    obtain ⟨ho, he⟩ := hprefix (by omega) hM.le ha hT hH
    exact outer_odd_low hk hke hU hu hv hM hA ha hT (hH.trans (by omega)) ho he
  · intro A hA ha hh
    obtain ⟨T, hT, hH⟩ := h D hn _ hh
    obtain ⟨ho, he⟩ := hprefix hN.ge (by omega) ha hT hH
    have hc := outer_odd_even hk hke hU hu hN ha hT (hH.trans (by omega)) he
    exact outer_odd_high hk hke hU hu hv hN hA ha hT (hH.trans (by omega)) ho he hc

end Erdos361.Reciprocal
