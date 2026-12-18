module

public import Erdos361.Exact.FifthsBridgeTransfer
public import Erdos361.Exact.SquareRootBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bounded error on both sides of one half -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem square_root_fifths_bridge_of_control {s : ℝ} (hl : 2 / 5 < s) (hu : s < 3 / 7)
    (hc : FifthsBridgeControl s) :
    SquareRootBound s (fun n => 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 420 ∣ n) := by
  let b := max (1 / 10) (s - 9 / 28)
  let c := max b ((5 * s - 1) / 11)
  have hmem (n : ℕ) : fifthsBridgeMass s n ∈ ({b, c} : Finset ℝ) := by
    unfold fifthsBridgeMass
    split <;> simp [b, c]
  have hc' : FifthsBridgeOn s (fun _ => True) := by
    intro U S P a m hP hd _ ha he hm
    exact hc hP hd ha he hm
  have hr := fifths_bridge_round hl hu
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{b, c}, 10, ?_⟩
    have h₁ : ∀ᶠ n : ℕ in atTop, (⌊s * n⌋₊ : ℝ) ≤ s * n :=
      Eventually.of_forall fun n => Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
    have h₂ : ∀ᶠ n : ℕ in atTop, s * n ≤ (⌊s * n⌋₊ : ℝ) + 1 :=
      Eventually.of_forall fun _ => (Nat.lt_floor_add_one _).le
    filter_upwards [h₁, h₂, fifths_bridge_prefix (N := fun n => ⌊s * n⌋₊) hl hu hc' h₁ h₂]
      with n h₁ h₂ h
    intro hd
    obtain ⟨hL, _, hlow, hhigh⟩ := h hd trivial
    refine ⟨_, hmem n, ?_⟩
    change maximumSizeReal s n = _ at hL
    rw [hL]
    exact (fifths_bridge_approx hd hlow hhigh h₁ h₂).1
  · refine ⟨{b + (1 / 2 - s), c + (1 / 2 - s)}, 11, ?_⟩
    filter_upwards [hr, fifths_bridge_prefix (N := fun n => n - ⌊(1 - s) * n⌋₊ - 1) hl hu hc'
      (hr.mono fun _ h => h.2.1) (hr.mono fun _ h => h.2.2)] with n hr h
    intro hd
    let N := n - ⌊(1 - s) * n⌋₊ - 1
    obtain ⟨_, hH, hlow, hhigh⟩ := h hd trivial
    refine ⟨fifthsBridgeMass s n + (1 / 2 - s), ?_, ?_⟩
    · have hm := hmem n
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      exact hm.imp (fun he => by rw [he]) (fun he => by rw [he])
    rw [hr.1] at hH
    change maximumSizeReal (1 - s) n = _ at hH
    rw [hH]
    have hN : N ≤ n / 2 := by unfold N; omega
    have hhalf : ((n / 2 : ℕ) : ℝ) = n / 2 := by
      rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
      exact_mod_cast (show n / 2 * 2 = n by omega)
    have he := abs_le.mp (fifths_bridge_approx hd hlow hhigh hr.2.1 hr.2.2).2
    rw [Nat.cast_sub hN, hhalf] at he
    exact abs_le.mpr ⟨by linarith [hr.2.1, hr.2.2], by linarith [hr.2.1, hr.2.2]⟩

end Erdos361.Reciprocal
