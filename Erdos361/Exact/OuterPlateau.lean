module

public import Erdos361.Exact.OuterPlateauRoom
import Erdos361.Exact.OuterPlateauPrefix
import Erdos361.Exact.OuterPlateauLow
import Erdos361.Exact.OuterPlateauLower
import Erdos361.Exact.OuterPlateauHigh

/-!
# Local exact counts on the outer plateau

Both constructions work without any hypothesis on the shape of
maximizers. The upper bounds require only a small proportion of
missing terms in the interval between consecutive reciprocals.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

theorem outer_plateau_local {m : ℕ} {s : ℝ} {M : ℕ → ℕ}
    (hm : 7 ≤ m) (hl : 1 / (m : ℝ) < s) (hu : s ≤ (m + 2 : ℝ) / (m * (m + 1) : ℝ))
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, m * (m + 1) ∣ n →
      let U := n / (m + 1)
      let V := n / m
      let N := M n
      let L := V - U + (m + 1) / 2 + (m - 2)
      let H := n / 2 - N + (V - U) + 1
      L ≤ intervalMaximumSize N n ∧ H ≤ intervalMaximumSize (n - N - 1) n ∧
      (∀ A ⊆ Icc 1 N, Avoids A n → ((Ioc U V \ A).card : ℝ) ≤ ε * n → A.card ≤ L) ∧
      (∀ A ⊆ Icc 1 (n - N - 1), Avoids A n →
        ((Ioc U V \ A).card : ℝ) ≤ ε * n → A.card ≤ H) := by
  obtain ⟨ε, hε, hr⟩ := outer_plateau_room hm hl hu hM
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hr] with n h
  intro hd U V N L H
  obtain ⟨D, hn⟩ := hd
  obtain ⟨hbig, hlow, hhigh, hbudget⟩ := h D hn
  have hm₀ : 0 < m := by omega
  have hU : n = (m + 1) * U :=
    (Nat.mul_div_cancel' ((dvd_mul_left (m + 1) m).trans ⟨D, hn⟩)).symm
  have hV : n = m * V :=
    (Nat.mul_div_cancel' ((dvd_mul_right m (m + 1)).trans ⟨D, hn⟩)).symm
  have hu' : U = m * D := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
    (hU.symm.trans (hn.trans (by ac_rfl)))
  have hv' : V = (m + 1) * D := Nat.eq_of_mul_eq_mul_left hm₀
    (hV.symm.trans (hn.trans (Nat.mul_assoc _ _ _)))
  have hw : V = U + D := by rw [hv', hu', Nat.succ_mul]
  have hsize := (Nat.mul_le_mul_right D hm).trans_eq hu'.symm
  have hhalf := (Nat.mul_le_mul_right V hm).trans_eq hV.symm
  rw [Nat.add_mul] at hhigh
  have hN : N ≤ U + V / 2 := by omega
  obtain ⟨h₁, h₂⟩ := outer_plateau_lower hm ⟨D, hn⟩ hbig hlow (by omega)
  let T (A : Finset ℕ) := m * (m * ((Ioc U V \ A).card + m))
  have he (A : Finset ℕ) (ha : Avoids A n) (hh : ((Ioc U V \ A).card : ℝ) ≤ ε * n) :
      ∀ y ∈ A, y ≤ N → y ≤ T A ∨ (U ≤ y + T A ∧ y ≤ V + T A) := by
    have ht : T A ≤ D := (Nat.le_mul_of_pos_left _ (show 0 < 1000 * (m + 1) by omega)).trans
      (hbudget _ hh).2
    exact outer_plateau_prefix hm hU hV (by omega) ha le_rfl
  refine ⟨h₁, h₂, ?_, ?_⟩
  · intro A hA ha hh
    have hsub : A ⊆ Icc 1 (V + T A) := by
      intro y hy
      obtain ⟨hyl, hyr⟩ := mem_Icc.mp (hA hy)
      have := he A ha hh y hy hyr
      exact mem_Icc.mpr ⟨hyl, by omega⟩
    have hH : (Ioc U V \ A).card + 1 ≤ T A := by
      have hle (x : ℕ) : x ≤ m * x := Nat.le_mul_of_pos_left _ hm₀
      exact (Nat.add_le_add_left (show 1 ≤ m by omega) _).trans ((hle _).trans (hle _))
    exact outer_plateau_low hm hU hV hsub ha hH ((hbudget _ hh).1.trans_eq (by omega))
  · intro A hA ha hh
    exact outer_plateau_high hm hn hu' hv' hlow hN hA ha (hbudget _ hh).2 le_rfl (he A ha hh)

end Erdos361.Reciprocal
