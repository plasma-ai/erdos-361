module

public import Erdos361.Exact.OuterPrimeProgression
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Completing the prime ramp by complementary pairs -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterPrime

/-- Doubling the threshold also handles the half-integral case. -/
private def strict (p n u : ℕ) : AddSubmonoid ℕ where
  carrier := {x | x = 0 ∨ ∃ k : ℕ, k * u < 2 * x ∧ p ∣ x + k * n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | ⟨i, hi, hip⟩) (rfl | ⟨j, hj, hjp⟩)
    · exact Or.inl rfl
    · rw [zero_add]
      exact Or.inr ⟨j, hj, hjp⟩
    · rw [add_zero]
      exact Or.inr ⟨i, hi, hip⟩
    · refine Or.inr ⟨i + j, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.mul_add]
        exact Nat.add_lt_add hi hj
      · rw [Nat.add_mul, add_add_add_comm]
        exact dvd_add hip hjp

variable {p n N t m a : ℕ} (D : Data p n N t m a)
include D

private theorem strict_avoids : n ∉ strict p n (2 * m + a) := by
  rintro (hz | ⟨k, hk, hdiv⟩)
  · exact D.nd (hz.symm ▸ dvd_zero p)
  · have hd : p ∣ (k + 1) * n := by rw [Nat.succ_mul, Nat.add_comm]; exact hdiv
    have := Nat.le_of_dvd (Nat.succ_pos _) ((D.prime.dvd_mul.mp hd).resolve_right D.nd)
    have := D.odd
    have := Nat.mul_le_mul_right (2 * m + a) (show 2 * t ≤ k by omega)
    rw [D.target] at hk
    nlinarith

private theorem strict_sum {B : Finset ℕ}
    (hB : ∀ x ∈ B, (x = m ∧ a = 0) ∨ x ∈ strict p n (2 * m + a)) :
    (∑ x ∈ B, x) = m ∨ (∑ x ∈ B, x) ∈ strict p n (2 * m + a) := by
  by_cases hu : m ∈ B ∧ a = 0
  · have hmem : (∑ x ∈ B.erase m, x) ∈ strict p n (2 * m + a) := by
      apply (strict p n (2 * m + a)).sum_mem
      intro x hx
      obtain ⟨hne, hxB⟩ := Finset.mem_erase.mp hx
      exact (hB x hxB).resolve_left (fun h => hne h.1)
    rw [← Finset.sum_erase_add _ (fun x => x) hu.1]
    rcases hmem with hz | ⟨k, hk, hkp⟩
    · exact Or.inl (by rw [hz, zero_add])
    · refine Or.inr (Or.inr ⟨k + 1, ?_, ?_⟩)
      · rw [Nat.succ_mul]
        omega
      · rw [Nat.succ_mul, add_add_add_comm]
        exact dvd_add hkp (by rw [D.shift, hu.2, mul_zero, add_zero]; exact dvd_mul_right _ _)
  · right
    apply (strict p n (2 * m + a)).sum_mem
    intro x hx
    exact (hB x hx).resolve_left (fun h => hu ⟨h.1 ▸ hx, h.2⟩)

private theorem high_avoids {A : Finset ℕ}
    (hA : ∀ x ∈ A, (x = m ∧ a = 0) ∨ x ∈ strict p n (2 * m + a) ∨
      (n ≤ 2 * x ∧ n - x ≠ m ∧ n - x ∉ strict p n (2 * m + a))) :
    Avoids A n := by
  intro B hB hsum
  have hBA := Finset.mem_powerset.mp hB
  by_cases h : ∃ x ∈ B, n ≤ 2 * x ∧ n - x ≠ m ∧ n - x ∉ strict p n (2 * m + a)
  · obtain ⟨x, hx, hx2, hx6, hxS⟩ := h
    have hrest : (∑ y ∈ B.erase x, y) = n - x := by
      have := (Finset.sum_erase_add _ (fun y => y) hx).trans hsum
      omega
    have hlow (y : ℕ) (hy : y ∈ B.erase x) : (y = m ∧ a = 0) ∨ y ∈ strict p n (2 * m + a) := by
      obtain ⟨hne, hyB⟩ := Finset.mem_erase.mp hy
      have hle : y ≤ ∑ z ∈ B.erase x, z :=
        Finset.single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) hy
      have := D.half
      exact (or_assoc.mpr (hA y (hBA hyB))).resolve_right (fun hu => by omega)
    have hmem := strict_sum D hlow
    rw [hrest] at hmem
    exact hxS (hmem.resolve_left hx6)
  · have hlow (x : ℕ) (hx : x ∈ B) : (x = m ∧ a = 0) ∨ x ∈ strict p n (2 * m + a) :=
      (or_assoc.mpr (hA x (hBA hx))).resolve_right (fun hu => h ⟨x, hx, hu⟩)
    have hmem := strict_sum D hlow
    rw [hsum] at hmem
    have := D.half
    have := D.room
    exact strict_avoids D (hmem.resolve_left (by omega))

theorem lower_high : outerPrimeHigh p N n ≤ intervalMaximumSize (n - N - 1) n := by
  classical
  have ht := D.large
  have ha := D.bit
  have hp := D.odd
  have hn := D.half
  have hmN := D.room
  obtain ⟨R, hR, hc, hr⟩ := D.segment (by omega : 1 - a ≤ t)
  let M := multiplesInInterval N p
  let Y := Finset.Ioc N (n / 2)
  let pick (y : ℕ) := if y ∈ strict p n (2 * m + a) then y else n - y
  let A := Y.image pick ∪ (M ∪ R)
  have hsub : M ∪ R ⊆ Finset.Icc 1 N :=
    Finset.union_subset (multiplesInInterval_subset N D.prime.pos) hR
  have hpick (y : ℕ) (hy : y ∈ Y) : N < pick y ∧ pick y ≤ n - N - 1 ∧
      min (pick y) (n - pick y) = y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hy
    unfold pick
    split <;> omega
  have hinj : Set.InjOn pick Y := by
    intro x hx y hy he
    rw [← (hpick x hx).2.2, ← (hpick y hy).2.2, he]
  have hd' : Disjoint (Y.image pick) (M ∪ R) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick y hyY).1.not_ge (Finset.mem_Icc.mp (hsub hy)).2
  have hsize : A.card = outerPrimeHigh p N n := by
    rw [Finset.card_union_of_disjoint hd', Finset.card_image_of_injOn hinj, Nat.card_Ioc,
      Finset.card_union_of_disjoint (D.disjoint fun x hx => (hr x hx).1),
      multiplesInInterval_card N D.prime.pos, hc, outerPrimeHigh, outerPrimeCount,
      D.round.1, D.round.2]
    rw [Nat.add_sub_assoc ha (n / 2 - N + (N / p + ((N + n) / p - m)))]
    simp only [add_assoc]
  have hA : A ⊆ Finset.Icc 1 (n - N - 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hlo, hhi, _⟩ := hpick y hy
      exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub h)
      exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  rw [← hsize]
  apply le_intervalMaximumSize hA
  apply high_avoids D
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hylo, hyhi⟩ := Finset.mem_Ioc.mp hy
    unfold pick
    split
    · rename_i hmem
      exact Or.inr (Or.inl hmem)
    · rename_i hmem
      right
      right
      rw [Nat.sub_sub_self (by omega : y ≤ n)]
      exact ⟨by omega, by omega, hmem⟩
  · rcases Finset.mem_union.mp h with hm' | hr'
    · have hpos := (Finset.mem_Icc.mp (multiplesInInterval_subset N D.prime.pos hm')).1
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm'
      exact Or.inr (Or.inl (Or.inr ⟨0, by rw [zero_mul]; omega, by simp⟩))
    · obtain ⟨hd, he⟩ := hr x hr'
      have hj : m + 1 - (1 - a) = m + a := by omega
      rw [hj, Nat.mul_add] at he
      have hh : 2 * m + a ≤ 2 * x := by
        nlinarith only [he, D.shift, congrArg (· * a) hp, Nat.zero_le (t * a), Nat.zero_le a]
      rcases hh.eq_or_lt with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl (Or.inr ⟨1, by simpa using h, by simpa using hd⟩))

end Erdos361.Reciprocal.OuterPrime
