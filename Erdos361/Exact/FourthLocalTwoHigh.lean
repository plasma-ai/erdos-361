module

public import Erdos361.Exact.FourthLocalTwoDefs
import Erdos361.Exact.FourthLocalTwoCount
import Erdos361.Exact.FourthLocalTwoRank
import Erdos361.Exact.FourthLocalTwoSplit
import Erdos361.Exact.FourthLocalTwoTransfer
import Erdos361.Exact.TenSplit

/-!
# The reflected cutoff for the two bands at order nine

The lower and upper transfers charge disjoint empty pairs in bands
three and four. The two bands fall at least one site short of the
plateau construction in this column.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem fourth_local_two_high_count {A : Finset ℕ} {U V t r D N : ℕ}
    (hn : 10 * U = 9 * V + 3 * r) (hr : r ≤ 2) (hw : U + t = V)
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) (hu : N ≤ 7 * (10 * U) / 30)
    (hA : A ⊆ Icc 1 (10 * U - N - 1)) (ha : Avoids A (10 * U))
    (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    A.card ≤ 10 * U / 2 - N + 10 * U / 30 := by
  have hbase : 10 * U / 30 = 3 * t + r := by omega
  by_contra! hbad
  have hsize : 5 * U + 3 * t ≤ A.card + N := by omega
  obtain ⟨hlo, hhi, hlo₃, hhi₃, hlo₄, hhi₄, hc⟩ :=
    fourth_local_two_split hn hr hw (by omega) hA ha hsize hD ht hH
  obtain ⟨h₁₂₃₄, _⟩ := fourth_local_two_left_rank hn hr hw ha hD ht hlo hlo₃ hlo₄
  obtain ⟨h₁₂, h₁₃, h₂₂⟩ := fourth_local_two_left_transfer hn hr hw ha hD ht hH hlo hlo₃
  have hleft := fourth_local_two_count_left h₁₂₃₄ h₁₂ h₁₃ h₂₂
  obtain ⟨S, hs, he, hp⟩ := ten_prefix (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  have h₂₃₄ := fourth_local_two_right_rank hn hr hw ha hD ht hs rfl hp hhi hhi₃ hhi₄
  obtain ⟨h₁₂', h₁₃'⟩ := fourth_local_two_right_transfer hn hr hw ha hD ht hH hs rfl hp hhi hhi₃
  have hright := fourth_local_two_count_right he h₂₃₄ h₁₂' h₁₃'
  unfold tenRoundHighA at hleft
  unfold tenRoundHighB at hright
  clear h₁₂₃₄ h₁₂ h₁₃ h₂₂ h₂₃₄ h₁₂' h₁₃'
  omega

/-- The first band alone supplies the density needed for the reflected cutoff. -/
theorem fourth_local_two_high_strict {n N : ℕ} {A : Finset ℕ} (hd : 30 ∣ n)
    (hn : 10 ^ 24 ≤ n) (hN : 2 * n / 9 - 1 ≤ N ∧ N ≤ 7 * n / 30)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 18 * (Ioc (n / 10) (n / 9) \ A).card ≤ n) :
    A.card ≤ n / 2 - N + n / 30 := by
  obtain ⟨w, rfl⟩ := hd
  rw [show 30 * w = 10 * (3 * w) by omega] at hA ha ⊢
  rw [show 30 * w / 10 = 3 * w by omega] at hh
  exact fourth_local_two_high_count (V := 30 * w / 9) (t := 30 * w / 9 - 3 * w)
    (r := w % 3) (D := 30 * w / 10 ^ 12) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hA ha (by omega)

theorem fourth_local_two_high {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n)
    (hn : 10 ^ 24 ≤ n) (hN : 2 * n / 9 - 1 ≤ N ∧ N ≤ 7 * n / 30)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 18 * (Ioc (n / 10) (n / 9) \ A).card ≤ n) :
    A.card ≤ n / 2 - N + n / 30 + 1 :=
  (fourth_local_two_high_strict ((by decide : 30 ∣ 420).trans hd) hn hN hA ha hh).trans
    (Nat.le_succ _)

end Erdos361.Reciprocal
