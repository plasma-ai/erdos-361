module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.P8Low.OrderNine
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # The projected rank caps for powers on the low P8 mesh -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.A10

private theorem mem_nsmul_support {e : ℕ} {C : Finset (ZMod e)} {r : ZMod e}
    (hr : r ∈ C) (k : ℕ) : k • r ∈ k • C := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [succ_nsmul] using Finset.add_mem_add ih hr

private theorem nsmul_support_mono {e h k : ℕ} {C : Finset (ZMod e)}
    (hC : 0 ∈ C) (hkh : k ≤ h) : k • C ⊆ h • C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkh
  intro x hx
  rw [add_nsmul]
  have hm := mem_nsmul_support hC m
  simpa using Finset.add_mem_add hx hm

private theorem seven_rank_nine {n : ℕ} {C : Finset (ZMod 9)}
    (hn : 60 ∣ n) (hC : 0 ∈ C)
    (hmiss : (n : ZMod 9) ∉ 7 • C) : C.card ≤ 1 := by
  have hn₉ : ¬ 9 ∣ n := by
    intro hd
    apply hmiss
    rw [(ZMod.natCast_eq_zero_iff n 9).mpr hd]
    simpa using mem_nsmul_support hC 7
  have hmod₃ := Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 60).trans hn)
  have hmod₉ : n % 9 ≠ 0 := fun h => hn₉ (Nat.dvd_of_mod_eq_zero h)
  have hnmod : n % 9 = 3 ∨ n % 9 = 6 := by omega
  have hb : (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
    rw [← ZMod.natCast_mod n 9]
    rcases hnmod with h | h
    · exact Or.inl (congrArg (fun m : ℕ => (m : ZMod 9)) h)
    · exact Or.inr (congrArg (fun m : ℕ => (m : ZMod 9)) h)
  have hsub : C ⊆ {0} := by
    intro r hr
    by_contra hr₀
    have hr' : r ≠ 0 := fun h => hr₀ (h ▸ Finset.mem_singleton_self _)
    obtain ⟨k, _, hk, hhit⟩ := Certificates.P8Low.orderNine_directHit r (n : ZMod 9) hr' hb
    exact hmiss (hhit ▸ nsmul_support_mono hC (hk.trans (by decide)) (mem_nsmul_support hr k))
  simpa using Finset.card_le_card hsub

/-- The arity-seven support proportion is at most 4/21. -/
theorem p8_seven_rank {e n : ℕ} {C : Finset (ZMod e)} (he : 7 ≤ e)
    (hn : 60 ∣ n) (hnot : ¬ e ∣ 60) (hC : 0 ∈ C) (hmiss : (n : ZMod e) ∉ 7 • C)
    (hrank : 7 * C.card + 2 ≤ e + 7) : (C.card : ℝ) ≤ 4 / 21 * e := by
  have h : 21 * C.card ≤ 4 * e := by
    by_cases hlarge : 15 ≤ e
    · omega
    interval_cases e
    all_goals
      first | exact (hnot (by decide)).elim | omega |
        have := seven_rank_nine hn hC hmiss
        omega
  have hr : (21 : ℝ) * C.card ≤ 4 * e := by exact_mod_cast h
  linarith

/-- The arity-eight support proportion is at most 3/14 by complementing four slots. -/
theorem p8_eight_rank {e n : ℕ} {C : Finset (ZMod e)} (he : 7 ≤ e)
    (hn : 60 ∣ n) (hmiss : (n : ZMod e) ∉ 8 • C)
    (hpartial : 4 * C.card ≤ (4 • C).card + 3) : (C.card : ℝ) ≤ 3 / 14 * e := by
  let _ : NeZero e := ⟨by omega⟩
  have hcut : (n : ZMod e) ∉ (4 • C) + (4 • C) := by
    rw [← add_nsmul]
    exact hmiss
  have hhalf : 2 * (4 • C).card + 1 ≤ e := by
    rcases Nat.even_or_odd e with ho | ho
    · have hev := even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn)
      have h := (Shared.halfWordZMod e n (4 • C) hcut).2 ho hev
      omega
    · exact (Shared.halfWordZMod e n (4 • C) hcut).1 ho
  have h : 14 * C.card ≤ 3 * e := by omega
  have hr : (14 : ℝ) * C.card ≤ 3 * e := by exact_mod_cast h
  linarith

/-- The arity-nine support proportion is at most 5/21. -/
theorem p8_nine_rank {e r : ℕ} (he : 7 ≤ e) (hrank : 9 * r + 2 ≤ e + 9) :
    (r : ℝ) ≤ 5 / 21 * e := by
  have h : 21 * r ≤ 5 * e := by omega
  have hr : (21 : ℝ) * r ≤ 5 * e := by exact_mod_cast h
  linarith

/-- Arity twelve, thirteen or fourteen gives support proportion at most 17/84. -/
theorem p8_fourth_rank {e h r : ℕ} (he : 7 ≤ e) (hh : h = 12 ∨ h = 13 ∨ h = 14)
    (hrank : h * r + 2 ≤ e + h) : (r : ℝ) ≤ 17 / 84 * e := by
  have h : 84 * r ≤ 17 * e := by rcases hh with rfl | rfl | rfl <;> omega
  have hr : (84 : ℝ) * r ≤ 17 * e := by exact_mod_cast h
  linarith

end Erdos361.A10
