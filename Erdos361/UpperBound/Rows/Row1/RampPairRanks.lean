module

public import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Residue ranks for a saturated pair at `79/280` -/

@[expose] public section

open Filter OpenMathAgents
open scoped Pointwise

namespace Erdos361.Row1

/-- An odd order absent from the target class is at least nine. -/
theorem odd_order_ge_nine {d : ℕ} (hodd : Odd d) (hnd : ¬ d ∣ 420) : 9 ≤ d := by
  by_contra! h
  interval_cases d <;> first | exact hnd (by decide) | norm_num [Nat.odd_iff] at hodd

/-- Project a missing target word through its stabilizer quotient. -/
theorem quotient_of_tail_miss {U : Ultrafilter ℕ} {e k : ℕ} [NeZero e]
    {A T : Finset (ZMod e)} {b : ZMod e} (hk : 0 < k) (hA₀ : 0 ∈ A) (hT₀ : 0 ∈ T)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hmiss : b ∉ sumFinset (Fin.snoc (fun _ : Fin k => A) T)) :
    ∃ d R Q : ℕ, d ∣ e ∧ ¬ d ∣ 420 ∧ 0 < d ∧ A.card * d ≤ R * e ∧
      T.card * d ≤ Q * e ∧ k * R + Q + 1 ≤ d + k := by
  classical
  let W : Fin (k + 1) → Finset (ZMod e) := Fin.snoc (fun _ => A) T
  have hW₀ (i : Fin (k + 1)) : 0 ∈ W i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [W, Fin.snoc_last] using hT₀
    · simpa only [W, Fin.snoc_castSucc] using hA₀
  obtain ⟨d, hd, hd₀, hpre, _, _, hbound, hsize⟩ :=
    Shared.kneserZModQuotient e (k + 1) W (by omega) (fun i => ⟨0, hW₀ i⟩)
  let π : ZMod e → ZMod d := ZMod.cast
  let R := (A.image π).card
  let Q := (T.image π).card
  have hnd : ¬ d ∣ 420 := by
    intro hdiv
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    have hz : (b.cast : ZMod d) = 0 := by
      rw [← hbn, ZMod.cast_natCast hd, ZMod.natCast_eq_zero_iff]
      exact hdiv.trans hn
    apply hmiss
    apply (hpre b).mpr
    rw [hz]
    exact (mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => Finset.mem_image.mpr ⟨0, hW₀ i, ZMod.cast_zero⟩, by simp⟩
  have hr : A.card * d ≤ R * e := by
    simpa only [W, Fin.snoc_castSucc, R, π] using hsize (Fin.castSucc (⟨0, hk⟩ : Fin k))
  have hq : T.card * d ≤ Q * e := by
    simpa only [W, Fin.snoc_last, Q, π] using hsize (Fin.last k)
  have hsum := hbound b hmiss
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [W, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  change k * R + Q + 2 ≤ d + (k + 1) at hsum
  exact ⟨d, R, Q, hd, hnd, hd₀, hr, hq, by omega⟩

/-- Missing a half support after `k` slots bounds the rank in an admissible quotient. -/
theorem half_word_rank {U : Ultrafilter ℕ} {e k : ℕ} [NeZero e]
    {A C : Finset (ZMod e)} {b : ZMod e} (hk : 0 < k) (hA₀ : 0 ∈ A) (hC₀ : 0 ∈ C)
    (hC : 2 * C.card + 1 = e) (h420 : ∀ᶠ n in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hmiss : b ∉ sumFinset (Fin.snoc (fun _ : Fin k => A) C)) :
    ∃ d R : ℕ, d ∣ e ∧ 9 ≤ d ∧ A.card * d ≤ R * e ∧ 2 * k * R + 1 ≤ d + 2 * k := by
  obtain ⟨d, R, Q, hd, hnd, _, hr, hq, hbound⟩ :=
    quotient_of_tail_miss hk hA₀ hC₀ h420 hb hmiss
  have he : Odd e := ⟨C.card, by omega⟩
  have hd₉ := odd_order_ge_nine (Odd.of_dvd_nat he hd) hnd
  have hQ : d ≤ 2 * Q + 1 := by
    by_contra! h
    have hde := Nat.le_of_dvd (NeZero.pos e) hd
    have h₁ := Nat.mul_le_mul_right e (show 2 * Q + 2 ≤ d by omega)
    have h₂ := Nat.mul_le_mul_left 2 hq
    have h₃ := congrArg (· * d) hC
    simp only [Nat.add_mul, Nat.mul_assoc, one_mul] at h₁ h₂ h₃
    rw [Nat.mul_comm d e] at h₁
    omega
  exact ⟨d, R, hd, hd₉, hr, by rw [Nat.mul_assoc]; omega⟩

/-- Missing a tail with at most two absent labels leaves at most one label in a doubled short
prefix or two in a single short prefix. -/
theorem dense_tail_rank {U : Ultrafilter ℕ} {e k : ℕ} [NeZero e]
    {A C : Finset (ZMod e)} {b : ZMod e} (hk : k = 1 ∨ k = 2) (he : Odd e)
    (hA₀ : 0 ∈ A) (hC₀ : 0 ∈ C) (hC : e ≤ C.card + 2)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hmiss : b ∉ sumFinset (Fin.snoc (fun _ : Fin k => A) C)) : A.card ≤ 3 - k := by
  obtain ⟨d, R, Q, hd, _, hd₀, hr, hq, hbound⟩ :=
    quotient_of_tail_miss (by omega : 0 < k) hA₀ hC₀ h420 hb hmiss
  have hR : 1 ≤ R := by
    by_contra! h
    have hn := Nat.mul_pos (Finset.card_pos.mpr ⟨0, hA₀⟩) hd₀
    have hzero : R = 0 := by omega
    simp only [hzero, zero_mul] at hr
    omega
  have hde : d = e := by
    by_contra hne
    have hkd : k ≤ k * R := by simpa using Nat.mul_le_mul_left k hR
    have hsmall : Q + 1 ≤ d := by omega
    have h₁ := Nat.mul_le_mul_right e hsmall
    have h₂ := Nat.mul_le_mul_right d hC
    rw [Nat.add_mul, one_mul, Nat.mul_comm d e] at h₁
    rw [Nat.add_mul] at h₂
    have hlarge : 2 * d < e := by
      obtain ⟨q, hq⟩ := hd
      have hqodd : Odd q := by rw [hq] at he; exact Nat.Odd.of_mul_right he
      have hq₁ : q ≠ 1 := by
        intro h
        exact hne (by simpa [h] using hq.symm)
      obtain ⟨v, hv⟩ := hqodd
      have hq₃ : 3 ≤ q := by omega
      have hm := Nat.mul_le_mul_left d hq₃
      rw [← hq, Nat.mul_comm d 3] at hm
      omega
    omega
  subst d
  have hA := Nat.le_of_mul_le_mul_right hr hd₀
  have hT := Nat.le_of_mul_le_mul_right hq hd₀
  rcases hk with rfl | rfl <;> norm_num at hbound ⊢ <;> omega

/-- At order nine, a half support with target three or six forbids either one or two copies
of every label except for at most two. -/
theorem order_nine_pair_rank : ∀ (b : ZMod 9) (C : Finset (ZMod 9)),
    b = 3 ∨ b = 6 → 0 ∈ C → 2 * C.card + 1 = 9 → b ∉ C + C →
    (Finset.univ.filter fun r : ZMod 9 => b - r ∉ C ∧ b - (r + r) ∉ C).card ≤ 2 := by
  decide +kernel

end Erdos361.Row1
