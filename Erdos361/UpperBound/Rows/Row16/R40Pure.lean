module

public import Erdos361.UpperBound.Rows.T2.ProjectedPower
public import Erdos361.Certificates.Row16R40Rates.Sound
import Erdos361.Certificates.P8Low.OrderNine
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Outer.Kneser
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Ring

/-! # Ordinary pure projected windows in the Row 16 R40 strip -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row16

open T2 (PowerQuotient exists_powerQuotient constant_sumFinset)
open Certificates.Row15Rates (correction)
open Certificates.Row16R40Rates (physicalException)

/-- The R40 pure projected mass bound in units of the least period. -/
noncomputable def pureRate (h : ℕ) : ℝ := (Certificates.Row16R40Rates.rate h).val

private theorem correctedRank {S : AddSubmonoid ℕ} {n x T h e : ℕ} {C : Finset (ZMod e)}
    (Q : PowerQuotient S n x T h e C) (h60 : 60 ∣ n) (hh : 3 ≤ h) :
    h * C.card + 2 + correction h e ≤ e + h := by
  cases hh₂ : Nat.beq (Nat.mod h 2) 0
  · simpa only [correction, hh₂, Bool.cond_false, add_zero] using Q.rank
  · let _ : NeZero e := ⟨Q.order_pos.ne'⟩
    have hhD := Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hh₂)
    obtain ⟨k, hk⟩ := hhD
    have hkk : h = k + k := by omega
    have hpart := Q.partial_rank k (by omega) (by omega)
    have hmiss : (n : ZMod e) ∉ (k • C) + (k • C) := by
      rw [← add_nsmul, ← hkk]
      exact Q.omits
    have hhalf := Shared.halfWordZMod e n (k • C) hmiss
    have hprod : h * C.card = 2 * (k * C.card) := by rw [hk, Nat.mul_assoc]
    rw [hprod]
    cases he₂ : Nat.beq (Nat.mod e 2) 0
    · have heOdd : Odd e := by
        rcases Nat.even_or_odd e with hev | hod
        · have hdiv := Nat.dvd_iff_mod_eq_zero.mp (even_iff_two_dvd.mp hev)
          have hflag : Nat.beq (Nat.mod e 2) 0 = true := Nat.beq_eq.mpr hdiv
          exact (Bool.false_ne_true (he₂.symm.trans hflag)).elim
        · exact hod
      have hc := hhalf.1 heOdd
      simp only [correction, hh₂, he₂, Bool.cond_true, Bool.cond_false]
      omega
    · have heEven := even_iff_two_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp he₂))
      have hnEven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans h60)
      have hc := hhalf.2 heEven hnEven
      simp only [correction, hh₂, he₂, Bool.cond_true]
      omega

private theorem orderNine_rank {n h : ℕ} {C : Finset (ZMod 9)} (h60 : 60 ∣ n) (hne : ¬ 9 ∣ n)
    (hh : 6 ≤ h) (hC : 0 ∈ C) (hmiss : (n : ZMod 9) ∉ h • C) : C.card ≤ 1 := by
  have hmod₃ := Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 60).trans h60)
  have hmod₉ : n % 9 ≠ 0 := fun h => hne (Nat.dvd_of_mod_eq_zero h)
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
    have hk' := nsmul_mem_sumFinset hC hr (hk.trans hh)
    rw [constant_sumFinset] at hk'
    exact hmiss (hhit ▸ hk')
  simpa using Finset.card_le_card hsub

/-- An admissible pure projected window obeys the R40 rate or supplies one of the
remaining physical exceptions, together with its actual quotient and strict excess. -/
theorem r40_pure_or_exception {S : AddSubmonoid ℕ} {n x T h : ℕ}
    (h60 : 60 ∣ n) (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S)
    (h₀ : 3 ≤ h) (h₁ : h ≤ 15) (hbudget : h * T + 1 ≤ n + x) :
    ((rowResidues S x T).card : ℝ) ≤ pureRate h * x ∨
      ∃ (e : ℕ) (C : Finset (ZMod e)), physicalException h e = true ∧
        PowerQuotient S n x T h e C ∧ pureRate h * x < (rowResidues S x T).card := by
  by_cases hcap : ((rowResidues S x T).card : ℝ) ≤ pureRate h * x
  · exact Or.inl hcap
  have hex := lt_of_not_ge hcap
  obtain ⟨e, C, Q⟩ := exists_powerQuotient hxS hx hn (by omega) hbudget
  cases hphysical : physicalException h e
  · have hno : ¬ e ∣ 60 := fun hd => Q.omits_order (hd.trans h60)
    have he := A10.seven_le_of_not_dvd_sixty Q.order_pos hno
    have hm : 1 ≤ C.card := Finset.card_pos.mpr ⟨0, Q.zero⟩
    have h9 (hh : h = 7) (he' : e = 9) : C.card ≤ 1 := by
      subst h e
      exact orderNine_rank h60 Q.omits_order (by decide) Q.zero Q.omits
    have hout : (C.card : ℝ) ≤ e * pureRate h := Certificates.Row16R40Rates.rank_le_rate
      h₀ h₁ he hno hm hphysical h9 (correctedRank Q h60 h₀)
    have heR : (0 : ℝ) < e := Nat.cast_pos.mpr Q.order_pos
    apply Or.inl
    apply le_of_mul_le_mul_right _ heR
    calc
      _ ≤ (C.card : ℝ) * x := by exact_mod_cast Q.capacity
      _ ≤ (e * pureRate h) * x := mul_le_mul_of_nonneg_right hout (Nat.cast_nonneg _)
      _ = _ := by ring
  · exact Or.inr ⟨e, C, hphysical, Q, hex⟩

end Erdos361.Row16
