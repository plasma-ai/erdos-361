module

public import Erdos361.UpperBound.Anchors.A15.DonorGeometry
public import Erdos361.UpperBound.Rows.Row20.Basic

import Erdos361.Certificates.T6HighShell.Third
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two surviving translated donors in the third high interval -/

@[expose] public section

open Filter

namespace Erdos361.A15

open Shared Row20 Erdos361.Certificates.T6HighShell

/-- The lower prefix in the diverging case has a unit or step-three donor
at its retained consecutive arity seam. -/
theorem highThird_donor_of_floor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5)
    (hpf : benchmark - 7 * a / 8 < P (anchor - 4 * a)) :
    let p := P (anchor - 4 * a)
    ∃ (D : DonorGeometry U S a (anchor - 4 * a) p) (h : ℕ),
      D.parameter = 1 ∧ ((D.step = 1 ∧ h = 16) ∨ (D.step = 3 ∧ h = 15)) ∧
      (h : ℝ) * a + ((h : ℝ) - 2) * D.span + 2 * D.step * p ≤ 1 ∧
      1 ≤ ((h : ℝ) + D.step) * a + 2 * D.span - 2 * D.step * p := by
  let t := anchor - 4 * a
  let p := P t
  change benchmark - 7 * a / 8 < p at hpf
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1223 / 23100).trans_le hal
  have hp : 0 < p := by norm_num [benchmark, anchor] at hpf har; linarith only [hpf, har]
  have ht : 0 ≤ t := by norm_num [t, anchor] at har ⊢; linarith only [har]
  obtain ⟨D, -⟩ := exists_donorGeometry_at_cutoff hP ht hp (hS.mono fun _ hn => hn.2)
  let d := D.step
  let k := D.parameter
  let b := a + D.span
  let f := firstArity d k
  have hd : 0 < d := D.positive.1
  have hk : 0 < k := D.positive.2
  have hdk : d * k ≤ 4 := by
    by_contra! h
    have h5 : (5 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    have hpack : (d : ℝ) * k * p ≤ D.span := D.packing.1
    have htop : D.span ≤ t - a := D.packing.2.2
    norm_num [t, anchor, benchmark] at htop hpf
    linarith only [hpack, htop, hpf, hal, mul_le_mul_of_nonneg_right h5 hp.le]
  have hd₄ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk₄ := (Nat.le_mul_of_pos_left k hd).trans hdk
  have hsteps : ∀ i : Fin 5, 0 < i.val → i.val ∣ 420 := by decide +kernel
  have hd420 : d ∣ 420 := hsteps ⟨d, by omega⟩ hd
  have hfirst : 2 * k ≤ f := firstArity_ge hd (hd₄.trans (by decide)) (hk₄.trans (by decide))
  have hdiv (m : ℕ) : d ∣ f + m * d := Nat.dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hcompat (m : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod d) = ((f + m * d : ℕ) : ZMod d) * D.residue := by
    filter_upwards [hS] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn.1),
      (ZMod.natCast_eq_zero_iff _ d).mpr (hdiv m), zero_mul]
  let q : Fin 3 → ℝ := ![b, a, p]
  have hbase : ∀ r ∈ thirdShellRows d k, r.Holds q := by
    intro r hr
    simp only [thirdShellRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Bound.Holds, Fin.sum_univ_three, q, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    · norm_num [anchor] at har
      linarith only [har]
    · linarith only [hal]
    · have hp := D.packing.2.2
      norm_num [t, anchor] at hp ⊢
      dsimp [b]
      linarith only [hp]
    · dsimp [b]
      linarith only [D.packing.1]
    · dsimp [b]
      linarith only [D.packing.2.1]
    · norm_num [benchmark] at hpf
      linarith only [hpf]
  have hleft {h : ℕ} (hh : 1 ≤ (h : ℝ) * a + 2 * k * D.span -
      (k : ℝ) * (k + 1) * d * p) : (leftRow d k h).Holds q := by
    norm_num [leftRow, Bound.Holds, Fin.sum_univ_three, q, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    dsimp [b]
    nlinarith only [hh]
  have hright {h : ℕ} (hh : (h : ℝ) * a + ((h : ℝ) - 2 * k) * D.span +
      (k : ℝ) * (k + 1) * d * p ≤ 1) : (rightRow d k h).Holds q := by
    norm_num [rightRow, Bound.Holds, Fin.sum_univ_three, q, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    dsimp [b]
    nlinarith only [hh]
  rcases D.bracket ha hp.le hfirst hd hcompat with hfirstrow | ⟨m, hm, hbefore, hafter⟩
  · exfalso
    apply infeasible_sound (thirdShell_left hd hk hdk) q
    simpa only [List.mem_cons] using fun r hr => hr.elim (fun e => e ▸ hleft hfirstrow) (hbase r)
  · let h := f + m * d
    have hh : h ≤ 18 := by
      by_contra! hbad
      have hrange : (19 : ℝ) ≤ h := by exact_mod_cast hbad
      have hbound : (h : ℝ) * a ≤ 1 := by exact_mod_cast hm
      linarith only [mul_le_mul_of_nonneg_right hrange ha.le, hbound, hal]
    have hbefore' : (h : ℝ) * a + ((h : ℝ) - 2 * k) * D.span + (k : ℝ) * (k + 1) * d * p ≤ 1 := by
      exact_mod_cast hbefore
    have hafter' : 1 ≤ ((h + d : ℕ) : ℝ) * a + 2 * k * D.span - (k : ℝ) * (k + 1) * d * p := by
      push_cast
      have heq : (f : ℝ) + ((m : ℝ) + 1) * d = (h : ℝ) + d := by dsimp [h]; push_cast; ring
      rwa [heq] at hafter
    rcases thirdShell_seam hd hk hdk (Nat.le_add_right _ _) hh (hdiv m) with hcase | hfalse
    · have hcase' : (d = 1 ∧ k = 1 ∧ h = 16) ∨ (d = 3 ∧ k = 1 ∧ h = 15) := by
        change thirdSeam d k h = true at hcase
        simpa only [thirdSeam, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] using hcase
      have hk' : k = 1 := hcase'.elim (fun h => h.2.1) (fun h => h.2.1)
      refine ⟨D, h, hk', hcase'.imp (fun h => ⟨h.1, h.2.2⟩) (fun h => ⟨h.1, h.2.2⟩), ?_, ?_⟩
      · norm_num [hk', d] at hbefore' ⊢
        linarith only [hbefore']
      · norm_num [hk', d, Nat.cast_add] at hafter' ⊢
        linarith only [hafter']
    · exfalso
      apply infeasible_sound hfalse q
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hright hbefore'
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hleft hafter'
      exact hbase r hr

end Erdos361.A15
