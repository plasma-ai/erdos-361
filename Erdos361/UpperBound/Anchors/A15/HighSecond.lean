module

public import Erdos361.UpperBound.Anchors.A15.HighTrimDonor

import Erdos361.Certificates.T6HighShell.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The second four-window shell above the joint range -/

@[expose] public section

open Filter

namespace Erdos361.A15

open Erdos361.Certificates.T6HighShell Row20 Shared

/-- Seventh-word cap used at the shifted sample of the second high strip. -/
def HighSevenGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      1 / 20 ≤ a → a ≤ 1223 / 23100 → benchmark < P anchor →
      windowMass P a (anchor - 3 * a) ≤ a / 6

private theorem second_shell_profile (hdouble : DoubledGate) (hseven : HighSevenGate) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1 / 20 ≤ a) (har : a ≤ 1223 / 23100) (hex : benchmark < P anchor) :
    P anchor ≤ (11 / 12) * a + P (anchor - 4 * a) := by
  let t (i : ℕ) := anchor - (i : ℝ) * a
  let z (i : ℕ) := windowMass P a (t i)
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1 / 20).trans_le hal
  have hmin : (27 / 1000 : ℝ) ≤ a := (by norm_num : (27 / 1000 : ℝ) ≤ 1 / 20).trans hal
  have htop (i : ℕ) : t i ≤ anchor := sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) ha.le)
  have hlo (i : ℕ) (hi : i ≤ 3) : 0 ≤ t i := by
    have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
    have hm := mul_le_mul_of_nonneg_right hi' ha.le
    norm_num [t, anchor]
    linarith only [hm, har]
  have hpair := hdouble U S P a hP hS hex hmin (t 0) (t 2) (hlo 0 (by decide)) (htop 0)
    (hlo 2 (by decide)) (htop 2) (by norm_num [t, anchor] at hal ⊢; linarith only [hal])
  have hdiag := hdouble U S P a hP hS hex hmin (t 1) (t 1) (hlo 1 (by decide)) (htop 1)
    (hlo 1 (by decide)) (htop 1) (by norm_num [t, anchor] at hal ⊢; linarith only [hal])
  have hsept := hseven U S P a hP hS hal har hex
  have htotal : P anchor = z 0 + z 1 + z 2 + z 3 + P (anchor - 4 * a) := by
    have hstep (i : ℕ) : t i - a = t (i + 1) := by dsimp [t]; push_cast; ring
    simp only [z, windowMass, hstep]
    simp [t]
  change z 0 + z 2 ≤ a / 2 at hpair
  change z 1 + z 1 ≤ a / 2 at hdiag
  change z 3 ≤ a / 6 at hsept
  linarith only [htotal, hpair, hdiag, hsept]

/-- The second high strip follows from the doubled and sevenfold comparisons
and the finite translated donor seams. -/
theorem highSecondBound (hdouble : DoubledGate) (hseven : HighSevenGate) :
    ScaledPrefixBound 420 anchor benchmark (1 / 20) (1223 / 23100) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hal har hex
  let t := anchor - 4 * a
  let p := P t
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1 / 20).trans_le hal
  have hpf : benchmark - (11 / 12) * a < p := by
    linarith only [second_shell_profile hdouble hseven hP hS hal har hex, hex]
  have hp : 0 < p := by norm_num [benchmark] at hpf; linarith only [hpf, har]
  have ht : 0 ≤ t := by norm_num [t, anchor]; linarith only [har]
  obtain ⟨D, -⟩ := exists_donorGeometry_at_cutoff hP ht hp (hS.mono fun _ hn => hn.2)
  let d := D.step
  let k := D.parameter
  let b := a + D.span
  let f := firstArity d k
  have hd : 0 < d := D.positive.1
  have hk : 0 < k := D.positive.2
  have hdk : d * k ≤ 6 := by
    by_contra! h
    have h7 : (7 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    have hpack : (d : ℝ) * k * p ≤ D.span := D.packing.1
    have htop : D.span ≤ t - a := D.packing.2.2
    norm_num [t, anchor, benchmark] at htop hpf
    linarith only [hpack, htop, hpf, har, mul_le_mul_of_nonneg_right h7 hp.le]
  have hd₆ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk₆ := (Nat.le_mul_of_pos_left k hd).trans hdk
  have hsteps : ∀ i : Fin 7, 0 < i.val → i.val ∣ 420 := by decide +kernel
  have hd420 : d ∣ 420 := hsteps ⟨d, by omega⟩ hd
  have hfirst : 2 * k ≤ f := firstArity_ge_seven hd (hd₆.trans (by decide)) (hk₆.trans (by decide))
  have hdiv (m : ℕ) : d ∣ f + m * d := Nat.dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hcompat (m : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod d) = ((f + m * d : ℕ) : ZMod d) * D.residue := by
    filter_upwards [hS] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn.1),
      (ZMod.natCast_eq_zero_iff _ d).mpr (hdiv m), zero_mul]
  let q : Fin 3 → ℝ := ![b, a, p]
  have hbase : ∀ r ∈ secondShellRows d k, r.Holds q := by
    intro r hr
    simp only [secondShellRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Bound.Holds, Fin.sum_univ_three, q, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    · exact har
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
  · apply infeasible_sound (secondShell_left hd hk hdk) q
    simpa only [List.mem_cons] using fun r hr => hr.elim (fun e => e ▸ hleft hfirstrow) (hbase r)
  · let h := f + m * d
    have hh : h ≤ 20 := by
      by_contra! hbad
      have hrange : (21 : ℝ) ≤ h := by exact_mod_cast hbad
      have hbound : (h : ℝ) * a ≤ 1 := by exact_mod_cast hm
      nlinarith only [mul_le_mul_of_nonneg_right hrange ha.le, hbound, hal]
    have hbefore' := hright (h := h) (by exact_mod_cast hbefore)
    have hafter' := hleft (h := h + d) (by
      push_cast
      have heq : (f : ℝ) + ((m : ℝ) + 1) * d = (h : ℝ) + d := by dsimp [h]; push_cast; ring
      rwa [heq] at hafter)
    apply infeasible_sound (secondShell_seam hd hk hdk (Nat.le_add_right _ _) hh (hdiv m)) q
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hbefore'
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hafter'
    exact hbase r hr

end Erdos361.A15
