module

public import Erdos361.UpperBound.Anchors.A15.HighTrimDonor
public import Erdos361.UpperBound.Anchors.A15.PureSixGates

import Erdos361.Certificates.T6HighShell.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The first four-window shell above the joint range -/

@[expose] public section

open Filter

namespace Erdos361.A15

open Erdos361.Certificates.T6HighShell Row20 Shared

private theorem first_shell_profile (hdouble : DoubledGate) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : highStart ≤ a) (har : a ≤ 1 / 20) (hex : benchmark < P anchor) :
    P anchor ≤ (41 / 44) * a + P (anchor - 4 * a) := by
  let t (i : ℕ) := anchor - (i : ℝ) * a
  let z (i : ℕ) := windowMass P a (t i)
  have ha : 0 < a := (by norm_num [highStart] : 0 < highStart).trans_le hal
  have hmin : (27 / 1000 : ℝ) ≤ a := (by norm_num [highStart] : 27 / 1000 ≤ highStart).trans hal
  have htop (i : ℕ) : t i ≤ anchor := sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) ha.le)
  have hlo (i : ℕ) (hi : i ≤ 3) : 0 ≤ t i := by
    have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
    have hm := mul_le_mul_of_nonneg_right hi' ha.le
    norm_num [t, anchor]
    linarith only [hm, har]
  have hpair := hdouble U S P a hP hS hex hmin (t 0) (t 2) (hlo 0 (by decide)) (htop 0)
    (hlo 2 (by decide)) (htop 2) (by norm_num [t, anchor, highStart] at hal ⊢; linarith only [hal])
  have hdiag := hdouble U S P a hP hS hex hmin (t 1) (t 1) (hlo 1 (by decide)) (htop 1)
    (hlo 1 (by decide)) (htop 1) (by norm_num [t, anchor, highStart] at hal ⊢; linarith only [hal])
  have hsix := highPureSixGate U S P a hP hS hal (har.trans (by norm_num [exteriorStart])) hex
    (t 3) (hlo 3 (by decide)) (htop 3) (by norm_num [t, anchor, highStart] at hal ⊢; linarith only [hal])
  have htotal : P anchor = z 0 + z 1 + z 2 + z 3 + P (anchor - 4 * a) := by
    have hstep (i : ℕ) : t i - a = t (i + 1) := by dsimp [t]; push_cast; ring
    simp only [z, windowMass, hstep]
    simp [t]
  change z 0 + z 2 ≤ a / 2 at hpair
  change z 1 + z 1 ≤ a / 2 at hdiag
  change z 3 ≤ 2 * a / 11 at hsix
  linarith only [htotal, hpair, hdiag, hsix]

/-- The first high strip follows from the doubled comparison, the proved ordinary
sixfold gate, and the finite translated donor seams. -/
theorem highFirstBound (hdouble : DoubledGate) :
    ScaledPrefixBound 420 anchor benchmark highStart (1 / 20) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hal har hex
  let t := anchor - 4 * a
  let p := P t
  have ha : 0 < a := (by norm_num [highStart] : 0 < highStart).trans_le hal
  have hpf : benchmark - (41 / 44) * a < p := by
    linarith only [first_shell_profile hdouble hP hS hal har hex, hex]
  have hp : 0 < p := by norm_num [benchmark] at hpf; linarith only [hpf, har]
  have ht : 0 ≤ t := by norm_num [t, anchor]; linarith only [har]
  obtain ⟨D, hzero⟩ := exists_donorGeometry_at_cutoff hP ht hp (hS.mono fun _ hn => hn.2)
  let d := D.step
  let k := D.parameter
  let b := a + D.span
  let early : Bool := decide (a ≤ 307 / 6160)
  let s := firstShellPeriod early d
  let f := firstArity s k
  have hd : 0 < d := D.positive.1
  have hk : 0 < k := D.positive.2
  have hdk : d * k ≤ 7 := by
    by_contra! h
    have h8 : (8 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    have hpack : (d : ℝ) * k * p ≤ D.span := D.packing.1
    have htop : D.span ≤ t - a := D.packing.2.2
    norm_num [t, anchor, benchmark] at htop hpf
    linarith only [hpack, htop, hpf, har, mul_le_mul_of_nonneg_right h8 hp.le]
  have hd₇ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk₇ := (Nat.le_mul_of_pos_left k hd).trans hdk
  have hsteps : ∀ i : Fin 8, 0 < i.val → i.val ∣ 420 := by decide +kernel
  have hd420 : d ∣ 420 := hsteps ⟨d, by omega⟩ hd
  have hs : 0 < s := by by_cases he : a ≤ 307 / 6160 <;> simp [s, firstShellPeriod, early, he, hd]
  have hs₇ : s ≤ 7 := by by_cases he : a ≤ 307 / 6160 <;> simp [s, firstShellPeriod, early, he, hd₇]
  have hfirst : 2 * k ≤ f := firstArity_ge_seven hs hs₇ hk₇
  have hdiv (m : ℕ) : s ∣ f + m * s := Nat.dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hcompat (m : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod d) = ((f + m * s : ℕ) : ZMod d) * D.residue := by
    filter_upwards [hS] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn.1)]
    by_cases he : a ≤ 307 / 6160
    · have hr : D.residue = 0 := hzero (by norm_num [t, anchor]; linarith only [he])
      rw [hr, mul_zero]
    · have heq : s = d := by simp [s, firstShellPeriod, early, he]
      rw [(ZMod.natCast_eq_zero_iff _ d).mpr (heq ▸ hdiv m), zero_mul]
  let q : Fin 3 → ℝ := ![b, a, p]
  have hbase : ∀ r ∈ firstShellRows early d k, r.Holds q := by
    intro r hr
    simp only [firstShellRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Bound.Holds, Fin.sum_univ_three, q, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    · by_cases he : a ≤ 307 / 6160
      · simp [early, he]
      · simpa [early, he] using har
    · norm_num [highStart] at hal
      by_cases he : a ≤ 307 / 6160 <;> norm_num [early, he] <;> linarith only [hal, he]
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
  rcases D.bracket ha hp.le hfirst hs hcompat with hfirstrow | ⟨m, hm, hbefore, hafter⟩
  · apply infeasible_sound (firstShell_left (early := early) hd hk hdk) q
    simpa only [List.mem_cons] using fun r hr => hr.elim (fun e => e ▸ hleft hfirstrow) (hbase r)
  · let h := f + m * s
    have hh : h ≤ firstShellCap early := by
      by_contra! hbad
      have hrange : ((firstShellCap early : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast hbad
      have hbound : (h : ℝ) * a ≤ 1 := by exact_mod_cast hm
      have hmul := mul_le_mul_of_nonneg_right hrange ha.le
      by_cases he : a ≤ 307 / 6160
      · norm_num [firstShellCap, early, he, highStart] at hmul hal
        linarith only [hmul, hbound, hal]
      · norm_num [firstShellCap, early, he] at hmul
        linarith only [hmul, hbound, he]
    have hbefore' := hright (h := h) (by exact_mod_cast hbefore)
    have hafter' := hleft (h := h + s) (by
      push_cast
      have heq : (f : ℝ) + ((m : ℝ) + 1) * s = (h : ℝ) + s := by dsimp [h]; push_cast; ring
      rwa [heq] at hafter)
    apply infeasible_sound (firstShell_seam (early := early) hd hk hdk (Nat.le_add_right _ _) hh (hdiv m)) q
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hbefore'
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hafter'
    exact hbase r hr

/-- The three internal high pieces between the proved first and last strips. -/
def HighMiddleBound : Prop := ScaledPrefixBound 420 anchor benchmark (1 / 20) (1223 / 20020)

/-- The only remaining high-scale bound lies between the first and last shells. -/
theorem highScaleBound_of_middle (hmiddle : HighMiddleBound) (hdouble : DoubledGate) : HighScaleBound := by
  apply highScaleBound_of_inner _ hdouble highPureSixGate
  apply ScaledPrefixBound.of_cover
  intro a hal har
  by_cases h : a ≤ 1 / 20
  · exact ⟨_, _, hal, h, highFirstBound hdouble⟩
  · exact ⟨_, _, le_of_not_ge h, har, hmiddle⟩

end Erdos361.A15
