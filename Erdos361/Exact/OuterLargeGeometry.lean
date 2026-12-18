module

public import Erdos361.Exact.OuterLargeData
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Outer.Bands.TrimWindow
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The lattice of a primitive outer prefix

The common residue of the prefix is a unit, so the compatible
arities form a progression. Its first crossing of the upper span
bound determines the two gap inequalities.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {k : ℕ}

/-- Every prime common to the residue and the step would divide
the entire prefix. -/
private theorem outer_large_unit (C : A10.PrefixDonor U S P a s)
    (hg : OuterGcd U S s) : IsUnit C.r := by
  obtain ⟨n, hclass, hleast, hn⟩ := (C.prefix_class.and (C.least_class.and hg)).exists
  let x := leastPositive (S n)
  have hdiv : Nat.gcd x C.d ∣ (prefixMembers (S n) ⌊s * n⌋₊).gcd id := by
    apply Finset.dvd_gcd
    intro z hz
    obtain ⟨⟨hz0, hzE⟩, hzS⟩ := mem_prefixMembers.mp hz
    have hmod : z ≡ x [MOD C.d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      ((hclass z hz0 hzE hzS).trans hleast.symm)
    exact Nat.modEq_zero_iff_dvd.mp ((hmod.of_dvd (Nat.gcd_dvd_right x C.d)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left x C.d)))
  rw [hn] at hdiv
  rw [← hleast]
  exact (ZMod.isUnit_iff_coprime x C.d).mpr (Nat.eq_one_of_dvd_one hdiv)

/-- Fix the target class, then take the first compatible arity
strictly past the crossing. -/
private theorem outer_large_first {d : ℕ} {r : ZMod d} {p : ℝ}
    (U : Ultrafilter ℕ) (hd : 0 < d) (hr : IsUnit r) (hp : 0 < p) :
    ∃ j : ℕ, (∀ᶠ n : ℕ in U, (n : ZMod d) = j * r) ∧ 2 < (j : ℝ) * p ∧
      (d ≤ j → ((j : ℝ) - d) * p ≤ 2) := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨b, hb⟩ := Shared.exists_eventually_eq_of_finite U (fun n : ℕ => (n : ZMod d))
  have hex : ∃ j : ℕ, b = j * r ∧ 2 < (j : ℝ) * p := by
    obtain ⟨u, hu⟩ := hr
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / p)
    refine ⟨(b * ↑u⁻¹).val + d * m, ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]
    · apply (div_lt_iff₀ hp).mp
      apply hm.trans_le
      exact_mod_cast (Nat.le_mul_of_pos_left m hd).trans (Nat.le_add_left _ _)
  let j := Nat.find hex
  obtain ⟨hclass, hj⟩ : b = j * r ∧ 2 < (j : ℝ) * p := Nat.find_spec hex
  refine ⟨j, hb.mono fun _ hn => hn.trans hclass, hj, ?_⟩
  intro h
  by_contra! hlt
  apply Nat.find_min hex (show j - d < j by omega)
  rw [Nat.cast_sub h, Nat.cast_sub h, ZMod.natCast_self, sub_zero]
  exact ⟨hclass, hlt⟩

/-- Step two forces odd prefix terms and an even compatible arity. -/
private theorem outer_large_odd (D : OuterProfileData U S P a s k)
    (C : A10.PrefixDonor U S P a s) (hr : IsUnit C.r) {j : ℕ}
    (hclass : ∀ᶠ n : ℕ in U, (n : ZMod C.d) = j * C.r) (hd : C.d = 2) :
    2 ∣ j ∧ ∀ᶠ n in U, ∀ x ∈ prefixMembers (S n) ⌊s * n⌋₊, Odd x := by
  have : Nontrivial (ZMod C.d) := by rw [hd]; infer_instance
  constructor
  · obtain ⟨n, hn, hdiv⟩ := (hclass.and D.hd).exists
    have hzero := (ZMod.natCast_eq_zero_iff n C.d).mpr
      (hdiv C.d C.d_pos (by have := D.hk; omega))
    rw [← hd]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    exact hr.mul_right_cancel (hn.symm.trans (by rw [hzero, zero_mul]))
  · filter_upwards [C.prefix_class] with n h
    intro x hx
    obtain ⟨⟨hx0, hxE⟩, hxS⟩ := mem_prefixMembers.mp hx
    have hnot : ¬ C.d ∣ x := fun hdiv =>
      hr.ne_zero ((h x hx0 hxE hxS).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hdiv))
    rw [hd] at hnot
    rw [Nat.odd_iff]
    omega

/-- When the step is one, a block starting before the target and
wider than the least member would reach the target by padding. -/
private theorem outer_large_reserve (D : OuterProfileData U S P a s k)
    (C : A10.PrefixDonor U S P a s) (hd : C.d = 1) (H : ℕ) (hH : 2 * C.k ≤ H)
    (hl : C.left H < 1) : C.right H - C.left H ≤ a := by
  have : Subsingleton (ZMod C.d) := by rw [hd]; infer_instance
  by_contra! hw
  have hleft := (C.lower_limit H).eventually (gt_mem_nhds hl)
  have hwidth := D.hP.scale.eventually_lt ((C.upper_limit H).sub (C.lower_limit H)) hw
  have hnpos : ∀ᶠ n : ℕ in U, 0 < n := D.hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, hmem, hx, hom, hn, hl', hw'⟩ := ((C.contains H hH).and (D.hx.and
    (D.hP.omits.and (hnpos.and (hleft.and hwidth))))).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : C.lower H n ≤ n := by
    have h₀ := (div_lt_iff₀ hn').mp hl'
    exact_mod_cast (show (C.lower H n : ℝ) ≤ n by linarith)
  have hW : ((C.lower H n + leastPositive (S n) : ℕ) : ℝ) ≤ C.upper H n := by
    rw [← sub_div] at hw'
    rw [Nat.cast_add]
    linarith [(div_lt_div_iff_of_pos_right hn').mp hw']
  obtain ⟨z, hzL, hzU, hzn, hz⟩ := exists_pad_in_interval hx hL le_rfl
  have hzS := hmem z (Subsingleton.elim _ _) hzL ((Nat.cast_le.mpr hzU).trans hW)
  exact hom (Shared.padding _ _ _ _ (leastPositive_mem_of_pos hx) hzS hzn hz)

/-- The limiting lattice and the first compatible arity for a primitive
prefix of competitive size. -/
theorem outer_large_geometry (D : OuterProfileData U S P a s k) (hg : OuterGcd U S s) :
    ∃ (d κ j : ℕ) (b : ℝ), OuterLargeGeometry U S P a s k d κ j b := by
  have hp : 0 < P s := lt_of_lt_of_le
    (lt_of_lt_of_le (by unfold bandBaseline; positivity : 0 < bandBaseline k)
      (show bandBaseline k ≤ bandBase k s from le_max_left _ _)) D.hm
  obtain ⟨C, hwidth, y, hy, hy'⟩ :=
    A10.exists_prefixDonor_with_top D.hP (D.ha.trans D.hs) hp
  have hr := outer_large_unit C hg
  have hpos : 0 < a + C.b + C.d * P s := by
    have ha := D.ha
    have hb := ha.trans C.b_ge
    have hd := C.d_pos
    positivity
  obtain ⟨j, hclass, hj, hprev⟩ := outer_large_first U C.d_pos hr hpos
  have hleft (H : ℕ) : C.left H = H * a + outerLargeLoss C.d C.k a C.b (P s) := by
    unfold A10.PrefixDonor.left outerLargeLoss
    ring
  have hright (H : ℕ) : C.right H = H * C.b - outerLargeLoss C.d C.k a C.b (P s) := by
    unfold A10.PrefixDonor.right outerLargeLoss
    ring
  refine ⟨C.d, C.k, j, C.b, C.d_pos, C.k_pos, C.b_le, ?_, ?_, hj,
    fun h => hprev (by omega), ⟨y, hy, ?_⟩, outer_large_odd D C hr hclass, ?_, ?_⟩
  · linarith only [C.span]
  · linarith only [hwidth]
  · exact hy'.mono fun _ hn _ hx => (Finset.mem_Icc.mp (hn.1 hx)).2
  · intro h
    have hgap := C.no_straddle D.hP h hclass
    rw [hleft, hright] at hgap
    exact or_iff_not_imp_left.mpr fun hl => le_of_not_gt fun hu => hgap ⟨lt_of_not_ge hl, hu⟩
  · intro hd H hH hl
    have hreserve := outer_large_reserve D C hd H hH (by rwa [hleft])
    rw [hleft, hright] at hreserve
    linarith

end Erdos361.Reciprocal
