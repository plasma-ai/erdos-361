module

public import Erdos361.Certificates.LiteralConductor.Rows
public import Erdos361.UpperBound.Anchors.ConductorRows
public import Erdos361.UpperBound.Anchors.ConductorTail
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A12: literal conductor ceilings at five orders -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Anchors

open Shared
open Certificates.LiteralConductor

/-- The ceiling for a full tail of multiples: `1/8` at order `24`, and `7/30` elsewhere. -/
noncomputable def literalCeiling (e : ℕ) : ℝ := literalCeilingQ e

/-- The literal ceilings are nonnegative and no larger than the comparison cutoff. -/
theorem literalCeiling_bounds (e : ℕ) : 0 ≤ literalCeiling e ∧ literalCeiling e ≤ 7 / 30 := by
  unfold literalCeiling literalCeilingQ
  split_ifs <;> norm_num

/-- A proper divisor carrying the class constraint belongs to the seven listed target cases. -/
private theorem literalTarget_mem {e d : ℕ} (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ))
    (hd : d ∣ e) (hd0 : 0 < d) (hde : d < e) (h420 : Nat.gcd 420 e ∣ d) :
    (e, d) ∈ literalCases := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    interval_cases d <;> norm_num at hd <;> norm_num at h420 <;> norm_num [literalCases]

/-- Normalize the eventual target by multiplication by a quotient unit. Its inverse relabels
the normalized target as the original residue and preserves each word sum. -/
private theorem literalTarget_normalize {U : Ultrafilter ℕ} {e : ℕ}
    (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ)) [NeZero e]
    {b : ZMod e} (hb0 : b ≠ 0) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (h420 : ∀ᶠ n in U, 420 ∣ n) :
    ∃ d : ℕ, (e, d) ∈ literalCases ∧ ∃ f : ZMod e ≃+ ZMod e, f (d : ZMod e) = b := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hbu⟩ := ZMod.eq_unit_mul_divisor b
  have he0 : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd he0
  have hde : d < e := (Nat.le_of_dvd he0 hd).lt_of_ne (fun h => by simp [h] at hbu; contradiction)
  let ψ := ZMod.castHom (Nat.gcd_dvd_right 420 e) (ZMod (Nat.gcd 420 e))
  obtain ⟨n, hn, hndiv⟩ := (hb.and h420).exists
  have hψb : ψ b = 0 := by
    rw [← hn, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.gcd_dvd_left 420 e).trans hndiv)
  have hψd : ψ (d : ZMod e) = 0 := by
    have h := congrArg ψ hbu
    rw [hψb, map_mul] at h
    have hu : IsUnit (ψ (u : ZMod e)) := u.isUnit.map ψ
    exact hu.mul_left_cancel (by rw [← h, mul_zero])
  have hg : Nat.gcd 420 e ∣ d := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rwa [map_natCast] at hψd)
  exact ⟨d, literalTarget_mem he hd hd0 hde hg, { u.mulLeft with map_add' := mul_add _ }, hbu.symm⟩

/-- Three labels from the positive support with zero adjoined cannot hit a target with a
zero-label tail at or below the comparison cutoff. -/
private theorem literalTarget_not_mem_triple {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a D : ℝ} {e d : ℕ} {b : ZMod e} (hP : StandingProfile U S P a)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hD0 : 0 ≤ D) (hDs : D ≤ 7 / 30)
    (htail : LabelTail U S e 0 D) (f : ZMod e ≃+ ZMod e) (hf : f (d : ZMod e) = b)
    {T : Finset (ZMod e)} (hcost : ∀ r ∈ insert 0 T, LabelCost U S e (f r) (7 / 30)) :
    (d : ZMod e) ∉ insert 0 T + insert 0 T + insert 0 T := by
  intro h
  obtain ⟨r₁₂, hr₁₂, r₃, hr₃, h₁₂₃⟩ := Finset.mem_add.mp h
  obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := Finset.mem_add.mp hr₁₂
  let w : Fin 3 → ZMod e := ![f r₁, f r₂, f r₃]
  have hw : ∑ i, w i = b := by
    simpa [w, Fin.sum_univ_three, add_assoc] using (congrArg f h₁₂₃).trans hf
  have hword : LabelCost U S e (∑ i, w i) (∑ _i : Fin 3, (7 / 30 : ℝ)) := by
    apply labelCost_sum
    intro i
    fin_cases i
    · exact hcost r₁ hr₁
    · exact hcost r₂ hr₂
    · exact hcost r₃ hr₃
  have htarget := labelTail_add_labelCost hD0 htail hword
  rw [hw, zero_add] at htarget
  have hone := one_le_of_labelTail_target hP hb htarget
  norm_num [Fin.sum_univ_three] at hone
  linarith

/-- A12 from the finite literal comparison. A full zero-label tail at the ceiling bounds
the mass through `7/30` by `1/30`, for every least-positive scale. -/
theorem literalConductor_of_labelTail_of_finite (hfin : LiteralConductorFinite)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {e : ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ)) (htail : LabelTail U S e 0 (literalCeiling e)) :
    P (7 / 30) ≤ 1 / 30 := by
  classical
  have he0 : 0 < e := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  let _ : NeZero e := ⟨he0.ne'⟩
  have hs : (0 : ℝ) ≤ 7 / 30 := by norm_num
  obtain ⟨hC0, hCs⟩ := literalCeiling_bounds e
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  have hb0 : b ≠ 0 := by
    intro h
    subst b
    linarith [one_le_of_labelTail_target hP hb htail]
  obtain ⟨d, hd, f, hf⟩ := literalTarget_normalize he hb0 hb h420
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs e
  obtain ⟨K, D, hD0, hDC, hD, hmiss, htailD⟩ :=
    exists_lastOmittedMultiple U he0 hP.le_atTop hC0 htail
  have hDs := hDC.trans hCs
  have hzero := zeroLabelMass_le_of_lastOmission he0 hP.le_atTop hs hL hD hmiss
  rw [max_eq_left hDs] at hzero
  let z (r : ZMod e) := μ (f r)
  let T := Finset.univ.filter (fun r : ZMod e => r ≠ 0 ∧ 0 < z r)
  have hT {r : ZMod e} (hr : r ∈ T) : 0 < μ (f r) := (Finset.mem_filter.mp hr).2.2
  have hT0 : 0 ∉ T := by simp [T]
  have hz0 : z 0 = μ 0 := by simp [z]
  have hzNonneg (r : ZMod e) : 0 ≤ z r := labelMass_nonneg hL (f r)
  have hzAbsent (r : ZMod e) (hr : r ∉ insert 0 T) : z r = 0 := by
    have hr0 : r ≠ 0 := fun h => hr (h ▸ Finset.mem_insert_self _ _)
    exact le_antisymm (le_of_not_gt fun h => hr (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0, h⟩))) (hzNonneg r)
  have hsite (r : ZMod e) : z r ≤ 7 / 30 := by
    by_cases hr : 0 < z r
    · have hp := labelPacking he0 hP hs hL hr
      obtain ⟨m, _, hlim⟩ := hL.least _ hr
      have hnonneg : 0 ≤ lam (f r) := ge_of_tendsto' hlim fun _ => by positivity
      change μ (f r) ≤ _
      linarith [hp.1]
    · linarith
  have hcost (r : ZMod e) (hr : r ∈ insert 0 T) : LabelCost U S e (f r) (7 / 30) := by
    have hsmall : LabelCost U S e (f r) (7 / 30 - z r) ∨ r = 0 := by
      rcases Finset.mem_insert.mp hr with h | h
      · exact Or.inr h
      · exact Or.inl (labelCost_of_width he0 hP hs hL (hT h))
    rcases hsmall with ⟨m, hm, hc⟩ | rfl
    · exact ⟨m, hm, fun ε hε => (hc ε hε).mono fun n hn => hn.trans
        (mul_le_mul_of_nonneg_right (by linarith [hzNonneg r]) (Nat.cast_nonneg n))⟩
    · simpa only [map_zero] using (show LabelCost U S e 0 (7 / 30) from
        ⟨fun _ => 0, Eventually.of_forall fun n => ⟨(S n).zero_mem, by simp⟩,
          fun ε hε => Eventually.of_forall fun n => by
            simpa only [Nat.cast_zero] using mul_nonneg (by linarith : 0 ≤ 7 / 30 + ε)
              (Nat.cast_nonneg n)⟩)
  have htriple := literalTarget_not_mem_triple hP hb hD0 hDs htailD f hf hcost
  have hw : WidthsHold e d T z := by
    refine ⟨hzNonneg, hzAbsent, hsite, ?_, ?_⟩
    · intro h _ _ w hw hsum
      have hlabel : ∑ i, f (w i) = b := by rw [← map_sum, hsum, hf]
      have hrow := labelTailRow hP hL hs he0 hb (fun i => f (w i))
        (fun i => hT (hw i)) hD0 (by simpa only [hlabel, sub_self] using htailD)
      change (∑ i, z (w i)) ≤ _ at hrow
      rw [hz0]
      constructor
      · exact hrow.trans (by linarith [show D ≤ (literalCeilingQ e : ℝ) from hDC])
      · linarith
    · intro h hh _ w hw hsum _
      have hrow := labelMass_word_le_of_absent he0 hP hs hL (fun i => f (w i)) hh
        (fun i => hT (hw i)) (by rw [← map_sum]; exact hzAbsent _ hsum)
      exact hrow
  have hcompare := hfin e d hd T hT0 htriple z hw
  have hmass : ∑ r, z r = e * P (7 / 30) :=
    (f.toEquiv.sum_comp μ).trans (sum_labelMass hP.toIsProfile hL)
  rw [hmass] at hcompare
  exact le_of_mul_le_mul_left (by simpa only [mul_one_div] using hcompare) (Nat.cast_pos.mpr he0)

/-- The literal comparison applies to every cutoff by monotonicity and the unit site bound. -/
theorem literalConductor_le_max_of_finite (hfin : LiteralConductorFinite)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {e : ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ)) (htail : LabelTail U S e 0 (literalCeiling e)) :
    P s ≤ max (1 / 30) (s - 1 / 5) := by
  have h := literalConductor_of_labelTail_of_finite hfin hP h420 he htail
  rcases le_total s (7 / 30) with hs | hs
  · have := profile_monotone hP.toIsProfile hs
    linarith [le_max_left (1 / 30 : ℝ) (s - 1 / 5)]
  · have := profile_sub_le hP.toIsProfile hs
    linarith [le_max_right (1 / 30 : ℝ) (s - 1 / 5)]

/-- A12 with the tail stated as a height bounded by the ceiling and a sublinear error term. -/
theorem literalConductor_of_finite (hfin : LiteralConductorFinite)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a δ : ℝ} {e : ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ)) (hδ : δ ≤ literalCeiling e)
    {θ : ℕ → ℝ} (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, e ∣ z → δ * n + θ n ≤ z → z ∈ S n) :
    P (7 / 30) ≤ 1 / 30 := by
  apply literalConductor_of_labelTail_of_finite hfin hP h420 he
  apply labelTail_of_error hP.le_atTop hθ
  filter_upwards [htail] with n hn
  intro z hz hbound
  exact hn z ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    ((add_le_add (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)) le_rfl).trans hbound.le)

end Erdos361.Anchors
