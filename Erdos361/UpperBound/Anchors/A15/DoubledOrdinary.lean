module

public import Erdos361.UpperBound.Anchors.A15.DoubledLargePhysical
public import Erdos361.UpperBound.Anchors.A15.DoubledOrdinaryCensus
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Ordinary bounded contracted quotients in the doubled gate -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.A15

open Shared T6

private theorem zero_width_units :
    (921 / 3080 - 27 / 1000 : ℝ) ≤ (doubledWidthUnits 0 : ℝ) / 100000000 := by
  norm_num [doubledWidthUnits, List.getD]

private theorem repeated_width_units {h : ℕ} (hh : 0 < h) (hmax : h ≤ 19) :
    (921 / 3080 - (527 / 1000) / h : ℝ) ≤ (doubledWidthUnits h : ℝ) / 100000000 := by
  interval_cases h <;> norm_num [doubledWidthUnits, List.getD]

/-- The checked integer budget bounds the physical width sum at this cardinality. -/
theorem doubled_rank_width_cap_at_cardinality {e m : ℕ} {first : ℕ → ℝ} (hodd : Odd e)
    (hm : m ≤ (e - 1) / 2) (hmin : ∀ j ∈ Finset.Icc 1 m, (27 / 1000 : ℝ) ≤ first j)
    (hpair : ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      j + k = (e + 1) / 2 → (527 / 1000 : ℝ) ≤ first j + first k)
    (hfloor : ∀ j ∈ Finset.Icc 1 m, ∀ h : ℕ, 0 < h →
      (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 420 → contractedRank e d ≤ h * (j * d / e)) →
      (527 / 1000 : ℝ) / h ≤ first j) (hcheck : checkDoubledCardinality e m = true) :
    (921 / 3080 - 27 / 1000 : ℝ) + ∑ j ∈ Finset.Icc 1 m, (921 / 3080 - first j) ≤
      (e : ℝ) * (3 / 56) := by
  let r := min m ((e - 1) / 2 - m)
  have hrm : r ≤ m := min_le_left _ _
  have hsamples (j : ℕ) (hj : j ∈ Finset.Icc 1 r) :
      921 / 3080 - first j ≤ (doubledWidthUnits (doubledRepetitions e j) : ℝ) / 100000000 := by
    have hjb := Finset.mem_Icc.mp hj
    have hj' : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hjb.1, hjb.2.trans hrm⟩
    by_cases hz : doubledRepetitions e j = 0
    · rw [hz]
      exact (sub_le_sub_left (hmin j hj') _).trans zero_width_units
    · have hpos := Nat.pos_of_ne_zero hz
      have hf := hfloor j hj' (doubledRepetitions e j) hpos fun d _ hd h420 =>
        doubledRepetitions_hit hodd hd h420 hpos
      exact (sub_le_sub_left hf _).trans (repeated_width_units hpos (doubledRepetitions_le e j))
  have hsmall : ∑ j ∈ Finset.Icc 1 r, ((921 / 3080 : ℝ) - first j) ≤
      ((∑ j ∈ Finset.Icc 1 r, doubledWidthUnits (doubledRepetitions e j) : ℕ) : ℝ) / 100000000 := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum hsamples
  have hpaired : ∑ j ∈ Finset.Ioc r m, ((921 / 3080 : ℝ) - first j) ≤
      (((m - r) * doubledWidthUnits 2 : ℕ) : ℝ) / 100000000 := by
    have hp := doubled_paired_width_sum (r := r) hodd hm rfl hpair
    have h := mul_le_mul_of_nonneg_left (repeated_width_units (by decide : 0 < 2) (by decide))
      (Nat.cast_nonneg (α := ℝ) (m - r))
    exact hp.trans (by simpa only [Nat.cast_mul, mul_div_assoc, Nat.cast_ofNat] using h)
  have hsplit : Finset.Icc 1 r ∪ Finset.Ioc r m = Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Ioc r m) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hsplit, Finset.sum_union hdisj]
  refine (add_le_add zero_width_units (add_le_add hsmall hpaired)).trans ?_
  rw [← add_div, ← add_div]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 100000000)).mpr
  have hc := doubledCensusAt_of_check hm hcheck
  change 56 * (doubledWidthUnits 0 + ∑ j ∈ Finset.Icc 1 r, doubledWidthUnits (doubledRepetitions e j) +
    (m - r) * doubledWidthUnits 2) ≤ 3 * 100000000 * e at hc
  have hR : (56 : ℝ) * ((doubledWidthUnits 0 : ℝ) +
      ((∑ j ∈ Finset.Icc 1 r, doubledWidthUnits (doubledRepetitions e j) : ℕ) : ℝ) +
      (((m - r) * doubledWidthUnits 2 : ℕ) : ℝ)) ≤ (3 : ℝ) * 100000000 * e := by exact_mod_cast hc
  linarith only [hR]

/-- The checked ordinary census bounds every occupied cardinality. -/
theorem ordinary_doubled_rank_width_cap {e : ℕ} (he : e ∈ ordinaryDoubledOrders) :
    DoubledRankWidthCap e := by
  intro hodd m first hm hmin hpair hfloor
  exact doubled_rank_width_cap_at_cardinality hodd hm hmin hpair hfloor (ordinaryDoubledCardinality_checked he hm)

/-- An ordinary bounded order satisfies the physical prefix cap whenever
its contracted support has the doubled tail height. -/
theorem profile_le_of_ordinary_doubled_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} (hP : StandingProfile U S P a)
    (he : e ∈ ordinaryDoubledOrders) (ha : 27 / 1000 ≤ a)
    (T : Finset (ZMod e)) (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hc : ContractedTailRanks T b) (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r (1 / 2 - a))
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) :
    P (921 / 3080) ≤ 3 / 56 := by
  by_cases ha' : a ≤ (921 / 3080 : ℝ)
  · have he₀ : 0 < e := by omega
    have : NeZero e := ⟨he₀.ne'⟩
    have h1 : IsUnit ((1 : ℕ) : ZMod e) := by simp
    obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 921 / 3080) he₀ h1
    exact profile_le_of_doubled_rank_width_cap D hP (ordinary_doubled_rank_width_cap he) hE ha ha'
      (by linarith only [ha']) (by linarith only [ha]) T b hT₀ hT hc htail hclass hb
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge ha')]
    norm_num

/-- The physical prefix cap required at the seven exceptional doubled orders. -/
def ExceptionalDoubledTailCap : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n : ℕ in U, 420 ∣ n) → 27 / 1000 ≤ a →
    ∀ (d : ℕ) (L : Finset (ZMod d)) (b : ZMod d), d ∈ doubledExceptionalOrders →
      0 ∈ L → 2 * L.card + 1 = d → b ∉ L + L → ContractedTailRanks L b →
      (∀ᶠ n : ℕ in U, (n : ZMod d) = b) → (∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (1 / 2 - a)) →
      P (921 / 3080) ≤ 3 / 56

/-- The ordinary census leaves only the seven exceptional physical caps in
the doubled gate. -/
theorem smallDoubledTailCap_of_exceptionalDoubledTailCap (hex : ExceptionalDoubledTailCap) :
    SmallDoubledTailCap := by
  intro U S P a hP hclass ha d L b hd hdb hd420 hL₀ hL hb hc htarget htail
  by_cases hspecial : d ∈ doubledExceptionalOrders
  · exact hex U S P a hP hclass ha d L b hspecial hL₀ hL hb hc htarget htail
  · have hodd : Odd d := ⟨L.card, by omega⟩
    exact profile_le_of_ordinary_doubled_tail hP (mem_ordinaryDoubledOrders hd hdb hodd hd420 hspecial)
      ha L b hL₀ hL hc htail hclass htarget

end Erdos361.A15
