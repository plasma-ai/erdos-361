module

public import Erdos361.Exact.LongThirdData
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A gap above the prefix bounds the mass in each residue class -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

open Shared

/-- Reflect one residue class in an omitted sum of twice that label.
The original and reflected sites are disjoint and share a label. -/
private theorem long_third_reflect {e E y : ℕ} [NeZero e] {S : AddSubmonoid ℕ}
    {r : ZMod e} (hE : E ≤ y) (hy : y ∉ S) (hr : (y : ZMod e) = r + r) :
    2 * (e * (labelMembers S E e r).card) ≤ y + e := by
  let A := labelMembers S E e r
  let f (z : ℕ) := y - z
  have hle (z : ℕ) (hz : z ∈ A) : z ≤ y := (mem_labelMembers.mp hz).2.1.trans hE
  have hinj : Set.InjOn f A := by
    intro u hu v hv h
    have := hle u hu
    have := hle v hv
    unfold f at h
    omega
  have hdis : Disjoint A (A.image f) := by
    refine Finset.disjoint_left.mpr fun z hz h => ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    have hadd := S.add_mem (mem_labelMembers.mp hz).2.2.1 (mem_labelMembers.mp hu).2.2.1
    exact hy (by rwa [show f u + u = y from Nat.sub_add_cancel (hle u hu)] at hadd)
  have hcount := card_mul_le_of_same_label (NeZero.pos e) (lo := 0) (hi := y)
    (A ∪ A.image f) r (by
      intro z hz
      rcases mem_union.mp hz with h | h
      · exact ⟨Nat.zero_le _, hle z h, (mem_labelMembers.mp h).2.2.2⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      refine ⟨Nat.zero_le _, Nat.sub_le _ _, ?_⟩
      unfold f
      rw [Nat.cast_sub (hle u hu), hr, (mem_labelMembers.mp hu).2.2.2, add_sub_cancel_right])
  rw [card_union_of_disjoint hdis, card_image_of_injOn hinj, Nat.mul_add, Nat.sub_zero] at hcount
  rwa [two_mul]

/-- Among the first sites of label twice r above E, one must be
omitted unless the gap is shorter than the number of steps needed. -/
private theorem long_third_gap_count {e E B : ℕ} [NeZero e] (S : AddSubmonoid ℕ)
    (hE : E ≤ B) (r : ZMod e) :
    min (2 * (e * (labelMembers S E e r).card)) B + e * semigroupPrefixCard S E ≤
      E + e * semigroupPrefixCard S B + 3 * e := by
  classical
  let G := (Ioc E B).filter (· ∈ S)
  let c := r + r - (E : ZMod e)
  let f (i : ℕ) := E + e * (i + 1) + c.val
  have he := NeZero.pos e
  have hc := c.val_lt
  have hcount : semigroupPrefixCard S B = semigroupPrefixCard S E + G.card :=
    semigroupPrefixCard_eq_add S hE
  rw [hcount, Nat.mul_add]
  by_cases hwidth : E + e * G.card + 2 * e ≤ B
  · obtain ⟨i, hi, hiS⟩ : ∃ i ∈ range (G.card + 1), f i ∉ S := by
      by_contra! h
      have hmaps : Set.MapsTo f (range (G.card + 1)) G := by
        intro i hi
        apply mem_filter.mpr
        refine ⟨mem_Ioc.mpr ?_, h i hi⟩
        have hle := Nat.mul_le_mul_left e (show i ≤ G.card by simpa using mem_range.mp hi)
        unfold f
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hinj : Set.InjOn f (range (G.card + 1)) := by
        intro i _ j _ hij
        unfold f at hij
        have := Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel (Nat.add_right_cancel hij))
        omega
      have := card_le_card_of_injOn f hmaps hinj
      rw [card_range] at this
      omega
    have hle := Nat.mul_le_mul_left e (show i ≤ G.card by simpa using mem_range.mp hi)
    have hr : (f i : ZMod e) = r + r := by
      unfold f c
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val, add_sub_cancel]
    have h := long_third_reflect (E := E) (by unfold f; omega) hiS hr
    unfold f at h
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  · omega

/-- Reflection in a missing site of twice the chosen label works
for any positive gap above a nonnegative cutoff. -/
theorem long_third_gap_of_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s B : ℝ} (hP : StandingProfile U S P a)
    (hs : 0 ≤ s) (hB : s < B) (hmass : P B = P s) {e : ℕ} [NeZero e]
    {μ lam : ZMod e → ℝ} (hL : LabelProfile U S s e μ lam) (r : ZMod e) :
    μ r ≤ s / 2 := by
  have hE := tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have htop := tendsto_div_of_abs_sub_le hP.le_atTop
    (Eventually.of_forall (abs_floor_sub_le (hs.trans hB.le)))
  have hconst := (tendsto_const_div_atTop_nhds_zero_nat (3 * (e : ℝ))).mono_left hP.le_atTop
  have hle := le_of_tendsto_of_tendsto
    ((((hL.mass r).const_mul 2).min htop).add ((hP.tendsto s).const_mul (e : ℝ)))
    ((hE.add ((hP.tendsto B).const_mul (e : ℝ))).add hconst) (by
      refine Eventually.of_forall fun n => ?_
      have h := long_third_gap_count (S n)
        (Nat.floor_mono (mul_le_mul_of_nonneg_right hB.le (Nat.cast_nonneg n))) r
      have h' := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr h)
        (Nat.cast_nonneg (α := ℝ) n)
      simpa only [prefixDensity, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_min,
        ← min_div_div_right (Nat.cast_nonneg (α := ℝ) n), add_div, mul_div_assoc] using h')
  rw [hmass] at hle
  rcases min_choice (2 * μ r) B with h | h <;> rw [h] at hle <;> linarith

/-- A gap above the cutoff restricts every fixed label to half the
available sites in the limiting profile. -/
theorem long_third_gap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : LongThirdData U S P a s) {e : ℕ} [NeZero e]
    {μ lam : ZMod e → ℝ} (hL : LabelProfile U S s e μ lam) (r : ZMod e) :
    μ r ≤ s / 2 := by
  exact long_third_gap_of_eq D.hP (by linarith [D.hl]) D.hu (D.hb.trans D.hm.symm) hL r

end Erdos361.Reciprocal
