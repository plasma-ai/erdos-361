module

public import Erdos361.UpperBound.Rows.Row24.ParameterFourRank
public import Erdos361.UpperBound.Rows.Row24.DonorFourClasses
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: physical sums from full donor classes -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row24

open Shared Row19
open OpenMathAgents (sumFinset)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private noncomputable def classBand (M : AddSubmonoid ℕ) (n : ℕ) {e : ℕ} (c : ZMod e) (u v : ℝ) :
    Finset ℕ := by
  classical
  exact classMembers M e c.val ⌊v * n⌋₊ \ classMembers M e c.val ⌊u * n⌋₊

private theorem tendsto_classBand (hP : StandingProfile U S P a) {e : ℕ} (c : ZMod e) {u v : ℝ}
    (huv : u ≤ v) :
    Tendsto (fun n => ((classBand (S n) n c u v).card : ℝ) / n) U
      (𝓝 (classProfile U S e c.val v - classProfile U S e c.val u)) := by
  refine ((tendsto_classProfile hP e c.val v).sub (tendsto_classProfile hP e c.val u)).congr fun n => ?_
  have hsub := classMembers_mono (S n) e c.val
    (Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg n)))
  rw [classBand, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), sub_div]

private theorem mem_classBand_of {M : AddSubmonoid ℕ} {n e : ℕ} [NeZero e] {c : ZMod e} {u v : ℝ}
    (hv : 0 ≤ v) {z : ℕ} (hz : z ∈ classBand M n c u v) :
    z ∈ M ∧ (z : ZMod e) = c ∧ u * n < z ∧ (z : ℝ) ≤ v * n := by
  classical
  obtain ⟨hz, hnot⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hz, hclass⟩ := Finset.mem_filter.mp hz
  obtain ⟨⟨hz₀, hzv⟩, hzS⟩ := mem_prefixMembers.mp hz
  have hlu : ⌊u * n⌋₊ < z := by
    by_contra! h
    exact hnot (Finset.mem_filter.mpr ⟨mem_prefixMembers.mpr ⟨⟨hz₀, h⟩, hzS⟩, hclass⟩)
  have hl := Nat.lt_floor_add_one (u * n)
  have hcast : ((⌊u * n⌋₊ : ℝ) + 1) ≤ z := by exact_mod_cast Nat.succ_le_of_lt hlu
  exact ⟨hzS, ZMod.val_injective e ((ZMod.val_natCast e z).trans hclass), hl.trans_le hcast,
    (Nat.cast_le.mpr hzv).trans (Nat.floor_le (mul_nonneg hv (Nat.cast_nonneg n)))⟩

private theorem classProfile_full_subinterval (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    {e : ℕ} (he : 0 < e) (r : ℕ) {b u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b)
    (hfull : classProfile U S e r b - classProfile U S e r a = (b - a) / e) :
    classProfile U S e r v - classProfile U S e r u = (v - u) / e := by
  have hleft := classProfile_sub_le hP he r ha hu
  have hright := classProfile_sub_le hP he r (ha.trans (hu.trans huv)) hv
  have hmid := classProfile_sub_le hP he r (ha.trans hu) huv
  simp only [sub_div] at hleft hright hmid hfull ⊢
  linarith

private theorem pair_hit_of_class_count {M : AddSubmonoid ℕ} {e N L R : ℕ} (he : 0 < e)
    (A B : Finset ℕ) {c d : ZMod e} (hN : (N : ZMod e) = c + d)
    (hA : ∀ z ∈ A, z ∈ M ∧ (z : ZMod e) = c ∧ L ≤ z ∧ z ≤ R)
    (hB : ∀ z ∈ B, z ∈ M ∧ (z : ZMod e) = d ∧ z ≤ N ∧ L ≤ N - z ∧ N - z ≤ R)
    (hcard : R - L + e < e * (A.card + B.card)) : N ∈ M := by
  classical
  by_contra hmiss
  let B' := B.image (fun z => N - z)
  have hdis : Disjoint A B' := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
    have hy' := hB y hy
    apply hmiss
    have h := M.add_mem (hA _ hz).1 hy'.1
    rwa [Nat.sub_add_cancel hy'.2.2.1] at h
  have hb' : B'.card = B.card := Finset.card_image_of_injOn fun y hy z hz heq => by
    have hy' := (hB y (Finset.mem_coe.mp hy)).2.2.1
    have hz' := (hB z (Finset.mem_coe.mp hz)).2.2.1
    omega
  have hcount := card_mul_le_of_same_label he (A ∪ B') c fun z hz => by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact ⟨(hA z hz).2.2.1, (hA z hz).2.2.2, (hA z hz).2.1⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨-, hclass, hyN, hyL, hyR⟩ := hB y hy
      exact ⟨hyL, hyR, by rw [Nat.cast_sub hyN, hN, hclass, add_sub_cancel_right]⟩
  rw [Finset.card_union_of_disjoint hdis, hb'] at hcount
  exact (not_lt_of_ge hcount) hcard

private theorem sumFinset_const {e : ℕ} (C : Finset (ZMod e)) (h : ℕ) :
    sumFinset (fun _ : Fin h => C) = h • C := by
  induction h with
  | zero => simp [OpenMathAgents.sumFinset, Finset.singleton_zero]
  | succ h ih =>
    rw [OpenMathAgents.sumFinset, ih]
    simp only [add_nsmul, one_nsmul]

/-- If the donor classes are full between the least member and the donor top,
a ninefold quotient hit is a physical hit whenever the target lies inside nine copies of that hull. -/
theorem rigidDonorNineHits (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    {e : ℕ} [NeZero e] (C : Finset (ZMod e)) {b : ℝ} (hlo : 9 * a < 1) (hhi : 1 < 9 * b)
    (hfull : ∀ c ∈ C, classProfile U S e c.val b - classProfile U S e c.val a = (b - a) / e)
    {r : ZMod e} (hr : ∀ᶠ n : ℕ in U, (n : ZMod e) = r) (hhit : r ∈ (9 : ℕ) • C) : False := by
  classical
  let θ : ℝ := 1 / 9
  let δ := min ((θ - a) / 2) ((b - θ) / 2)
  have hδ : 0 < δ := lt_min (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
  have hδa : δ ≤ (θ - a) / 2 := min_le_left _ _
  have hδb : δ ≤ (b - θ) / 2 := min_le_right _ _
  have hδθ : δ < θ := by dsimp [θ] at *; linarith
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [← sumFinset_const] at hhit
  obtain ⟨labels, hlabels, hlabelsSum⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hhit
  let I : Finset (Fin 9) := (Finset.univ.erase 0).erase 1
  have hI : I.card = 7 := by decide
  have hlim (c : ZMod e) (hc : c ∈ C) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v)
      (hv : v ≤ b) :
      Tendsto (fun n => ((classBand (S n) n c u v).card : ℝ) / n) U (𝓝 ((v - u) / e)) := by
    rw [← classProfile_full_subinterval hP ha he c.val hu huv hv (hfull c hc)]
    exact tendsto_classBand hP c huv
  have hsmall : ∀ᶠ n in U, ∀ c ∈ C, (classBand (S n) n c (θ - δ / 30) (θ + δ / 30)).Nonempty := by
    refine eventually_all.mpr fun c => ?_
    by_cases hc : c ∈ C
    · have h := hlim c hc (u := θ - δ / 30) (v := θ + δ / 30)
        (by linarith) (by linarith) (by linarith)
      have hpos : (0 : ℝ) < ((θ + δ / 30) - (θ - δ / 30)) / e :=
        div_pos (by linarith) he'
      filter_upwards [h.eventually (lt_mem_nhds hpos)] with n hn _
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_div] at hn
      exact (lt_irrefl 0) hn
    · exact Eventually.of_forall fun _ h => (hc h).elim
  let A (n : ℕ) := classBand (S n) n (labels 0) (θ - 3 * δ / 4) (θ + 3 * δ / 4)
  let B (n : ℕ) := classBand (S n) n (labels 1) (θ - 3 * δ / 4) (θ + 3 * δ / 4)
  have hcount : Tendsto (fun n => (e : ℝ) * (((A n).card : ℝ) / n + ((B n).card : ℝ) / n)) U
      (𝓝 (3 * δ)) := by
    have hl₀ := hlim (labels 0) (hlabels 0) (u := θ - 3 * δ / 4) (v := θ + 3 * δ / 4)
      (by linarith) (by linarith) (by linarith)
    have hl₁ := hlim (labels 1) (hlabels 1) (u := θ - 3 * δ / 4) (v := θ + 3 * δ / 4)
      (by linarith) (by linarith) (by linarith)
    have h := (hl₀.add hl₁).const_mul (e : ℝ)
    have heq : (e : ℝ) * (((θ + 3 * δ / 4) - (θ - 3 * δ / 4)) / e +
        ((θ + 3 * δ / 4) - (θ - 3 * δ / 4)) / e) = 3 * δ := by
      rw [← add_div, ← mul_div_assoc, mul_comm (e : ℝ), mul_div_cancel_right₀ _ he'.ne']
      ring
    rw [heq] at h
    exact h
  have herr := (tendsto_const_div_atTop_nhds_zero_nat ((e : ℝ) + 1)).mono_left hP.le_atTop
  have hbase : Tendsto (fun n : ℕ => 2 * δ + ((e : ℝ) + 1) / n) U (𝓝 (2 * δ + 0)) :=
    (tendsto_const_nhds (x := 2 * δ)).add herr
  have hmany := hbase.eventually_lt hcount (by linarith)
  have hnPos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, htarget, hsmalln, hn, hmany, hmiss⟩ := (hr.and (hsmall.and
    (hnPos.and (hmany.and hP.omits)))).exists
  let sample (c : ZMod e) : ℕ := if hc : c ∈ C then (classBand (S n) n c
    (θ - δ / 30) (θ + δ / 30)).min' (hsmalln c hc) else 0
  have hsample (c : ZMod e) (hc : c ∈ C) :
      sample c ∈ S n ∧ (sample c : ZMod e) = c ∧ (θ - δ / 30) * n < sample c ∧
        (sample c : ℝ) ≤ (θ + δ / 30) * n := by
    apply mem_classBand_of (by linarith)
    simpa only [sample, dite_eq_left hc] using Finset.min'_mem _ (hsmalln c hc)
  let q : ℕ := ∑ i ∈ I, sample (labels i)
  have hqS : q ∈ S n := (S n).sum_mem fun i _ => (hsample (labels i) (hlabels i)).1
  have hqLo : 7 * ((θ - δ / 30) * n) ≤ q := by
    simpa only [q, Nat.cast_sum, Finset.sum_const, hI, nsmul_eq_mul, Nat.cast_ofNat] using
      (Finset.sum_le_sum fun i (_ : i ∈ I) => (hsample (labels i) (hlabels i)).2.2.1.le)
  have hqHi : (q : ℝ) ≤ 7 * ((θ + δ / 30) * n) := by
    simpa only [q, Nat.cast_sum, Finset.sum_const, hI, nsmul_eq_mul, Nat.cast_ofNat] using
      (Finset.sum_le_sum fun i (_ : i ∈ I) => (hsample (labels i) (hlabels i)).2.2.2)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ : 9 * θ = 1 := by norm_num [θ]
  have hθn : 9 * (θ * n) = n := by rw [← mul_assoc, hθ, one_mul]
  have hθn' : 0 ≤ θ * n := mul_nonneg (by norm_num [θ]) hn'.le
  have hqn : q ≤ n := by
    exact_mod_cast (show (q : ℝ) ≤ n by nlinarith only [hqHi, hθn, hθn', mul_le_mul_of_nonneg_right hδθ.le hn'.le])
  have hres : ((n - q : ℕ) : ZMod e) = labels 0 + labels 1 := by
    have hqs : (q : ZMod e) = ∑ i ∈ I, labels i := by
      simp only [q, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => (hsample (labels i) (hlabels i)).2.1
    have hrem := Finset.sum_erase_add (Finset.univ.erase (0 : Fin 9)) labels (a := 1) (by simp)
    have htot := Finset.sum_erase_add Finset.univ labels (a := (0 : Fin 9)) (by simp)
    rw [Nat.cast_sub hqn, htarget, hqs, ← hlabelsSum]
    dsimp only [I]
    rw [← htot, ← hrem]
    ring
  let L := ⌊(θ - δ) * n⌋₊
  let R := ⌊(θ + δ) * n⌋₊
  have hA : ∀ z ∈ A n, z ∈ S n ∧ (z : ZMod e) = labels 0 ∧ L ≤ z ∧ z ≤ R := by
    intro z hz
    obtain ⟨hzS, hzc, hzlo, hzhi⟩ := mem_classBand_of (by linarith) hz
    have hlo : θ - δ ≤ θ - 3 * δ / 4 := by linarith only [hδ]
    have hhi : θ + 3 * δ / 4 ≤ θ + δ := by linarith only [hδ]
    exact ⟨hzS, hzc, Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right hlo hn'.le).trans hzlo.le),
      Nat.le_floor (hzhi.trans (mul_le_mul_of_nonneg_right hhi hn'.le))⟩
  have hB : ∀ z ∈ B n, z ∈ S n ∧ (z : ZMod e) = labels 1 ∧ z ≤ n - q ∧
      L ≤ n - q - z ∧ n - q - z ≤ R := by
    intro z hz
    obtain ⟨hzS, hzc, hzlo, hzhi⟩ := mem_classBand_of (by linarith) hz
    have hzN : z ≤ n - q := by
      have h : (z : ℝ) ≤ n - (q : ℝ) := by
        nlinarith only [hzhi, hqHi, hθn, hθn', mul_le_mul_of_nonneg_right hδθ.le hn'.le]
      rw [← Nat.cast_sub hqn] at h
      exact_mod_cast h
    refine ⟨hzS, hzc, hzN, Nat.floor_le_of_le ?_, Nat.le_floor ?_⟩ <;>
      rw [Nat.cast_sub hzN, Nat.cast_sub hqn] <;>
      nlinarith only [hzlo, hzhi, hqLo, hqHi, hθn, mul_nonneg hδ.le hn'.le]
  have hcard : R - L + e < e * ((A n).card + (B n).card) := by
    have hLR : L ≤ R := Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) hn'.le)
    have hL := Nat.lt_floor_add_one ((θ - δ) * n)
    have hR := Nat.floor_le (mul_nonneg (by linarith) hn'.le : 0 ≤ (θ + δ) * n)
    rw [← add_div, ← mul_div_assoc, lt_div_iff₀ hn'] at hmany
    have hbound : (2 * δ + ((e : ℝ) + 1) / n) * n = 2 * δ * n + e + 1 := by
      rw [add_mul, div_mul_cancel₀ _ hn'.ne', add_assoc]
    rw [hbound] at hmany
    have hrange : ((R - L + e : ℕ) : ℝ) < (e : ℝ) * ((A n).card + (B n).card) := by
      push_cast [Nat.cast_sub hLR]
      exact lt_of_le_of_lt (by dsimp [L, R]; nlinarith only [hL, hR]) hmany
    exact_mod_cast hrange
  have hpair := pair_hit_of_class_count he (A n) (B n) hres hA hB hcard
  exact hmiss (by simpa only [Nat.sub_add_cancel hqn] using (S n).add_mem hpair hqS)

/-- Equality in the donor's aggregate class count fills every occupied class in the hull. -/
theorem rigidDonor_classes_full (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    {e : ℕ} [NeZero e] (C : Finset (ZMod e)) {b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t)
    (hwidth : b - a = 5 * P b) (hcard : e = 5 * C.card)
    (hlabels : ∀ᶠ n in U, ∀ z ∈ prefixMembers (S n) ⌊t * n⌋₊, (z : ZMod e) ∈ C) :
    ∀ c ∈ C, classProfile U S e c.val b - classProfile U S e c.val a = (b - a) / e := by
  classical
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  let R := C.image ZMod.val
  have hsub : R ⊆ Finset.range e := by
    intro r hr
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (ZMod.val_lt c)
  have hz (r : ℕ) (hr : r ∉ R) : classProfile U S e r b = 0 := by
    refine tendsto_nhds_unique (tendsto_classProfile hP e r b) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hlabels] with n hn
    have hmono := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hbt (Nat.cast_nonneg n))
    have hset : classMembers (S n) e r ⌊b * n⌋₊ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hz, hzr⟩ := Finset.mem_filter.mp hz
      obtain ⟨⟨hz₀, hz₁⟩, hzS⟩ := mem_prefixMembers.mp hz
      exact hr (Finset.mem_image.mpr ⟨(z : ZMod e), hn z
        (mem_prefixMembers.mpr ⟨⟨hz₀, hz₁.trans hmono⟩, hzS⟩), (ZMod.val_natCast e z).trans hzr⟩)
    rw [hset, Finset.card_empty, Nat.cast_zero, zero_div]
  have hsum : P b = ∑ r ∈ R, classProfile U S e r b := by
    rw [sum_classProfile hP he b, Finset.sum_subset hsub fun r _ hr => hz r hr]
  have hmax (r : ℕ) : classProfile U S e r b ≤ (b - a) / e := by
    simpa only [classProfile_zero_below_scale hP e r (le_refl a), sub_zero] using
      classProfile_sub_le hP he r ha hab
  have hRcard : R.card = C.card := Finset.card_image_of_injective _ (ZMod.val_injective e)
  have hmass : (R.card : ℝ) * ((b - a) / e) = P b := by
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hc' : (e : ℝ) = 5 * (C.card : ℝ) := by exact_mod_cast hcard
    have hC : (C.card : ℝ) ≠ 0 := by linarith
    rw [hRcard, hwidth, hc']
    field_simp [hC]
  intro c hc
  rw [classProfile_zero_below_scale hP e c.val le_rfl, sub_zero]
  refine (hmax c.val).antisymm ?_
  by_contra! hlt
  have hlt' := Finset.sum_lt_sum (s := R) (fun r _ => hmax r)
    ⟨c.val, Finset.mem_image_of_mem _ hc, hlt⟩
  rw [Finset.sum_const, nsmul_eq_mul, hmass, ← hsum] at hlt'
  exact (lt_irrefl _) hlt'

end Erdos361.Row24
