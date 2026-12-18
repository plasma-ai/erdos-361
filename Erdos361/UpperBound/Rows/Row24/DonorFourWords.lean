module

public import Erdos361.UpperBound.Rows.Row24.DonorFourClasses
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Row 24: dense words for the step-four donor

For an odd least class, a quotient order dividing the least period is
odd. For the least class two, its odd part has index at most two. A
half-dense donor reaches a strict majority of this odd quotient in two
slots, which suffices to hit the target label.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open OpenMathAgents (sumFinset)
open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

private theorem stepFour_label_count {m lo hi : ℕ} (hm : 0 < m) (ho : Odd m)
    (X : Finset ℕ) (hX : X ⊆ Finset.Icc lo hi) (r : ℕ) (hr : ∀ z ∈ X, z % 4 = r) :
    4 * m * X.card ≤ (X.image (fun z : ℕ => (z : ZMod m))).card * (hi - lo + 4 * m) := by
  classical
  let cf : ℕ → ZMod m := Nat.cast
  have hcop : Nat.Coprime 4 m := by
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using ho.coprime_two_left.pow_left 2
  change _ ≤ (X.image cf).card * (hi - lo + 4 * m)
  rw [Finset.card_eq_sum_card_image cf X, Finset.mul_sum]
  refine le_trans (b := ∑ c ∈ X.image cf, (hi - lo + 4 * m))
    (Finset.sum_le_sum fun c _ => ?_) (le_of_eq (by
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl))
  let F := X.filter (fun z => cf z = c)
  change 4 * m * F.card ≤ hi - lo + 4 * m
  rcases F.eq_empty_or_nonempty with hF | hF
  · simp [hF]
  let z₀ := F.min' hF
  have hz₀ := Finset.mem_filter.mp (F.min'_mem hF)
  have hm' : 0 < 4 * m := by omega
  exact card_mul_le_of_same_label hm' F (z₀ : ZMod (4 * m)) fun z hz => by
    obtain ⟨hzX, hzc⟩ := Finset.mem_filter.mp hz
    have hzI := Finset.mem_Icc.mp (hX hzX)
    have h4 : z ≡ z₀ [MOD 4] := (hr z hzX).trans (hr z₀ hz₀.1).symm
    have hmod : z ≡ z₀ [MOD m] := (ZMod.natCast_eq_natCast_iff z z₀ m).mp (hzc.trans hz₀.2.symm)
    exact ⟨hzI.1, hzI.2, (ZMod.natCast_eq_natCast_iff z z₀ (4 * m)).mpr
      ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h4, hmod⟩)⟩

private theorem odd_part {e : ℕ} (he : 0 < e) (h₄ : ¬ 4 ∣ e) :
    ∃ m : ℕ, 0 < m ∧ Odd m ∧ (e = m ∨ e = 2 * m) := by
  rcases Nat.even_or_odd e with ⟨m, heq⟩ | ho
  · refine ⟨m, by omega, ?_, Or.inr (by omega)⟩
    rw [Nat.odd_iff]
    by_contra! hm
    exact h₄ ⟨m / 2, by omega⟩
  · exact ⟨e, he, ho, Or.inl rfl⟩

/-- Two slot cutoffs reaching the half-dense step-four donor force the word bound on the
odd and twice-odd least classes. -/
theorem stepFour_word_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (ht : 0 ≤ t) (D : A10.PrefixDonor U S P a t) (hd : D.d = 4)
    (hr : D.r.val ≠ 0) (hp : 0 < P t) (hw : D.b - a ≤ 8 * P t)
    {y : ℕ → ℕ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 D.b))
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊t * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    {k : ℕ} (v : Fin k → ℝ) (hv : ∀ l, 0 ≤ v l) (hbud : ∑ l, v l ≤ 1 + a)
    {i j : Fin k} (hij : i ≠ j) (hi : D.b ≤ v i) (hj : D.b ≤ v j) :
    ∑ l, windowMass P a (v l) ≤ a := by
  classical
  by_contra! hex
  have hk : 2 ≤ k := by
    have hi' := i.isLt
    have hj' := j.isLt
    by_contra! hk
    exact hij (Fin.ext (by omega))
  let x (n : ℕ) := leastPositive (S n)
  have hx := leastPositive_actualPeriod hP ha
  have hn₀ := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨T, -, hT, hB, hNest, -⟩ := inwardTrim U S P x a (fun n => n) 1 k v
    hP.toIsProfile hx (tendsto_natCast_div_self hP.le_atTop) (by linarith) hv hbud
  obtain ⟨e, β, A, he, -, hA, hA₀, hmiss, -, -, -, -⟩ :=
    surplusWord hP h420 hx hk hT hB (fun l l' h => Eventually.of_forall (hNest l l' h)) hex
  have h₄ : ¬ 4 ∣ e := by
    intro he₄
    obtain ⟨n, hn, hclass⟩ := (hA.and D.least_class).exists
    have hmod := congrArg ZMod.val hclass
    rw [ZMod.val_natCast] at hmod
    have hzero : x n % D.d = 0 := (congrArg (x n % ·) hd).trans
      (Nat.mod_eq_zero_of_dvd (he₄.trans hn.1))
    exact hr (hmod.symm.trans hzero)
  obtain ⟨m, hm, hmOdd, hem⟩ := odd_part (by omega : 0 < e) h₄
  let _ : NeZero m := ⟨hm.ne'⟩
  let E (n : ℕ) := min ⌊t * n⌋₊ (min (T i n) (T j n))
  let X (n : ℕ) := prefixMembers (S n) (E n)
  have hElim : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (min t (min (v i) (v j)))) := by
    refine ((tendsto_floor_mul_div hP.le_atTop ht).min ((hT i).min (hT j))).congr fun n => ?_
    simp only [E, Nat.cast_min, min_div_div_right (Nat.cast_nonneg (α := ℝ) n)]
  have hmassEq : P (min t (min (v i) (v j))) = P t := by
    refine (profile_monotone hP.toIsProfile (min_le_left _ _)).antisymm ?_
    rw [D.mass_eq]
    exact profile_monotone hP.toIsProfile (le_min D.b_le (le_min hi hj))
  have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := by
    rw [← hmassEq]
    exact profileAlongCutoffs U S P hP.toIsProfile E _ hElim
  have hsmall (n : ℕ) : X n ⊆ prefixMembers (S n) ⌊t * n⌋₊ := by
    intro z hz
    obtain ⟨⟨hz₀, hzE⟩, hzS⟩ := mem_prefixMembers.mp hz
    exact mem_prefixMembers.mpr ⟨⟨hz₀, hzE.trans (min_le_left _ _)⟩, hzS⟩
  have hclass :
      ∀ᶠ n in U, ∀ z ∈ X n, z % 4 = D.r.val := by
    filter_upwards [D.prefix_class] with n hn z hz
    obtain ⟨⟨hz₀, hzt⟩, hzS⟩ := mem_prefixMembers.mp (hsmall n hz)
    have h := congrArg ZMod.val (hn z hz₀ hzt hzS)
    rw [ZMod.val_natCast] at h
    exact (congrArg (z % ·) hd).symm.trans h
  obtain ⟨C, hC⟩ := exists_eventually_eq_of_finite U (fun n => (X n).image (fun z : ℕ => (z : ZMod m)))
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (4 * m : ℝ)).mono_left hP.le_atTop
  have hwidth := ((hy.sub hP.scale).add herr).const_mul (C.card : ℝ)
  rw [add_zero] at hwidth
  have hden : (4 * (m : ℝ)) * P t ≤ C.card * (D.b - a) := by
    refine le_of_tendsto_of_tendsto (hmass.const_mul (4 * (m : ℝ))) hwidth ?_
    filter_upwards [hdata, hC, hclass, hmass.eventually (lt_mem_nhds hp), hn₀] with n hDn hCn hcls hpn hn
    have hne : (X n).Nonempty := by
      by_contra hn'
      rw [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn'), Nat.cast_zero, zero_div] at hpn
      exact (lt_irrefl 0) hpn
    obtain ⟨z, hz⟩ := hne
    have hX := (hsmall n).trans hDn
    have hlohi : x n ≤ y n := (Finset.mem_Icc.mp (hX hz)).1.trans (Finset.mem_Icc.mp (hX hz)).2
    have hc := stepFour_label_count hm hmOdd (X n) hX D.r.val hcls
    rw [hCn] at hc
    have hc' : ((4 * m * (X n).card : ℕ) : ℝ) ≤
        ((C.card * (y n - x n + 4 * m) : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast [Nat.cast_sub hlohi] at hc'
    convert div_le_div_of_nonneg_right hc' (Nat.cast_nonneg n) using 1 <;> ring
  have hcard : m ≤ 2 * C.card := by
    have hcard' : (m : ℝ) ≤ 2 * C.card := by
      apply le_of_mul_le_mul_right _ hp
      have h := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) C.card)
      linarith only [hden, h]
    exact_mod_cast hcard'
  have hmajor : m < 2 * C.card := by
    obtain ⟨r, hr'⟩ := hmOdd
    omega
  obtain ⟨n, ⟨hxe, hβ, hnA⟩, hCn, hcls, h420n⟩ := (hA.and (hC.and (hclass.and h420))).exists
  have hhit : ∃ c ∈ C, (n : ZMod m) - c ∈ C := by
    by_contra! h
    have hsub : C ⊆ Finset.univ.filter (fun c : ZMod m => (n : ZMod m) - c ∉ C) :=
      fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h c hc⟩
    have hc := Finset.card_le_card hsub
    rw [A1.card_filter_sub_notMem] at hc
    omega
  obtain ⟨c, hc, hc'⟩ := hhit
  rw [← hCn] at hc hc'
  obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp hc
  obtain ⟨w, hw', hcw⟩ := Finset.mem_image.mp hc'
  have hmod : u + w ≡ n [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff (u + w) n m).mp
    rw [Nat.cast_add, hcu, hcw]
    ring
  have heq : (u : ZMod e) + (w : ZMod e) = (n : ZMod e) := by
    rw [← Nat.cast_add]
    apply (ZMod.natCast_eq_natCast_iff (u + w) n e).mpr
    rcases hem with rfl | heq
    · exact hmod
    · rw [heq]
      have hp : u + w ≡ n [MOD 2] := by
        have hu' := hcls u hu
        have hw'' := hcls w hw'
        have hn' := (by decide : 2 ∣ 420).trans h420n
        change (u + w) % 2 = n % 2
        omega
      exact (Nat.modEq_and_modEq_iff_modEq_mul hmOdd.coprime_two_left).mp ⟨hp, hmod⟩
  have hmem {l : Fin k} (hl : l = i ∨ l = j) {z : ℕ} (hz : z ∈ X n) : (z : ZMod e) ∈ A l := by
    obtain ⟨⟨-, hzE⟩, hzS⟩ := mem_prefixMembers.mp hz
    have hzT : z ≤ T l n := by
      rcases hl with rfl | rfl
      · exact hzE.trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact hzE.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [← hnA l]
    exact Finset.mem_image.mpr ⟨(z : ZMod (x n)), natCast_mem_rowResidues hzS hzT, ZMod.cast_natCast hxe z⟩
  apply hmiss
  refine (OpenMathAgents.mem_sumFinset_iff _ _).mpr
    ⟨(Pi.single i (u : ZMod e)) + (Pi.single j (w : ZMod e)), ?_, ?_⟩
  · intro l
    by_cases hl : l = i
    · subst l
      simpa [Pi.single_eq_same, Pi.single_eq_of_ne hij] using hmem (Or.inl rfl) hu
    by_cases hl' : l = j
    · subst l
      simpa [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] using hmem (Or.inr rfl) hw'
    simpa [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl'] using hA₀ l
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
    exact heq.trans hβ

end Erdos361.Row24
