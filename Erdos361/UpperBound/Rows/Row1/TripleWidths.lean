module

public import Erdos361.UpperBound.Rows.Row1.TripleCap
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Width bounds for the saturated triple at the Row 1 cutoff -/

@[expose] public section

open Filter OpenMathAgents
open scoped Pointwise

namespace Erdos361.Row1

open Shared

/-- A family sumset is the pointwise sum of the family of finsets. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

private theorem orderEight_double_reflection :
    ∀ p q r : ZMod 8, let A : Finset (ZMod 8) := {0, p, q}
      A.card = 3 → (4 : ZMod 8) ∉ (A + A) + A → r ∈ A → r ≠ 0 →
      (4 : ZMod 8) - 2 • r ∈ A + A := by decide +kernel

private theorem triple_reflection {e : ℕ} [NeZero e] {B : Finset (ZMod e)} {b : ZMod e}
    (hB : 0 ∈ B) (hcard : 3 * B.card = e + 1)
    (hfull : ∀ w, w ∈ (B + B) + B ↔ w ≠ b) {r : ZMod e} (hr : r ∉ B) : b - r ∈ B + B := by
  classical
  have haper : Aperiodic ((B + B) + B) := by
    intro g hg
    by_contra hne
    have hz : b - g ≠ b := by
      intro h
      have h' := (sub_eq_iff_eq_add.mp h).symm
      exact hne (add_left_cancel (show b + g = b + 0 by simpa only [add_zero] using h'))
    have hm : g +ᵥ (b - g) ∈ g +ᵥ ((B + B) + B) :=
      Finset.vadd_mem_vadd_finset (a := g) ((hfull _).mpr hz)
    rw [hg, show g +ᵥ (b - g) = b by simp [vadd_eq_add]] at hm
    exact (hfull b).mp hm rfl
  have hdouble : 2 * B.card ≤ (B + B).card + 1 := by
    have h := sum_card_le_of_aperiodic (k := 2) (by decide) (fun _ => B)
      (fun _ => ⟨0, hB⟩) (by simpa only [sumFinset_eq_sum, Fin.sum_univ_two] using Aperiodic.of_add haper)
    rw [two_mul]
    simpa only [sumFinset_eq_sum, Fin.sum_univ_two] using h
  let R := (B + B).image fun w => b - w
  have hdis : Disjoint B R := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
    exact (hfull b).mp (Finset.mem_add.mpr ⟨u, hu, b - u, hx, by abel⟩) rfl
  have hR : R.card = (B + B).card := Finset.card_image_of_injective _ sub_right_injective
  have huniv : B ∪ R = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdis, hR, Finset.card_univ, ZMod.card]
    omega
  have hm : r ∈ B ∪ R := huniv.symm ▸ Finset.mem_univ r
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hm).resolve_left hr)
  simpa using hz

private theorem power_rank_bound {e k : ℕ} [NeZero e] {L B : Finset (ZMod e)}
    (hk : 1 ≤ k) (hL : 0 ∈ L) (hsub : k • L ⊆ B) :
    ∃ d : ℕ, 1 ≤ d ∧ d ∣ e ∧ d ≤ B.card ∧ k * L.card ≤ B.card + (k - 1) * d := by
  let H := addStab (k • L)
  let d := (subFin H).card
  have hd : 1 ≤ d := Finset.card_pos.mpr ⟨0, zero_mem_subFin H⟩
  have hdiv := OpenMathAgents.card_subFin_dvd_of_le (G := ZMod e) (H₁ := H) le_top
  have huniv : subFin (⊤ : AddSubgroup (ZMod e)) = Finset.univ := by ext x; simp
  rw [huniv, Finset.card_univ, ZMod.card] at hdiv
  have hzero : 0 ∈ k • L := by
    rw [← T2.constant_sumFinset]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hL, by simp⟩
  have hH : subFin H ⊆ k • L := by
    intro x hx
    have hx' : x +ᵥ (k • L) = k • L := (mem_subFin H x).mp hx
    have hm := Finset.vadd_mem_vadd_finset (a := x) hzero
    simpa only [hx', vadd_eq_add, add_zero] using hm
  have hg := OpenMathAgents.kneser_multi k hk (fun _ : Fin k => L) (fun _ => ⟨0, hL⟩)
  simp only [T2.constant_sumFinset, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hg
  have hL' : L.card ≤ (L + subFin H).card := Finset.card_le_card (fun x hx =>
    Finset.mem_add.mpr ⟨x, hx, 0, zero_mem_subFin H, add_zero _⟩)
  exact ⟨d, hd, hdiv, Finset.card_le_card (hH.trans hsub),
    ((Nat.mul_le_mul_left _ hL').trans hg).trans (add_le_add (Finset.card_le_card hsub) le_rfl)⟩

theorem width_sum_four {e : ℕ} {F : Finset (ZMod e)} {f : ZMod e → ℝ}
    {s a t₁ t₂ t₃ t₄ : ℝ} (_h₁ : t₁ ≤ s) (h₂ : t₂ ≤ t₁) (h₃ : t₃ ≤ t₂) (h₄ : t₄ ≤ t₃)
    (hlo : ∀ r ∈ F, a ≤ f r) :
    ∑ r ∈ F, (s - f r) ≤ F.card * (s - t₁) +
      (F.filter fun r => f r < t₁).card * (t₁ - t₂) +
      (F.filter fun r => f r < t₂).card * (t₂ - t₃) +
      (F.filter fun r => f r < t₃).card * (t₃ - t₄) +
      (F.filter fun r => f r < t₄).card * (t₄ - a) := by
  classical
  have hstep (t w : ℝ) : (∑ r ∈ F, if f r < t then w else 0) =
      ((F.filter fun r => f r < t).card : ℝ) * w := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ r ∈ F, ((s - t₁) + (if f r < t₁ then t₁ - t₂ else 0) +
      (if f r < t₂ then t₂ - t₃ else 0) + (if f r < t₃ then t₃ - t₄ else 0) +
      (if f r < t₄ then t₄ - a else 0)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hr' := hlo r hr
      split_ifs <;> linarith
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hstep]

private theorem rank_counts {e k d m : ℕ}
    (he : e = 11 ∨ e = 17 ∨ e = 23 ∨ e = 26) (hkd : 1 ≤ d ∧ d ∣ e ∧ d ≤ (e + 1) / 3)
    (hm : k * m ≤ (e + 1) / 3 + (k - 1) * d)
    (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8) :
    m ≤ (if e = 11 then if k ≤ 3 then 2 else 1
      else if e = 17 then if k = 2 then 3 else if k ≤ 4 then 2 else 1
      else if e = 23 then if k = 2 then 4 else if k = 3 then 3 else 2
      else if k = 2 then 5 else if k = 3 then 4 else if k = 4 then 3 else if k = 6 then 3 else 2) := by
  obtain ⟨hd, hdiv, hd'⟩ := hkd
  rcases he with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hd' hm ⊢ <;> interval_cases d <;> omega

/-- The saturated triple support and its pair tails contradict excess at the Row 1 cutoff. -/
theorem profile_le_of_triple_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} {b : ZMod e} {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : earlyEnd ≤ a)
    (hE : e = 8 ∨ e = 11 ∨ e = 17 ∨ e = 23 ∨ e = 26)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hb₀ : b ≠ 0)
    (hB : 0 ∈ B) (hcard : 3 * B.card = e + 1)
    (hfull : ∀ z, z ∈ (B + B) + B ↔ z ≠ b)
    (htail : ∀ z ∈ B + B, LabelTail U S e z (273 / 500)) : P (79 / 280) ≤ 1 / 20 := by
  classical
  have he : 0 < e := by omega
  let _ : NeZero e := ⟨he.ne'⟩
  let s : ℝ := 79 / 280
  let ell : ℝ := 227 / 500
  have hs : 0 ≤ s := by norm_num [s]
  have ha₀ : 0 ≤ earlyEnd := by norm_num [earlyEnd]
  have has : a ≤ s ∨ P s = 0 := by
    rcases le_total a s with h | h
    · exact Or.inl h
    · exact Or.inr (profileZeroBelowScale U S P a hP.toIsProfile hP.scale s h)
  rcases has with has | hzero
  · obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs e
    let F := insert 0 (Finset.univ.filter fun r => 0 < μ r)
    let f (r : ZMod e) : ℝ := if r = 0 then earlyEnd else lam r
    have hFpos (r : ZMod e) (hr : r ∈ F) (hr₀ : r ≠ 0) : 0 < μ r :=
      (Finset.mem_filter.mp ((Finset.mem_insert.mp hr).resolve_left hr₀)).2
    have hFB : F ⊆ B := by
      intro r hr
      by_cases hmem : r ∈ B
      · exact hmem
      have hr₀ : r ≠ 0 := fun h => hmem (h.symm ▸ hB)
      have hk := triple_reflection hB hcard hfull hmem
      have hz := labelMass_zero_of_complementTail hP hs (by norm_num [s])
        (by norm_num [s] : (273 / 500 : ℝ) < 1 - s) hb hL (htail _ hk)
      have hp := hFpos r hr hr₀
      rw [sub_sub_cancel] at hz
      exact (hp.ne' hz).elim
    have hmin (r : ZMod e) (hr : r ∈ F) : earlyEnd ≤ f r := by
      by_cases hr₀ : r = 0
      · simp [f, hr₀]
      · simpa only [f, ite_eq_right hr₀] using ha.trans (labelPacking he hP hs hL (hFpos r hr hr₀)).2
    have hsumF : (∑ r ∈ F, μ r) = (e : ℝ) * P s := by
      rw [← sum_labelMass hP.toIsProfile hL]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      have hh : ¬ 0 < μ r := fun hp => hr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hp⟩))
      exact le_antisymm (le_of_not_gt hh) (labelMass_nonneg hL r)
    have hmass : (e : ℝ) * P s ≤ ∑ r ∈ F, (s - f r) := by
      rw [← hsumF]
      apply Finset.sum_le_sum
      intro r hr
      by_cases hr₀ : r = 0
      · simp only [f, hr₀, ite_eq_left]
        have hw := labelMass_le_width he hP hs hL 0
        rw [max_eq_right (sub_nonneg.mpr has)] at hw
        linarith
      · have hp := (labelPacking he hP hs hL (hFpos r hr hr₀)).1
        simp only [f, hr₀, ite_false]
        linarith
    have hbn : ∀ k : ℕ, 1 ≤ k → ∀ r ∈ k • (F.filter fun r => f r < ell / k), r ∈ B := by
      intro k hk r hr
      let L := F.filter fun r => f r < ell / k
      change r ∈ k • L at hr
      by_contra hnr
      have htail' := htail _ (triple_reflection hB hcard hfull hnr)
      rw [← T2.constant_sumFinset] at hr
      obtain ⟨g, hg, hsum⟩ := (mem_sumFinset_iff _ _).mp hr
      have hcost (i : Fin k) : LabelCost U S e (g i) (f (g i)) := by
        by_cases hi : g i = 0
        · rw [hi, show f 0 = earlyEnd by simp [f]]
          refine ⟨fun _ => 0, Eventually.of_forall fun n => ⟨(S n).zero_mem, by simp⟩, ?_⟩
          intro ε hε
          exact Eventually.of_forall fun n => by
            simpa only [Nat.cast_zero] using
              mul_nonneg (add_nonneg ha₀ hε.le) (Nat.cast_nonneg n)
        · rw [show f (g i) = lam (g i) by simp [f, hi]]
          exact labelCost_of_leastScale hP.le_atTop hL (hFpos _ (Finset.mem_filter.mp (hg i)).1 hi)
      have hcost' := labelCost_sum hcost
      rw [hsum] at hcost'
      have htarget := labelTail_add_labelCost (by norm_num) htail' hcost'
      rw [sub_add_cancel] at htarget
      have hh := one_le_of_labelTail_target hP hb htarget
      have hlt : ∑ i, f (g i) < ∑ _ : Fin k, ell / (k : ℝ) :=
        Finset.sum_lt_sum (fun i _ => (Finset.mem_filter.mp (hg i)).2.le)
          ⟨⟨0, by omega⟩, Finset.mem_univ _, (Finset.mem_filter.mp (hg ⟨0, by omega⟩)).2⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      have hkReal : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      rw [show (k : ℝ) * (ell / k) = ell by field_simp [hkReal]] at hlt
      change _ < (227 / 500 : ℝ) at hlt
      linarith only [hh, hlt]
    by_cases he8 : e = 8
    · subst e
      have hb4 : b = 4 := by
        obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
        have hmod : n % 8 = 0 ∨ n % 8 = 4 := by omega
        rw [← ZMod.natCast_mod n 8] at hbn
        rcases hmod with h | h
        · exact False.elim (hb₀ (by simpa [h] using hbn.symm))
        · simpa [h] using hbn.symm
      have hB3 : B.card = 3 := by omega
      have heq := Finset.card_erase_add_one hB
      obtain ⟨p, q, _, hshape⟩ := Finset.card_eq_two.mp (by omega : (B.erase 0).card = 2)
      have hshape' : B = {0, p, q} := by rw [← Finset.insert_erase hB, hshape]
      have hno : (4 : ZMod 8) ∉ (B + B) + B := by rw [← hb4, hfull]; simp
      have honset (r : ZMod 8) (hr : r ∈ F.erase 0) : ell / 2 ≤ f r := by
        have hrF := Finset.mem_of_mem_erase hr
        have hr₀ := (Finset.mem_erase.mp hr).1
        have hc : b - 2 • r ∈ B + B := by
          rw [hb4, hshape']
          exact orderEight_double_reflection p q r (hshape' ▸ hB3) (hshape' ▸ hno) (hshape' ▸ hFB hrF) hr₀
        have hh := labelLeastRow (k := 2) hP hL hb (hFpos r hrF hr₀) (by norm_num) (htail _ hc)
        simp only [f, ite_eq_right hr₀]
        norm_num [ell] at hh ⊢
        linarith
      have hF₀ : (0 : ZMod 8) ∈ F := Finset.mem_insert_self _ _
      have hrest := Finset.sum_le_card_nsmul (F.erase 0) (fun r => s - f r) (s - ell / 2)
        (fun r hr => sub_le_sub_left (honset r hr) _)
      rw [nsmul_eq_mul] at hrest
      have hFcard : (F.erase 0).card ≤ 2 := by
        have h := Finset.card_le_card hFB
        have h' := Finset.card_erase_add_one hF₀
        omega
      have hcast : ((F.erase 0).card : ℝ) ≤ 2 := by exact_mod_cast hFcard
      rw [← Finset.add_sum_erase _ _ hF₀] at hmass
      rw [show f 0 = earlyEnd by simp [f]] at hmass
      have hR := mul_le_mul_of_nonneg_right hcast (show 0 ≤ s - ell / 2 by norm_num [s, ell])
      norm_num [s, ell, earlyEnd] at hmass hrest hR ⊢
      linarith
    · have horders : e = 11 ∨ e = 17 ∨ e = 23 ∨ e = 26 := hE.resolve_left he8
      have hcB : B.card = (e + 1) / 3 := by omega
      have hFcard : F.card ≤ (e + 1) / 3 := (Finset.card_le_card hFB).trans_eq hcB
      have hstrip (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8) :
          (F.filter fun r => f r < ell / k).card ≤
            (if e = 11 then if k ≤ 3 then 2 else 1
            else if e = 17 then if k = 2 then 3 else if k ≤ 4 then 2 else 1
            else if e = 23 then if k = 2 then 4 else if k = 3 then 3 else 2
            else if k = 2 then 5 else if k = 3 then 4 else if k = 4 then 3 else if k = 6 then 3 else 2) := by
        have hk₀ : 1 ≤ k := by omega
        have hL₀ : (0 : ZMod e) ∈ F.filter (fun r => f r < ell / k) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩
          rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num [f, ell, earlyEnd]
        obtain ⟨d, h₁, h₂, h₃, h₄⟩ := power_rank_bound hk₀ hL₀ (hbn k hk₀)
        rw [hcB] at h₃ h₄
        exact rank_counts horders ⟨h₁, h₂, h₃⟩ h₄ hk
      have h2 := hstrip 2 (by decide)
      have h3 := hstrip 3 (by decide)
      have h4 := hstrip 4 (by decide)
      have h6 := hstrip 6 (by decide)
      have h8 := hstrip 8 (by decide)
      have strip (k₁ k₂ k₃ k₄ : ℕ) (h₁ : ell / (k₁ : ℝ) ≤ s)
          (h₂ : ell / (k₂ : ℝ) ≤ ell / k₁) (h₃ : ell / (k₃ : ℝ) ≤ ell / k₂)
          (h₄ : ell / (k₄ : ℝ) ≤ ell / k₃) :=
        hmass.trans (width_sum_four h₁ h₂ h₃ h₄ hmin)
      have cut2 : ell / 2 = 227 / 1000 := by norm_num [ell]
      have cut3 : ell / 3 = 227 / 1500 := by norm_num [ell]
      have cut4 : ell / 4 = 227 / 2000 := by norm_num [ell]
      have cut6 : ell / 6 = 227 / 3000 := by norm_num [ell]
      have cut8 : ell / 8 = 227 / 4000 := by norm_num [ell]
      rcases horders with rfl | rfl | rfl | rfl
      · have hw := strip 2 4 4 4 (by norm_num [s, ell]) (by norm_num [ell]) le_rfl le_rfl
        have hF' : (F.card : ℝ) ≤ 4 := by exact_mod_cast hFcard
        have h2' : ((F.filter fun r => f r < ell / 2).card : ℝ) ≤ 2 := by exact_mod_cast h2
        rw [cut2] at h2'
        have h4' : ((F.filter fun r => f r < ell / 4).card : ℝ) ≤ 1 := by exact_mod_cast h4
        rw [cut4] at h4'
        norm_num [s, ell, earlyEnd] at hw ⊢
        linarith only [hw, hF', h2', h4']
      · have hw := strip 2 3 6 6 (by norm_num [s, ell]) (by norm_num [ell]) (by norm_num [ell]) le_rfl
        have hF' : (F.card : ℝ) ≤ 6 := by exact_mod_cast hFcard
        have h2' : ((F.filter fun r => f r < ell / 2).card : ℝ) ≤ 3 := by exact_mod_cast h2
        rw [cut2] at h2'
        have h3' : ((F.filter fun r => f r < ell / 3).card : ℝ) ≤ 2 := by exact_mod_cast h3
        rw [cut3] at h3'
        have h6' : ((F.filter fun r => f r < ell / 6).card : ℝ) ≤ 1 := by exact_mod_cast h6
        rw [cut6] at h6'
        norm_num [s, ell, earlyEnd] at hw ⊢
        linarith only [hw, hF', h2', h3', h6']
      · have hw := strip 2 3 4 4 (by norm_num [s, ell]) (by norm_num [ell]) (by norm_num [ell]) le_rfl
        have hF' : (F.card : ℝ) ≤ 8 := by exact_mod_cast hFcard
        have h2' : ((F.filter fun r => f r < ell / 2).card : ℝ) ≤ 4 := by exact_mod_cast h2
        rw [cut2] at h2'
        have h3' : ((F.filter fun r => f r < ell / 3).card : ℝ) ≤ 3 := by exact_mod_cast h3
        rw [cut3] at h3'
        have h4' : ((F.filter fun r => f r < ell / 4).card : ℝ) ≤ 2 := by exact_mod_cast h4
        rw [cut4] at h4'
        norm_num [s, ell, earlyEnd] at hw ⊢
        linarith only [hw, hF', h2', h3', h4']
      · have hw := strip 2 3 4 8 (by norm_num [s, ell]) (by norm_num [ell]) (by norm_num [ell])
          (by norm_num [ell])
        have hF' : (F.card : ℝ) ≤ 9 := by exact_mod_cast hFcard
        have h2' : ((F.filter fun r => f r < ell / 2).card : ℝ) ≤ 5 := by exact_mod_cast h2
        rw [cut2] at h2'
        have h3' : ((F.filter fun r => f r < ell / 3).card : ℝ) ≤ 4 := by exact_mod_cast h3
        rw [cut3] at h3'
        have h4' : ((F.filter fun r => f r < ell / 4).card : ℝ) ≤ 3 := by exact_mod_cast h4
        rw [cut4] at h4'
        have h8' : ((F.filter fun r => f r < ell / 8).card : ℝ) ≤ 2 := by exact_mod_cast h8
        rw [cut8] at h8'
        norm_num [s, ell, earlyEnd] at hw ⊢
        linarith only [hw, hF', h2', h3', h4', h8']

  · rw [show (79 / 280 : ℝ) = s from rfl, hzero]
    norm_num

end Erdos361.Row1
