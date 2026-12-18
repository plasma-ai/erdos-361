module

import all Erdos361.UpperBound.Rows.Row1.PureRank
public import Erdos361.Exact.FirstPlateauChecks

public import Erdos361.Certificates.Row1Middle.PureRank
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Rows.Row1.RampPairRanks
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Rows.Row19.EarlyTop
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict pure-power scores -/

@[expose] public section

open Filter Topology OpenMathAgents
open scoped Pointwise

namespace Erdos361.Row1.FirstPlateau

open Shared A15 Row19 Certificates.Row1Middle

theorem seventh_checked : (pureRanks 7).all (fun r => strictPure 7 r.1 r.2) = true := by
  decide +kernel

theorem eighth_checked : (pureRanks 8).all (fun r => strictPure 8 r.1 r.2) = true := by
  decide +kernel

private theorem profile_lt_of_pure_bands {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e h : ℕ} [NeZero e] {b : ZMod e} {Q : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hlo : (0 : ℝ) ≤ (pureLower h : ℝ)) (ha : (pureLower h : ℝ) ≤ a)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hQ₀ : 0 ∈ Q)
    (hp : ∀ j : ℕ, 2 ≤ j → j ≤ h → j * (Q.card - 1) + 1 ≤
      (sumFinset (fun _ : Fin j => Q)).card)
    (htails : ∀ j : ℕ, 2 ≤ j → j ≤ h → ∀ r ∈ sumFinset (fun _ : Fin j => Q),
      LabelTail U S e r (pureTailHeight h e Q.card j))
    (hH : ∀ j : ℕ, 2 ≤ j → j ≤ h → (0 : ℝ) ≤ pureTailHeight h e Q.card j)
    {bs : List PureBand} (hbs : pureBandsOK h e Q.card (pureLower h) bs = true)
    (hscore : pureScore (pureLower h) bs < (e : ℚ) / 20) :
    P (79 / 280) < 1 / 20 := by
  classical
  let lo : ℝ := pureLower h
  let s : ℝ := 79 / 280
  have hs : 0 ≤ s := by norm_num [s]
  rcases le_or_gt a s with has | has
  · obtain ⟨μ, lam, hμ⟩ := exists_labelProfile U hs e
    let F := insert 0 (Finset.univ.filter fun r => 0 < μ r)
    let f (r : ZMod e) : ℝ := if r = 0 then lo else lam r
    let A (t : ℝ) := F.filter fun r => f r < t
    have hFpos (r : ZMod e) (hr : r ∈ F) (hr₀ : r ≠ 0) : 0 < μ r :=
      (Finset.mem_filter.mp ((Finset.mem_insert.mp hr).resolve_left hr₀)).2
    have hA₀ {t : ℝ} (ht : lo < t) : 0 ∈ A t :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by simpa [f] using ht⟩
    have hF (r : ZMod e) (hr : r ∈ F) : lo ≤ f r := by
      by_cases hr₀ : r = 0
      · simp [f, hr₀]
      · simpa only [f, ite_eq_right hr₀] using ha.trans
          (labelPacking (NeZero.pos e) hP hs hμ (hFpos r hr hr₀)).2
    have hc (r : ZMod e) (hr : r ∈ F) : LabelCost U S e r (f r) := by
      by_cases hr₀ : r = 0
      · subst r
        refine ⟨fun _ => 0, Eventually.of_forall fun n => ⟨(S n).zero_mem, by simp⟩, ?_⟩
        intro ε hε
        have hf0 : 0 ≤ f 0 + ε := by simp only [f, ite_eq_left rfl]; linarith [hlo]
        exact Eventually.of_forall fun n => by simpa using mul_nonneg hf0 (Nat.cast_nonneg n)
      · simpa only [f, ite_eq_right hr₀] using labelCost_of_leastScale hP.le_atTop hμ (hFpos r hr hr₀)
    have hword {t H : ℝ} {k : ℕ} {T : Finset (ZMod e)} (hH : 0 ≤ H)
        (hk : (k : ℝ) * t + H < 1) (hT : ∀ r ∈ T, LabelTail U S e r H) :
        b ∉ sumFinset (Fin.snoc (fun _ : Fin k => A t) T) := by
      intro hm
      obtain ⟨g, hg, hsum⟩ := (mem_sumFinset_iff _ _).mp hm
      have hgL : g (Fin.last k) ∈ T := by simpa only [Fin.snoc_last] using hg (Fin.last k)
      have hgA (i : Fin k) : g i.castSucc ∈ A t := by simpa only [Fin.snoc_castSucc] using hg i.castSucc
      have hcost := labelCost_sum (fun i => hc _ (Finset.mem_filter.mp (hgA i)).1)
      have htarget := labelTail_add_labelCost hH (hT _ hgL) hcost
      rw [Fin.sum_univ_castSucc, add_comm] at hsum
      rw [hsum] at htarget
      have hsumle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
        (fun i _ => (Finset.mem_filter.mp (hgA i)).2.le)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumle
      linarith [one_le_of_labelTail_target hP hb htarget]
    have hsum : ∑ r ∈ F, μ r = (e : ℝ) * P s := by
      rw [← sum_labelMass hP.toIsProfile hμ]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      exact le_antisymm (le_of_not_gt (fun hp => hr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hp⟩)))) (labelMass_nonneg hμ r)
    have hmass : (e : ℝ) * P s ≤ ∑ r ∈ F, (s - f r) := by
      rw [← hsum]
      apply Finset.sum_le_sum
      intro r hr
      by_cases hr₀ : r = 0
      · subst r
        simp only [f, ite_eq_left rfl]
        have hw := labelMass_le_width (NeZero.pos e) hP hs hμ 0
        rw [max_eq_right (sub_nonneg.mpr has)] at hw
        linarith
      · have hpack := (labelPacking (NeZero.pos e) hP hs hμ (hFpos _ hr hr₀)).1
        simp only [f, ite_eq_right hr₀]
        linarith

    have hcap (c : PureBand) (hc : c ∈ bs) : ((A (c.endpoint : ℝ)).card : ℝ) ≤ c.count := by
      have hcheck : pureBandOK h e Q.card c = true := by
        have haux : ∀ (xs : List PureBand) (u : ℚ),
            pureBandsOK h e Q.card u xs = true → c ∈ xs → pureBandOK h e Q.card c = true := by
          intro xs
          induction xs with
          | nil => simp
          | cons d ds ih =>
              intro u hc' hm
              simp only [pureBandsOK, Bool.and_eq_true] at hc'
              rcases List.mem_cons.mp hm with rfl | hm
              · exact hc'.1.2
              · exact ih _ hc'.2 hm
        exact haux bs _ hbs hc
      simp only [pureBandOK, decide_eq_true_eq] at hcheck
      apply Nat.cast_le.mpr
      rcases hcheck with h | ⟨hj, hjh, hk, hbudget, hR⟩
      · exact (by simpa only [ZMod.card] using Finset.card_le_univ (A (c.endpoint : ℝ)) :
          (A (c.endpoint : ℝ)).card ≤ e).trans h
      · by_cases ht : lo < (c.endpoint : ℝ)
        · let B := sumFinset (fun _ : Fin c.power => Q)
          have hB₀ : 0 ∈ B := (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hQ₀, by simp⟩
          have hb' : (c.copies : ℝ) * (c.endpoint : ℝ) +
              (pureTailHeight h e Q.card c.power : ℝ) < 1 := by exact_mod_cast hbudget
          obtain ⟨d, R, D, hdiv, hnd, hd, hr, hD, hR'⟩ := quotient_of_tail_miss hk (hA₀ ht) hB₀ h420 hb
            (hword (hH _ hj hjh) hb' (htails _ hj hjh))
          have hQ' := (Nat.mul_le_mul_right d (hp _ hj hjh)).trans hD
          exact (le_liftedTailRank (NeZero.pos e) hk hdiv hnd hd hr hQ' hR').trans hR
        · have hempty : A (c.endpoint : ℝ) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro r hr
            obtain ⟨hF', hr'⟩ := Finset.mem_filter.mp hr
            exact (not_lt_of_ge ((le_of_not_gt ht).trans (hF r hF'))) hr'
          simp [hempty]
    have hwidth := pure_width_bound (F := F) (f := f) hbs hcap
    have hmass' : (e : ℝ) * P s ≤ (pureScore (pureLower h) bs : ℝ) := by
      refine hmass.trans ?_
      rw [show (∑ r ∈ F, (s - f r)) = ∑ r ∈ F, (79 / 280 - max (pureLower h : ℝ) (f r)) by
        apply Finset.sum_congr rfl
        intro r hr
        rw [max_eq_right (hF r hr)]]
      exact hwidth
    have hv : (pureScore (pureLower h) bs : ℝ) < (e : ℝ) / 20 := by
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ).mpr hscore)
    apply lt_of_mul_lt_mul_left _ (Nat.cast_pos.mpr (NeZero.pos e) : (0 : ℝ) < e).le
    simpa only [s, div_eq_mul_inv, one_mul] using hmass'.trans_lt hv
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ has.le]
    norm_num

set_option maxHeartbeats 600000 in
/-- The seventh and eighth words close their middle rows at a shared lower
endpoint for each power. -/
theorem windowMass_le_pureRank {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {y : ℕ → ℕ} {h : ℕ}
    (hh : h = 7 ∨ h = 8) (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hy : IsActualPeriod U S y a) (ha : (pureLower h : ℝ) ≤ a) (ha' : a ≤ 59 / 1000)
    (ht : 0 ≤ t) (hT : t ≤ 79 / 280 - 3 * (pureLower h : ℝ)) (hbudget : (h : ℝ) * t ≤ 1 + a)
    (hex : 1 / 20 ≤ P (79 / 280)) :
    windowMass P a t ≤ (pureNum h / pureDen h : ℝ) * a := by
  by_contra! hviol
  obtain ⟨e, b, Q, T, he, hrank, hQ₀, hpowers, htend, hmass, hb, hQ⟩ :=
    physicalPureRank hh hP h420 hy ht hbudget hviol
  let _ : NeZero e := ⟨he.ne'⟩
  let lo : ℝ := pureLower h
  let cap : ℝ := 79 / 280 - 3 * lo
  let D : ℝ := pureDeficit h e Q.card
  let W : ℝ := pureSaving h e Q.card
  let rate : ℝ := 2 * (pureNum h / pureDen h : ℝ)
  have hsave : W = if D ≤ 1 / 4 then 2 - 2 * D else 0 := by
    have hquarter : ((1 / 4 : ℚ) : ℝ) = 1 / 4 := by norm_num
    by_cases hd : pureDeficit h e Q.card ≤ 1 / 4
    · have hd' : D ≤ 1 / 4 := by
        rw [← hquarter]
        exact Rat.cast_le.mpr hd
      rw [ite_eq_left hd']
      simp only [W, D, pureSaving, ite_eq_left hd, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    · have hd' : ¬ D ≤ 1 / 4 := by
        rw [← hquarter]
        exact fun hle => hd (Rat.cast_le.mp hle)
      rw [ite_eq_right hd']
      simp only [W, pureSaving, ite_eq_right hd, Rat.cast_zero]
  have hcastD : D = Q.card - (pureNum h / pureDen h : ℝ) * e := by
    simp only [D, pureDeficit, Rat.cast_sub, Rat.cast_natCast, Rat.cast_mul, Rat.cast_div]
  have hchecked : strictPure h e Q.card = true := by
    have hall : (pureRanks h).all (fun r => strictPure h r.1 r.2) = true := by
      rcases hh with rfl | rfl
      · exact seventh_checked
      · exact eighth_checked
    exact List.all_eq_true.mp hall (e, Q.card) hrank
  simp only [strictPure, Bool.and_eq_true, decide_eq_true_eq] at hchecked
  obtain ⟨⟨hD, hbands⟩, hscore⟩ := hchecked
  have hD' : D ≤ 1 / 2 := by
    have hhalf : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    rw [← hhalf]
    exact Rat.cast_le.mpr hD
  have hDpos : 0 < D := by
    obtain ⟨e', _, hm⟩ := List.mem_flatMap.mp hrank
    obtain ⟨j, hj, hp⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at hp
    obtain ⟨he', hj'⟩ := hp
    subst e'
    subst j
    have hx := (List.mem_filter.mp hj).2
    simp only [decide_eq_true_eq] at hx
    have hcast : (pureNum h : ℝ) * e < pureDen h * Q.card := by exact_mod_cast hx.2.2.1
    have hd : (0 : ℝ) < pureDen h := by rcases hh with rfl | rfl <;> norm_num [pureDen]
    have ht := (div_lt_iff₀ hd).2 (by linarith only [hcast] :
      ((pureNum h : ℝ) * e) < (Q.card : ℝ) * pureDen h)
    have hm : ((pureNum h : ℝ) * e) / pureDen h = (pureNum h / pureDen h : ℝ) * e := by
      field_simp [hd.ne']
    rw [hm] at ht
    rw [hcastD]
    linarith
  have hlo : 0 ≤ lo := by rcases hh with rfl | rfl <;> norm_num [lo, pureLower]
  have hcap : a ≤ cap := by
    refine ha'.trans ?_
    rcases hh with rfl | rfl <;> norm_num [cap, lo, pureLower]
  have hcap₀ : 0 ≤ cap := hy.pos.le.trans hcap
  have hW₀ : 0 ≤ W := by rw [hsave]; split_ifs <;> linarith
  have hW₂ : W ≤ 2 := by rw [hsave]; split_ifs <;> linarith
  have hbase : 0 ≤ 2 * cap - W * a := by
    linarith only [hcap, mul_le_mul_of_nonneg_right hW₂ hy.pos.le]
  have hrank' : 2 * (Q.card : ℝ) - 1 ≤ rate * e := by
    dsimp [rate]
    linarith only [hD', hcastD]
  have hHeight (j : ℕ) :
      (pureTailHeight h e Q.card j : ℝ) = (j : ℝ) * cap - ((j / 2 : ℕ) : ℝ) * W * lo := by
    simp only [pureTailHeight, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, cap, lo, W]
  have hHeight₀ (j : ℕ) (hj : 2 ≤ j) (_ : j ≤ h) :
      (0 : ℝ) ≤ (pureTailHeight h e Q.card j : ℝ) := by
    have h₁ : ((j / 2 : ℕ) : ℝ) * 2 ≤ j := by exact_mod_cast (show (j / 2) * 2 ≤ j by omega)
    have h₂ : 0 ≤ 2 * cap - W * lo := by
      linarith only [hbase, mul_le_mul_of_nonneg_left ha hW₀]
    rw [hHeight]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hcap₀,
      mul_nonneg (Nat.cast_nonneg (j / 2)) h₂]
  have ht' (j : ℕ) (hj : 2 ≤ j) (_ : j ≤ h) (r : ZMod e)
      (hr : r ∈ sumFinset (fun _ : Fin j => Q)) :
      LabelTail U S e r (pureTailHeight h e Q.card j) := by
    have hsave' : W = 0 ∨ (W = 2 - (2 * (Q.card : ℝ) - rate * e) ∧
        1 ≤ 2 * ((j / 2 : ℕ) : ℝ) * (1 - (2 * (Q.card : ℝ) - rate * e))) := by
      rw [hsave]
      split_ifs with h
      · right
        have hk : (1 : ℝ) ≤ (j / 2 : ℕ) := by exact_mod_cast (show 1 ≤ j / 2 by omega)
        have hsum : 2 * (Q.card : ℝ) - rate * e = 2 * D := by dsimp [rate]; linarith only [hcastD]
        rw [hsum]
        exact ⟨rfl, by
          have hh' : (1 / 2 : ℝ) ≤ 1 - 2 * D := by linarith
          have hp := mul_le_mul (show (2 : ℝ) ≤ 2 * ((j / 2 : ℕ) : ℝ) by linarith) hh' (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          linarith only [hp]⟩
      · exact Or.inl rfl
    have hreal : rate * a < windowMass P a t + windowMass P a t := by
      dsimp [rate]
      linarith
    have ht₀ := pure_profile_tail he hj hy hP.le_atTop htend hmass hQ hrank' hreal hT hbase hsave' hr
    have ht₁ : LabelTail U S e r ((j : ℝ) * cap - ((j / 2 : ℕ) : ℝ) * W * a) := by
      simpa only [ProfileTail, LabelTail, one_mul] using ht₀
    apply Row19.labelTail_mono ht₁
    rw [hHeight]
    have hW : 0 ≤ ((j / 2 : ℕ) : ℝ) * W := by positivity
    linarith only [mul_le_mul_of_nonneg_left ha hW]
  exact (not_lt_of_ge hex) (profile_lt_of_pure_bands hP h420 hlo ha hb hQ₀ hpowers
    ht' hHeight₀ hbands hscore)

end Erdos361.Row1.FirstPlateau
