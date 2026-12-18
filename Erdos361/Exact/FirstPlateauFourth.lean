module

public import Erdos361.UpperBound.Rows.Row1.StrongerFourth
import all Erdos361.UpperBound.Rows.Row1.StrongerFourth
public import Erdos361.Exact.FirstPlateauChecks

public import Erdos361.UpperBound.Shared.Statements
public import Erdos361.Certificates.Row1Middle.Fourth
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row1.RampPairRanks
import Erdos361.UpperBound.Rows.Row1.TripleWidths
import Erdos361.UpperBound.Rows.Row19.Windows
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict fourth-power scores -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row1.FirstPlateau

open Shared Certificates.Row1Middle
open OpenMathAgents (sumFinset mem_sumFinset_iff)

theorem profile_lt_of_fourth_rank_strips {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo ell : ℝ} {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hlo : 0 ≤ lo) (ha : lo ≤ a) (hell : ell ≤ 1) (heodd : Odd e)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hC₀ : 0 ∈ C) (hC : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ r ∈ C, LabelTail U S e r (1 - ell))
    {t₁ t₂ t₃ t₄ : ℝ} {m₀ m₁ m₂ m₃ m₄ : ℕ}
    (h₁ : t₁ ≤ 79 / 280) (h₂ : t₂ ≤ t₁) (h₃ : t₃ ≤ t₂) (h₄ : t₄ ≤ t₃) (h₅ : lo ≤ t₄)
    (hb₀ : FourthRankStrip e lo ell (79 / 280) m₀) (hb₁ : FourthRankStrip e lo ell t₁ m₁)
    (hb₂ : FourthRankStrip e lo ell t₂ m₂) (hb₃ : FourthRankStrip e lo ell t₃ m₃)
    (hb₄ : FourthRankStrip e lo ell t₄ m₄)
    (hscore : m₀ * (79 / 280 - t₁) + m₁ * (t₁ - t₂) + m₂ * (t₂ - t₃) +
      m₃ * (t₃ - t₄) + m₄ * (t₄ - lo) < (e : ℝ) / 20) :
    P (79 / 280) < 1 / 20 := by
  classical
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
    have hCC₀ : (0 : ZMod e) ∈ C + C := by simpa using Finset.add_mem_add hC₀ hC₀
    have hCC : e ≤ (C + C).card + 2 := by
      have h := T2.halfSupport_double_card hC₀ hC hmiss
      omega
    have hdouble (r : ZMod e) (hr : r ∈ C + C) : LabelTail U S e r (2 - 2 * ell) := by
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hr
      have h := T2.labelTail_add_labelTail hP.le_atTop (sub_nonneg.mpr hell)
        (sub_nonneg.mpr hell) (htail _ hx) (htail _ hy)
      rwa [show 1 - ell + (1 - ell) = 2 - 2 * ell by ring] at h

    have hrank {t : ℝ} {m : ℕ} (h : FourthRankStrip e lo ell t m) : (A t).card ≤ m := by
      induction h with
      | @lower t _ hx =>
          have he : A t = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro r hr
            obtain ⟨hF', hr'⟩ := Finset.mem_filter.mp hr
            exact (not_lt_of_ge (hx.trans (hF r hF'))) hr'
          simp [he]
      | @single t m k hk hx hm =>
          by_cases ht : lo < t
          · obtain ⟨d, R, Q, hd, hnd, _, hr, hQ, hR⟩ := quotient_of_tail_miss hk (hA₀ ht) hC₀ h420 hb
              (hword (sub_nonneg.mpr hell) (by linarith) htail)
            have hd₉ := odd_order_ge_nine (Odd.of_dvd_nat heodd hd) hnd
            have hc : C.card = (e - 1) / 2 := by omega
            rw [hc] at hQ
            exact (le_strongerFourthRank (NeZero.pos e) hk hd hd₉ hr hQ hR).trans hm
          · have he : A t = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro r hr
              obtain ⟨hF', hr'⟩ := Finset.mem_filter.mp hr
              exact (not_lt_of_ge ((le_of_not_gt ht).trans (hF r hF'))) hr'
            simp [he]
      | @double m k hk t ht hm =>
          by_cases ht' : lo < t
          · exact (dense_tail_rank hk heodd (hA₀ ht') hCC₀ hCC h420 hb
              (hword (by linarith) (by linarith) hdouble)).trans hm
          · have he : A t = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro r hr
              obtain ⟨hF', hr'⟩ := Finset.mem_filter.mp hr
              exact (not_lt_of_ge ((le_of_not_gt ht').trans (hF r hF'))) hr'
            simp [he]
      | @trivial t _ hm =>
          have hcard : (A t).card ≤ e := by
            simpa only [ZMod.card] using Finset.card_le_univ (A t)
          exact hcard.trans hm
    have hmass' : (e : ℝ) * P s ≤ ∑ r ∈ A s, (s - f r) := by
      refine hmass.trans ?_
      apply le_of_eq
      symm
      refine Finset.sum_subset (fun _ hr => (Finset.mem_filter.mp hr).1) ?_
      intro r hr hn
      by_cases hr₀ : r = 0
      · subst r
        have hf : f 0 = lo := by simp [f]
        have ht : s ≤ lo := by
          by_contra! ht
          exact hn (Finset.mem_filter.mpr ⟨hr, by simpa [hf] using ht⟩)
        have hlos : lo ≤ s := (ha.trans has)
        linarith
      · have hp := hFpos _ hr hr₀
        have hpack := (labelPacking (NeZero.pos e) hP hs hμ hp).1
        exact False.elim (hn (Finset.mem_filter.mpr ⟨hr, by simp only [f, ite_eq_right hr₀]; linarith⟩))
    have hwidth := hmass'.trans (width_sum_four h₁ h₂ h₃ h₄
      (fun r hr => hF r (Finset.mem_filter.mp hr).1))
    have hfilter {t : ℝ} (ht : t ≤ s) : ((A s).filter fun r => f r < t) = A t := by
      ext r
      simp only [A, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le ht⟩, h.2⟩⟩
    rw [hfilter h₁, hfilter (h₂.trans h₁), hfilter (h₃.trans (h₂.trans h₁)),
      hfilter (h₄.trans (h₃.trans (h₂.trans h₁)))] at hwidth
    have hcap {t : ℝ} {m : ℕ} (h : FourthRankStrip e lo ell t m) : ((A t).card : ℝ) ≤ m := by
      exact_mod_cast hrank h
    have hprod := hwidth.trans (add_le_add
      (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (hcap hb₀) (sub_nonneg.mpr h₁))
        (mul_le_mul_of_nonneg_right (hcap hb₁) (sub_nonneg.mpr h₂)))
        (mul_le_mul_of_nonneg_right (hcap hb₂) (sub_nonneg.mpr h₃)))
        (mul_le_mul_of_nonneg_right (hcap hb₃) (sub_nonneg.mpr h₄)))
        (mul_le_mul_of_nonneg_right (hcap hb₄) (sub_nonneg.mpr h₅)))
    apply lt_of_mul_lt_mul_left _ (Nat.cast_pos.mpr (NeZero.pos e) : (0 : ℝ) < e).le
    simpa only [s, div_eq_mul_inv, one_mul] using hprod.trans_lt hscore
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ has.le]
    norm_num

/-- The four-block comparisons in the ledger use the sharp physical tails and
the rational bounds over the finite list of quotient orders. -/
theorem windowMass_le_strongerFourth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y t : ℝ} {y : ℕ → ℕ} {p q k i : ℕ} {lo : ℚ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (hy : IsActualPeriod U S y Y)
    (hq : 0 < q) (hrate : (13 / 51 : ℝ) ≤ p / q) (ht : 0 ≤ t) (hbud : 4 * t ≤ 1 + Y)
    (hlo : 0 ≤ lo) (ha : (lo : ℝ) ≤ a) (hT : t ≤ 79 / 280 - i * (lo : ℝ))
    (hY : (k : ℝ) * (lo : ℝ) ≤ Y)
    (hcheck : fourthOrders.all (strictFourth lo p q k i) = true)
    (hex : 1 / 20 ≤ P (79 / 280)) :
    windowMass P Y t ≤ (p / q : ℝ) * Y := by
  by_contra! hexc
  obtain ⟨e, b, C, hodd, hnd, hm, hpos, _, hb, hC₀, hC, hmiss, htail⟩ :=
    stronger_fourth_excess_tails hP h420 hy hq (by linarith) ht hbud hexc
  have he : e ∈ fourthOrders := by
    rcases stronger_fourth_orders hrate hnd hm hpos with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  let _ : NeZero e := ⟨by have := Nat.odd_iff.mp hodd; omega⟩
  let ell := fourthEll lo p q k i e
  have hΔ : ((e : ℚ) + 1) / 4 > (p / q : ℚ) * e := by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_one] using (show (p / q : ℝ) * e < ((e : ℝ) + 1) / 4 by linarith only [hpos])
  have he' := List.all_eq_true.mp hcheck e he
  simp only [strictFourth, not_le.mpr hΔ, ite_false] at he'
  change (let (u, v, w, x, y) := fourthBands lo ell e
    fourthBandOK lo ell e u && fourthBandOK lo ell e v && fourthBandOK lo ell e w &&
      fourthBandOK lo ell e x && fourthBandOK lo ell e y &&
      decide (ell ≤ 1 ∧ lo ≤ y.endpt ∧ y.endpt ≤ x.endpt ∧ x.endpt ≤ w.endpt ∧
        w.endpt ≤ v.endpt ∧ v.endpt ≤ (79 / 280 : ℚ) ∧
        u.cap * (79 / 280 - v.endpt) + v.cap * (v.endpt - w.endpt) +
          w.cap * (w.endpt - x.endpt) + x.cap * (x.endpt - y.endpt) +
          y.cap * (y.endpt - lo) < (e : ℚ) / 20)) = true at he'
  rcases hbands : fourthBands lo ell e with ⟨u, v, w, x, z⟩
  simp only [hbands, Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, hx⟩, hz⟩, hEll, hZ, hX, hW, hV, hTop, hscore⟩ := he'
  have huTop : u.endpt = 79 / 280 := by
    simp only [fourthBands] at hbands
    split at hbands <;> exact congrArg (fun f => f.1.endpt) hbands.symm
  have hΔ' : 0 ≤ (2 : ℝ) - 2 * (((e : ℝ) + 1) / 4 - (p / q : ℝ) * e) := by
    have hp := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    linarith
  have ht' (r : ZMod e) (hr : r ∈ C) : LabelTail U S e r (1 - (ell : ℝ)) := by
    apply Row19.labelTail_mono (htail r hr)
    have h := mul_le_mul_of_nonneg_left hY hΔ'
    have hcast : (ell : ℝ) = 1 - 2 * (79 / 280 - i * (lo : ℝ)) +
        2 * (1 - (((e : ℝ) + 1) / 4 - (p / q : ℝ) * e)) * (k * (lo : ℝ)) := by
      simp only [ell, fourthEll, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
    rw [hcast]
    nlinarith only [hT, h]
  have hu' := fourthRankStrip_of_check hu
  rw [huTop] at hu'
  norm_num at hu'
  have hTopR : (v.endpt : ℝ) ≤ 79 / 280 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hTop
  exact (not_lt_of_ge hex) (profile_lt_of_fourth_rank_strips hP h420 (by exact_mod_cast hlo) ha
    (by exact_mod_cast hEll) hodd hb hC₀ hC hmiss ht' hTopR (by exact_mod_cast hV)
    (by exact_mod_cast hW) (by exact_mod_cast hX) (by exact_mod_cast hZ) hu'
    (fourthRankStrip_of_check hv) (fourthRankStrip_of_check hw) (fourthRankStrip_of_check hx)
    (fourthRankStrip_of_check hz) (by
      simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hscore))

end Erdos361.Row1.FirstPlateau
