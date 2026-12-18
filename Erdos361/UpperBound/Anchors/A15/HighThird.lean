module

public import Erdos361.UpperBound.Anchors.A15.Statement
public import Erdos361.UpperBound.Anchors.A15.HighGrowthGeometry
public import Erdos361.UpperBound.Anchors.A15.HighGrowthPacking
public import Erdos361.UpperBound.Rows.Row20.Basic

import Erdos361.UpperBound.Anchors.A15.HighThirdRanks
import Erdos361.UpperBound.Anchors.A15.HighThirdRankTwo
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Quotient growth in the third high interval -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A15

open Shared Row20

private theorem growth_large_rank {a j e v y m : ℝ} (he : 25 ≤ e)
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5)
    (hv : v ≤ a / 4) (hg : v + y ≤ a / 2) (hr : (2 * j - 1) * a ≤ y * e)
    (hm : m ≤ a / 2 + v + (anchor - 4 * a) * j / e) : m ≤ benchmark := by
  have he₀ : 0 < e := by linarith only [he]
  let r := j / e
  have hmul : (2 * j - 1) * a / e ≤ y := (div_le_iff₀ he₀).mpr hr
  have hdiv : (2 * j - 1) * a / e = 2 * a * r - a / e := by dsimp [r]; ring
  rw [hdiv] at hmul
  have hm' : m ≤ a / 2 + v + (anchor - 4 * a) * r := by simpa only [mul_div_assoc, r] using hm
  have hc : 0 ≤ anchor - 4 * a := by norm_num [anchor] at har ⊢; linarith only [har]
  have hc₂ : anchor - 4 * a ≤ 2 * a := by norm_num [anchor] at hal ⊢; linarith only [hal]
  have hbd : m ≤ anchor / 8 + a / 4 + (anchor - 4 * a) * (1 / (2 * e)) := by
    by_cases h : r ≤ 1 / 8 + 1 / (2 * e)
    · nlinarith only [hm', hv, mul_le_mul_of_nonneg_left h hc]
    · have hnon := sub_nonneg.mpr (le_of_not_ge h)
      have hprod := mul_nonneg (sub_nonneg.mpr hc₂) hnon
      have heq : a * (1 / (2 * e)) = a / e / 2 := by field_simp
      nlinarith only [hm', hg, hmul, hprod, heq]
  have hfrac : 1 / (2 * e) ≤ (1 / 50 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * e)).mpr
    linarith only [he]
  norm_num [anchor, benchmark] at har hbd ⊢
  have hprod := mul_le_mul_of_nonneg_left hfrac hc
  norm_num [anchor] at hprod
  linarith only [hbd, hprod, har]

/-- The doubled gates at `(S, S - 2a)`, `(S - a, S - a)` and `(S - a, 2 t)` with
`t = S - 3a` in the third high interval. -/
theorem highThird_pairs (hdouble : DoubledGate) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5) (hex : benchmark < P anchor) :
    let t := anchor - 3 * a
    let v := windowMass P a (anchor - a)
    0 < a ∧ a < t ∧ 7 * t < 1 ∧ v ≤ a / 4 ∧ v + windowMass P a (2 * t) ≤ a / 2 ∧
      windowMass P a anchor + windowMass P a (anchor - 2 * a) ≤ a / 2 ∧
      P anchor ≤ a / 2 + v + P t := by
  dsimp only
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1223 / 23100).trans_le hal
  have hmin : (27 / 1000 : ℝ) ≤ a := (by norm_num : (27 / 1000 : ℝ) ≤ 1223 / 23100).trans hal
  have hl : a < anchor - 3 * a := by norm_num [anchor] at har ⊢; linarith only [har]
  have h7 : 7 * (anchor - 3 * a) < 1 := by norm_num [anchor] at hal ⊢; linarith only [hal]
  have hlo : 0 ≤ anchor - a := by norm_num [anchor] at har ⊢; linarith only [har]
  have hlo₂ : 0 ≤ anchor - 2 * a := by norm_num [anchor] at har ⊢; linarith only [har]
  have htop : anchor - a ≤ anchor := sub_le_self _ ha.le
  have hsub : anchor - 2 * a ≤ anchor := sub_le_self _ (by positivity)
  have hpair := hdouble U S P a hP hclass hex hmin anchor (anchor - 2 * a)
    (by norm_num [anchor]) le_rfl hlo₂ hsub (by norm_num [anchor] at hal ⊢; linarith only [hal])
  have hdiag := hdouble U S P a hP hclass hex hmin (anchor - a) (anchor - a)
    hlo htop hlo htop (by norm_num [anchor] at hal ⊢; linarith only [hal])
  have hthird := hdouble U S P a hP hclass hex hmin (anchor - a) (2 * (anchor - 3 * a)) hlo htop
    (by linarith only [ha, hl]) (by norm_num [anchor] at hal ⊢; linarith only [hal])
    (by norm_num [anchor] at hal ⊢; linarith only [hal])
  refine ⟨ha, hl, h7, by linarith only [hdiag], hthird, hpair, ?_⟩
  unfold windowMass at hpair ⊢
  rw [show anchor - 2 * a - a = anchor - 3 * a by ring] at hpair
  rw [show anchor - a - a = anchor - 2 * a by ring]
  linarith only [hpair]

/-- The bounded quotient score excludes excess in every fixed order, so
excess in the third high interval has a diverging quotient order. Kneser then
doubles the projected prefix through `t = S - 3a`. -/
theorem highThird_growth (hdouble : DoubledGate) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5) (hex : benchmark < P anchor) :
    2 * windowMass P a (anchor - 3 * a) ≤ windowMass P a (2 * (anchor - 3 * a)) := by
  classical
  let t := anchor - 3 * a
  let T (n : ℕ) := ⌊t * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  let R (n : ℕ) := rowResidues (S n) (x n) (T n)
  let v := windowMass P a (anchor - a)
  let y := windowMass P a (2 * t)
  let z := windowMass P a t
  obtain ⟨ha, ht, h7, hv, hg, -, hm⟩ := highThird_pairs hdouble hP hclass hal har hex
  change v ≤ a / 4 at hv
  change v + y ≤ a / 2 at hg
  change P anchor ≤ a / 2 + v + P t at hm
  have ht₀ : 0 ≤ t := ha.le.trans ht.le
  have hx := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le ht₀))
  have h2T : Tendsto (fun n => ((2 * T n : ℕ) : ℝ) / n) U (𝓝 (2 * t)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hT.const_mul 2
  have hR := projectedPrefixLimit U S P x a hP.toIsProfile hx T t hT
  have hW := projectedPrefixLimit U S P x a hP.toIsProfile hx (fun n => 2 * T n) (2 * t) h2T
  have hP₃ := profileAlongCutoffs U S P hP.toIsProfile T t hT
  have hQ : ∀ᶠ n : ℕ in U, ∃ e, GrowthQuotient (S n) n (x n) e (T n) := by
    filter_upwards [hP.omits, hclass, hx.mem] with n hn hc hxn
    have ht' : (T n : ℝ) ≤ t * n := Nat.floor_le (mul_nonneg ht₀ (Nat.cast_nonneg n))
    have hbudget : 7 * T n ≤ n := by
      exact_mod_cast (show (7 : ℝ) * T n ≤ n from by
        linarith only [ht', mul_le_mul_of_nonneg_right h7.le (Nat.cast_nonneg (α := ℝ) n)])
    exact exists_growthQuotient hn hc.1 hxn hc.2 hbudget
  let eₙ (n : ℕ) := if h : ∃ e, GrowthQuotient (S n) n (x n) e (T n) then h.choose else 0
  have hchosen : ∀ᶠ n : ℕ in U, GrowthQuotient (S n) n (x n) (eₙ n) (T n) := by
    filter_upwards [hQ] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hmono (n : ℕ) : (R n + R n).card ≤ (rowResidues (S n) (x n) (2 * T n)).card :=
    Finset.card_le_card (double_projection_subset le_rfl)
  by_cases hbounded : ∃ M : ℕ, ∀ᶠ n : ℕ in U, eₙ n ≤ M
  · obtain ⟨M, hM⟩ := hbounded
    obtain ⟨e, -, he⟩ := boundedEventuallyConst U eₙ M hM
    have hQe : ∀ᶠ n : ℕ in U, GrowthQuotient (S n) n (x n) e (T n) := by
      filter_upwards [he, hchosen] with n h hn
      rwa [← h]
    have he₀ : 0 < e := hQe.exists.choose_spec.1
    have : NeZero e := ⟨he₀.ne'⟩
    obtain ⟨B, hB⟩ := exists_eventually_eq_of_finite U fun n =>
      (R n).image (ZMod.cast : ZMod (x n) → ZMod e)
    have hr : (2 * (B.card : ℝ) - 1) * a ≤ y * e := by
      apply le_of_tendsto_of_tendsto (hx.tendsto.const_mul _) (hW.mul_const (e : ℝ))
      filter_upwards [hB, hQe] with n hb hq
      have hzero : (0 : ZMod e) ∈ B := hb ▸ Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
      have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, hzero⟩
      have hv := hq.2.2.2.2.2.1
      change (((R n).image (ZMod.cast : ZMod (x n) → ZMod e)).card * 2 - 1) * x n ≤
        (R n + R n).card * e at hv
      rw [hb, Nat.mul_comm B.card 2] at hv
      have hv' : (2 * (B.card : ℝ) - 1) * x n ≤ (R n + R n).card * (e : ℝ) := by
        have h : ((2 * B.card - 1 : ℕ) : ℝ) * x n ≤ (R n + R n).card * (e : ℝ) := by exact_mod_cast hv
        simpa only [Nat.cast_sub (by omega : 1 ≤ 2 * B.card), Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one] using h
      have hc : ((R n + R n).card : ℝ) ≤ (rowResidues (S n) (x n) (2 * T n)).card := by
        exact_mod_cast hmono n
      simpa only [← mul_div_assoc, div_mul_eq_mul_div] using
        div_le_div_of_nonneg_right (hv'.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
          (Nat.cast_nonneg n)
    have hTx : ∀ᶠ n : ℕ in U, x n ≤ T n := by
      filter_upwards [(hT.sub hx.tendsto).eventually (lt_mem_nhds (sub_pos.mpr ht)),
        hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
      have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
      exact_mod_cast ((div_lt_div_iff_of_pos_right hn₀').mp (sub_pos.mp hn)).le
    have hp : (e : ℝ) * P t ≤ (B.card : ℝ) * (t - a) := by
      have hlim := ((hT.sub hx.tendsto).add
        ((tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop)).const_mul (B.card : ℝ)
      rw [add_zero] at hlim
      apply le_of_tendsto_of_tendsto (hP₃.const_mul (e : ℝ)) hlim
      filter_upwards [hB, hQe, hTx] with n hb hq hTxn
      have h := growth_prefix_count hq.2.1 (S := S n) (T := T n) rfl hTxn
      dsimp only at h
      change (e : ℝ) * semigroupPrefixCard (S n) (T n) ≤
        (((R n).image (ZMod.cast : ZMod (x n) → ZMod e)).card : ℝ) * ((T n : ℝ) - x n + e) at h
      rw [hb] at h
      simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
    have he₀' : (0 : ℝ) < e := by exact_mod_cast he₀
    have hp' : P t ≤ (B.card : ℝ) * (t - a) / e :=
      (le_div_iff₀ he₀').mpr (by simpa only [mul_comm (e : ℝ) (P t)] using hp)
    have hmass : P anchor ≤ a / 2 + v + (anchor - 4 * a) * B.card / e := by
      have hEq : t - a = anchor - 4 * a := by dsimp [t]; ring
      rw [hEq, mul_comm (B.card : ℝ)] at hp'
      linarith only [hm, hp']
    have he₂₅ : e < 25 := by
      by_contra! h
      exact hex.not_ge (growth_large_rank (by exact_mod_cast h) hal har hv hg hr hmass)
    obtain ⟨n, hbn, hqn, hcn⟩ := (hB.and (hQe.and hclass)).exists
    have hzero : (0 : ZMod e) ∈ B := hbn ▸ Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
    have hmiss := hqn.2.2.2.2.1
    change (n : ZMod e) ∉ OpenMathAgents.sumFinset (fun _ : Fin 7 =>
      (R n).image (ZMod.cast : ZMod (x n) → ZMod e)) at hmiss
    rw [hbn] at hmiss
    obtain ⟨d, hd, hd₀, hd', hjd⟩ := growth_rank_divisor he₀ hcn.1 B hzero hmiss
    have hj : B.card ≤ e := by simpa only [ZMod.card] using Finset.card_le_univ B
    have har' : a ≤ 921 / 15400 := by norm_num [anchor] at har; exact har
    rcases third_growth_rank_cases he₀ he₂₅ hj hd₀ hd hd' hjd hal har' hv hg hr hmass with ⟨ho, hj₂⟩ | hcap
    · obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U fun n => (n : ZMod e)
      have hfix : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ GrowthQuotient (S n) n (x n) e (T n) ∧
          (R n).image (ZMod.cast : ZMod (x n) → ZMod e) = B := hb.and (hQe.and hB)
      have hscore : P anchor ≤ (3 / 4) * a + P t := by linarith only [hm, hv]
      exact (hex.not_ge (highThird_rank_two_bound hP hx har ho hj₂ hzero hfix hscore)).elim
    · exact (hex.not_ge hcap).elim
  · have hgrowth : 2 * z ≤ y := by
      by_contra! hbad
      obtain ⟨M, hM⟩ := exists_nat_gt (a / (2 * z - y))
      have hM₀ : 0 < (M : ℝ) := lt_of_le_of_lt (div_nonneg ha.le (by linarith only [hbad])) hM
      have heM : ∀ᶠ n : ℕ in U, M ≤ eₙ n := by
        filter_upwards [Ultrafilter.eventually_not.mpr (fun h => hbounded ⟨M, h⟩)] with n hn
        omega
      have hlim : 2 * z * M ≤ y * M + a := by
        apply le_of_tendsto_of_tendsto (hR.const_mul 2 |>.mul_const (M : ℝ))
          ((hW.mul_const (M : ℝ)).add hx.tendsto)
        filter_upwards [hchosen, heM] with n hq hn
        have hr := hq.2.2.2.2.2.2
        change 2 * (R n).card * (eₙ n) ≤ (R n + R n).card * (eₙ n) + x n at hr
        have hcast : (2 : ℝ) * (R n).card * eₙ n ≤ (R n + R n).card * (eₙ n : ℝ) + x n := by exact_mod_cast hr
        have hmono' : ((R n + R n).card : ℝ) ≤ (rowResidues (S n) (x n) (2 * T n)).card := by
          exact_mod_cast hmono n
        have hbound : (2 : ℝ) * (R n).card * M ≤
            (rowResidues (S n) (x n) (2 * T n)).card * (M : ℝ) + x n := by
          rcases le_or_gt ((2 : ℝ) * (R n).card) (R n + R n).card with h | h
          · linarith only [mul_le_mul_of_nonneg_right h hM₀.le,
              mul_le_mul_of_nonneg_right hmono' hM₀.le,
              Nat.cast_nonneg (α := ℝ) (x n)]
          · have hh := mul_le_mul_of_nonneg_left (show (M : ℝ) ≤ eₙ n by exact_mod_cast hn) (sub_nonneg.mpr h.le)
            nlinarith only [hh, hcast,
              mul_le_mul_of_nonneg_right hmono' hM₀.le]
        simpa only [add_div, div_mul_eq_mul_div, ← mul_div_assoc] using
          div_le_div_of_nonneg_right hbound (Nat.cast_nonneg n)
      have hg' := (div_lt_iff₀ (by linarith only [hbad])).mp hM
      linarith only [hlim, hg', mul_comm (M : ℝ) (2 * z - y)]
    exact hgrowth

/-- Excess in the third high interval has the diverging-order donor floor. -/
theorem highThird_floor (hdouble : DoubledGate) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5) (hex : benchmark < P anchor) :
    benchmark - 7 * a / 8 < P (anchor - 4 * a) := by
  obtain ⟨-, -, -, hv, hg, -, hm⟩ := highThird_pairs hdouble hP hclass hal har hex
  have hgrowth := highThird_growth hdouble hP hclass hal har hex
  have heq : P (anchor - 3 * a) = windowMass P a (anchor - 3 * a) + P (anchor - 4 * a) := by
    rw [windowMass, show anchor - 3 * a - a = anchor - 4 * a by ring]
    ring
  linarith only [hm, hv, hg, hgrowth, heq, hex]

end Erdos361.A15
