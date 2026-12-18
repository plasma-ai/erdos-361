module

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

/-! # Physical rank bounds for the last pure powers in the middle replay -/

@[expose] public section

open Filter Topology OpenMathAgents
open scoped Pointwise

namespace Erdos361.Row1

open Shared A15 Row19 Certificates.Row1Middle

private theorem eight_is_double_four {e : ℕ} (Q : Finset (ZMod e)) :
    sumFinset (fun _ : Fin 8 => Q) = sumFinset (fun _ : Fin 4 => Q) + sumFinset (fun _ : Fin 4 => Q) := by
  change 0 + Q + Q + Q + Q + Q + Q + Q + Q =
    (0 + Q + Q + Q + Q) + (0 + Q + Q + Q + Q)
  simp [add_assoc]

private theorem finite_pureRank {S : AddSubmonoid ℕ} {n y T h : ℕ}
    (hh : h = 7 ∨ h = 8) (hn : n ∉ S) (h420 : 420 ∣ n) (hy : y ∈ S) (hy₀ : 0 < y)
    (hbudget : h * T + 1 ≤ n + y)
    (hstrict : pureNum h * y < pureDen h * (rowResidues S y T).card) :
    ∃ e, 0 < e ∧ e < 55 ∧ e ∣ y ∧
      let Q := (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)
      (e, Q.card) ∈ pureRanks h ∧ (n : ZMod e) ∉ sumFinset (fun _ : Fin h => Q) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ h → j * (Q.card - 1) + 1 ≤
        (sumFinset (fun _ : Fin j => Q)).card) := by
  classical
  have : NeZero y := ⟨hy₀.ne'⟩
  let R := rowResidues S y T
  have hR : (0 : ZMod y) ∈ R := zero_mem_rowResidues S y T
  have hmiss : (n : ZMod y) ∉ sumFinset (fun _ : Fin h => R) := by
    apply wordOmission S n y h (fun _ => T) hn hy hy₀
    simpa [Finset.sum_const, mul_comm] using hbudget
  obtain ⟨e, he, he₀, hpre, _, hpartial, _, hcard⟩ :=
    kneserZModQuotient y h (fun _ => R) (by omega) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  let Q := R.image (ZMod.cast : ZMod y → ZMod e)
  have hQ₀ : (0 : ZMod e) ∈ Q := Finset.mem_image.mpr ⟨0, hR, ZMod.cast_zero⟩
  have hm := mt (hpre (n : ZMod y)).mpr hmiss
  rw [ZMod.cast_natCast he n] at hm
  change (n : ZMod e) ∉ sumFinset (fun _ : Fin h => Q) at hm
  have hnd : ¬ e ∣ 420 := by
    intro hd
    apply hm
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans h420)]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hQ₀, by simp⟩
  have hcardQ : 1 ≤ Q.card := Finset.card_pos.mpr ⟨0, hQ₀⟩
  have hpowers (j : ℕ) (hj : 2 ≤ j) (hjh : j ≤ h) : j * (Q.card - 1) + 1 ≤
      (sumFinset (fun _ : Fin j => Q)).card := by
    have hh := (hpartial j hjh (by omega)).2
    change (∑ _ : Fin j, Q.card) ≤ (sumFinset (fun _ : Fin j => Q)).card + (j - 1) at hh
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hh
    rw [Nat.mul_sub, Nat.mul_one]
    have h := Nat.le_mul_of_pos_right j (show 0 < Q.card by omega)
    omega
  have hsize : R.card * e ≤ Q.card * y := hcard ⟨0, by omega⟩
  have hrate : pureNum h * e < pureDen h * Q.card := by
    have ht : pureNum h * e * y < pureDen h * Q.card * y := calc
      pureNum h * e * y = pureNum h * y * e := by ring
      _ < pureDen h * R.card * e := Nat.mul_lt_mul_of_pos_right hstrict he₀
      _ ≤ pureDen h * Q.card * y := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (pureDen h) hsize
    exact Nat.lt_of_mul_lt_mul_right ht
  have hupper : Q.card ≤ pureRankLimit h e := by
    rcases hh with rfl | rfl
    · have hcap : (sumFinset (fun _ : Fin 7 => Q)).card < e := by
        simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hm
      have hsz := hpowers 7 (by decide) le_rfl
      simp only [pureRankLimit, ite_true]
      omega
    · rw [eight_is_double_four] at hm
      have hhalf := halfWordZMod e n _ hm
      have hnEven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans h420)
      have hsz := hpowers 4 (by decide) (by decide)
      simp only [pureRankLimit, show (8 : ℕ) ≠ 7 by decide, ite_false]
      by_cases hp : e % 2 = 0
      · rw [ite_eq_left hp]
        have hE : Even e := even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hp)
        have hcap := hhalf.2 hE hnEven
        omega
      · rw [ite_eq_right hp]
        have hO : Odd e := Nat.odd_iff.mpr (by omega)
        have hcap := hhalf.1 hO
        omega
  have he55 : e < 55 := by
    rcases hh with rfl | rfl
    · simp only [pureNum, pureDen, pureRankLimit, ite_true, one_mul] at hrate hupper
      omega
    · simp only [pureNum, pureDen, pureRankLimit, show (8 : ℕ) ≠ 7 by decide, ite_false] at hrate hupper
      split at hupper <;> omega
  have hcardLE : Q.card ≤ e := by simpa only [ZMod.card] using Finset.card_le_univ Q
  refine ⟨e, he₀, he55, he, ?_, hm, hpowers⟩
  exact List.mem_flatMap.mpr ⟨e, List.mem_range.mpr he55, List.mem_map.mpr
    ⟨Q.card, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true ⟨he₀, hnd, hrate, hupper⟩⟩, rfl⟩⟩

private theorem physicalPureRank {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {y : ℕ → ℕ} {h : ℕ}
    (hh : h = 7 ∨ h = 8) (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hy : IsActualPeriod U S y a) (ht : 0 ≤ t) (hbudget : (h : ℝ) * t ≤ 1 + a)
    (hex : (pureNum h / pureDen h : ℝ) * a < windowMass P a t) :
    ∃ (e : ℕ) (b : ZMod e) (Q : Finset (ZMod e)) (T : ℕ → ℕ),
      0 < e ∧ (e, Q.card) ∈ pureRanks h ∧ 0 ∈ Q ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ h → j * (Q.card - 1) + 1 ≤
        (sumFinset (fun _ : Fin j => Q)).card) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U (𝓝 (windowMass P a t)) ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      ∀ᶠ n : ℕ in U, 0 < y n ∧ e ∣ y n ∧
        (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = Q := by
  have hden : (0 : ℝ) < pureDen h := by rcases hh with rfl | rfl <;> norm_num [pureDen]
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨W, _, hlim, hbud, horder, hmass⟩ := inwardTrim U S P y a (fun n => n) 1 h
    (fun _ => t) hP.toIsProfile hy hone (by linarith [hy.pos]) (fun _ => ht)
    (by simpa [Finset.sum_const, mul_comm] using hbudget)
  let i₀ : Fin h := ⟨0, by omega⟩
  let T := W i₀
  have hsame (i : Fin h) (n : ℕ) : W i n = T n :=
    le_antisymm (horder i i₀ le_rfl n) (horder i₀ i le_rfl n)
  have hbud' : ∀ᶠ n in U, h * T n + 1 ≤ n + y n := by
    filter_upwards [hbud] with n hb
    simpa only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hb
  have hdiff := ((hmass i₀).const_mul (pureDen h : ℝ)).sub (hy.tendsto.const_mul (pureNum h : ℝ))
  have hpositive : 0 < (pureDen h : ℝ) * windowMass P a t - (pureNum h : ℝ) * a := by
    have hm := mul_lt_mul_of_pos_left hex hden
    have hmul : (pureDen h : ℝ) * (pureNum h / pureDen h * a) = pureNum h * a := by
      field_simp [hden.ne']
    linarith only [hm, hmul]
  have hstrict : ∀ᶠ n in U, pureNum h * y n < pureDen h * (rowResidues (S n) (y n) (T n)).card := by
    filter_upwards [hdiff.eventually (lt_mem_nhds hpositive), hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hh := sub_pos.mp hn
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hnR] at hh
    exact_mod_cast hh
  have hy₀ : ∀ᶠ n in U, 0 < y n := by
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  have hev : ∀ᶠ n in U, ∃ e < 55, 0 < e ∧ e ∣ y n ∧
      let Q := (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e)
      (e, Q.card) ∈ pureRanks h ∧ (n : ZMod e) ∉ sumFinset (fun _ : Fin h => Q) ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ h → j * (Q.card - 1) + 1 ≤
        (sumFinset (fun _ : Fin j => Q)).card := by
    filter_upwards [h420, hP.omits, hy.mem, hy₀, hbud', hstrict] with n hc hn hym hyn hb hW
    obtain ⟨e, he, he55, hdiv, hgood⟩ := finite_pureRank hh hn hc hym hyn hb hW
    exact ⟨e, he55, he, hdiv, hgood⟩
  have hev' : ∀ᶠ n in U, ∃ e ≤ 55, 0 < e ∧ e ∣ y n ∧
      let Q := (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e)
      (e, Q.card) ∈ pureRanks h ∧ (n : ZMod e) ∉ sumFinset (fun _ : Fin h => Q) ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ h → j * (Q.card - 1) + 1 ≤
        (sumFinset (fun _ : Fin j => Q)).card := hev.mono fun n hn => by
    obtain ⟨e, he, hgood⟩ := hn
    exact ⟨e, he.le, hgood⟩
  obtain ⟨e, -, he⟩ := exists_eventually_of_bounded hev'
  have he₀ : 0 < e := by
    obtain ⟨n, hn⟩ := he.exists
    exact hn.1
  let _ : NeZero e := ⟨he₀.ne'⟩
  obtain ⟨Q, hQ⟩ := exists_eventually_eq U fun n =>
    (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e)
  obtain ⟨n, hne, hQn⟩ := (he.and hQ).exists
  obtain ⟨_, _, hr, _, hp⟩ := hne
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  rw [hQn] at hr hp
  have hQ₀ : 0 ∈ Q := by
    rw [← hQn]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  exact ⟨e, b, Q, T, he₀, hr, hQ₀, hp, hlim i₀, hmass i₀, hb,
    (hy₀.and (he.and hQ)).mono fun _ hn => ⟨hn.1, hn.2.1.2.1, hn.2.2⟩⟩

private theorem le_liftedTailRank {e q k m d R Q : ℕ}
    (he : 0 < e) (hk : 0 < k) (hdiv : d ∣ e) (hnd : ¬ d ∣ 420) (hd : 0 < d)
    (hm : m * d ≤ R * e) (hq : q * d ≤ Q * e)
    (hR : k * R + Q + 1 ≤ d + k) : m ≤ liftedTailRank e q k := by
  have hc : (q * d + e - 1) / e ≤ Q := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul he).2
    rw [Nat.succ_mul]
    omega
  have hR' : R ≤ (d + k - 1 - (q * d + e - 1) / e) / k := by
    apply (Nat.le_div_iff_mul_le hk).2
    rw [Nat.mul_comm]
    omega
  have hh : m ≤ (e / d) * R := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      m * d ≤ R * e := hm
      _ = ((e / d) * R) * d := by rw [Nat.mul_comm (e / d) R, Nat.mul_assoc, Nat.div_mul_cancel hdiv]
  refine hh.trans ((Nat.mul_le_mul_left (e / d) hR').trans ?_)
  exact Finset.le_sup (f := fun d => (e / d) * ((d + k - 1 - (q * d + e - 1) / e) / k))
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd he hdiv; omega), hd, hdiv, hnd⟩)

private theorem pure_width_bound {e h j : ℕ} {F : Finset (ZMod e)} {f : ZMod e → ℝ}
    {lo : ℚ} {bs : List PureBand} (hchecked : pureBandsOK h e j lo bs = true)
    (hcap : ∀ b ∈ bs, ((F.filter fun r => f r < (b.endpoint : ℝ)).card : ℝ) ≤ b.count) :
    ∑ r ∈ F, (79 / 280 - max (lo : ℝ) (f r)) ≤ (pureScore lo bs : ℝ) := by
  classical
  induction bs generalizing lo with
  | nil =>
      have hlo : lo = 79 / 280 := by simpa only [pureBandsOK, decide_eq_true_eq] using hchecked
      rw [hlo, pureScore, Rat.cast_zero]
      apply Finset.sum_nonpos
      intro r hr
      apply sub_nonpos.mpr
      simp
  | cons b bs ih =>
      simp only [pureBandsOK, Bool.and_eq_true, decide_eq_true_eq] at hchecked
      obtain ⟨⟨hlo, _⟩, hrec⟩ := hchecked
      have hloR : (lo : ℝ) ≤ b.endpoint := by exact_mod_cast hlo
      have hcap₀ := hcap b List.mem_cons_self
      have hcap' (c : PureBand) (hc : c ∈ bs) :=
        hcap c (List.mem_cons_of_mem _ hc)
      have hp := ih hrec hcap'
      have hstep (r : ZMod e) :
          79 / 280 - max (lo : ℝ) (f r) ≤ 79 / 280 - max (b.endpoint : ℝ) (f r) +
            if f r < (b.endpoint : ℝ) then (b.endpoint : ℝ) - lo else 0 := by
        split_ifs with hr
        · rw [max_eq_left hr.le]
          linarith only [le_max_left (lo : ℝ) (f r)]
        · have hr' : (b.endpoint : ℝ) ≤ f r := le_of_not_gt hr
          rw [max_eq_right (hloR.trans hr'), max_eq_right hr', add_zero]
      have hsum := Finset.sum_le_sum (s := F) (fun r _ => hstep r)
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
      simp only [pureScore, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]
      linarith only [hsum, hp, mul_le_mul_of_nonneg_right hcap₀ (sub_nonneg.mpr hloR)]

private theorem profile_le_of_pure_bands {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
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
    (hscore : pureScore (pureLower h) bs ≤ (e : ℚ) / 20) :
    P (79 / 280) ≤ 1 / 20 := by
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
    have hv : (pureScore (pureLower h) bs : ℝ) ≤ (e : ℝ) / 20 := by
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ).mpr hscore)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos e) : (0 : ℝ) < e)
    simpa only [s, div_eq_mul_inv, one_mul] using hmass'.trans hv
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ has.le]
    norm_num

/-- The seventh and eighth words close their middle rows at a shared lower
endpoint for each power. -/
theorem windowMass_le_pureRank {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {y : ℕ → ℕ} {h : ℕ}
    (hh : h = 7 ∨ h = 8) (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hy : IsActualPeriod U S y a) (ha : (pureLower h : ℝ) ≤ a) (ha' : a ≤ 59 / 1000)
    (ht : 0 ≤ t) (hT : t ≤ 79 / 280 - 3 * (pureLower h : ℝ)) (hbudget : (h : ℝ) * t ≤ 1 + a)
    (hex : 1 / 20 < P (79 / 280)) :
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
  have hchecked : pureRankOK h e Q.card = true := by
    have hall : (pureRanks h).all (fun r => pureRankOK h r.1 r.2) = true := by
      rcases hh with rfl | rfl
      · exact seventhRanks_checked
      · exact eighthRanks_checked
    exact List.all_eq_true.mp hall (e, Q.card) hrank
  simp only [pureRankOK, Bool.and_eq_true, decide_eq_true_eq] at hchecked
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
            (show (0 : ℝ) ≤ 2 * ((j / 2 : ℕ) : ℝ) by positivity)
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
  exact (not_le_of_gt hex) (profile_le_of_pure_bands hP h420 hlo ha hb hQ₀ hpowers
    ht' hHeight₀ hbands hscore)

end Erdos361.Row1
