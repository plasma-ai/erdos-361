module

public import Erdos361.UpperBound.Anchors.A15.PureWidths
public import Erdos361.Certificates.T5bMixedSix.Data

import Erdos361.Certificates.A15Powers.Sound
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The mixed sixfold gate on the 420 class

On multiples of `420` with `a ≥ 33/800`, two windows through `t ≤ 7/23 - 3 · 33/800` and one
through `u ≤ t` with `4t + 2u ≤ 1 + a` carry `2 z(t) + z(u) ≤ 14a/25`; rows 21
and 26 use it at `t = s - 3a`, `u = s - 4a`. A violation fixes a quotient of order `e` with
inputs `0 ∈ Y ⊆ X` whose word `2(2X + Y)` omits the target. Kneser and the complementary pairs
(`Shared.halfWordZMod`) leave the ranks `Certificates.T5bMixedSix.mixedRanks`, each with
`2|X| + |Y| - 1 ≤ 14e/25`, so the weighted holes stay below one fiber and every pair of
`X`-labels fills its sum label (`A15.repeated_core_profile_tails`): the tails of `2X` and `3X`
start at `2t` and `3t`. After normalizing the target, `X` is one of the listed cores, whose
widths at `7/23` total at most `3e/55`, so `P(7/23) ≤ 3/55`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.T5b

open Shared T6 A15 Certificates Certificates.A15Powers Certificates.T5bMixedSix

/-- The finite quotient of a mixed sixfold violation. -/
private def MixedQuotient (S : AddSubmonoid ℕ) (n x e T V : ℕ) : Prop :=
  let X := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
  let Y := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
  0 < e ∧ e ∣ x ∧ (n : ZMod e) ∉ (X + X + Y) + (X + X + Y) ∧ (e, X.card, Y.card) ∈ mixedRanks ∧
    (rowResidues S x V).card * e ≤ Y.card * x

private theorem finite_mixed_quotient {S : AddSubmonoid ℕ} {n x T V : ℕ}
    (hn : n ∉ S) (hclass : 420 ∣ n) (hx : x ∈ S) (hx₀ : 0 < x) (hVT : V ≤ T)
    (hbudget : 4 * T + 2 * V + 1 ≤ n + x)
    (hstrict : 14 * x < 25 * (2 * (rowResidues S x T).card + (rowResidues S x V).card)) :
    ∃ e, MixedQuotient S n x e T V := by
  classical
  have : NeZero x := ⟨hx₀.ne'⟩
  let cutoffs : Fin 6 → ℕ := ![T, T, V, T, T, V]
  let words : Fin 6 → Finset (ZMod x) := fun i => rowResidues S x (cutoffs i)
  have hnonempty (i : Fin 6) : (words i).Nonempty := ⟨0, zero_mem_rowResidues S x (cutoffs i)⟩
  have hmiss : (n : ZMod x) ∉ sumFinset words := by
    apply wordOmission S n x 6 cutoffs hn hx hx₀
    simp [cutoffs, Fin.sum_univ_six]
    omega
  obtain ⟨e, he, he₀, hpre, hap, -, -, hcard⟩ := kneserZModQuotient x 6 words (by decide) hnonempty
  have : NeZero e := ⟨he₀.ne'⟩
  let cast : ZMod x → ZMod e := ZMod.cast
  let X := (rowResidues S x T).image cast
  let Y := (rowResidues S x V).image cast
  have hwords : (fun i => (words i).image cast) = ![X, X, Y, X, X, Y] := by
    funext i
    fin_cases i <;> rfl
  have hsum : sumFinset (fun i => (words i).image cast) = (X + X + Y) + (X + X + Y) := by
    rw [hwords]
    change 0 + X + X + Y + X + X + Y = _
    simp only [zero_add, add_assoc]
  change ∀ r : ZMod x, r ∈ sumFinset words ↔ cast r ∈ sumFinset (fun i => (words i).image cast)
    at hpre
  change Aperiodic (sumFinset (fun i => (words i).image cast)) at hap
  rw [hsum] at hpre hap
  have hmiss' : (n : ZMod e) ∉ (X + X + Y) + (X + X + Y) := by
    intro h
    apply hmiss
    rw [hpre]
    change ((n : ZMod x).cast : ZMod e) ∈ _
    rwa [ZMod.cast_natCast he n]
  have hX₀ : (0 : ZMod e) ∈ X :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x T, ZMod.cast_zero⟩
  have hY₀ : (0 : ZMod e) ∈ Y :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x V, ZMod.cast_zero⟩
  have hYX : Y ⊆ X := Finset.image_subset_image (rowResidues_mono S x hVT)
  have hH₀ : (0 : ZMod e) ∈ X + X + Y :=
    Finset.mem_add.mpr ⟨0, Finset.mem_add.mpr ⟨0, hX₀, 0, hX₀, add_zero 0⟩, 0, hY₀, add_zero 0⟩
  have hD : ¬ e ∣ 420 := by
    intro hd
    apply hmiss'
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)]
    exact Finset.mem_add.mpr ⟨0, hH₀, 0, hH₀, add_zero 0⟩
  have hXc : (rowResidues S x T).card * e ≤ X.card * x := hcard 0
  have hYc : (rowResidues S x V).card * e ≤ Y.card * x := hcard 2
  have hviol : 14 * e < 25 * (2 * X.card + Y.card) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hstrict he₀
    have h2 : (14 * e) * x < (25 * (2 * X.card + Y.card)) * x := calc
      (14 * e) * x = 14 * x * e := by ring
      _ < 25 * (2 * (rowResidues S x T).card + (rowResidues S x V).card) * e := h1
      _ = 50 * ((rowResidues S x T).card * e) + 25 * ((rowResidues S x V).card * e) := by ring
      _ ≤ 50 * (X.card * x) + 25 * (Y.card * x) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hXc) (Nat.mul_le_mul_left _ hYc)
      _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right h2
  have hkneser : 2 * X.card + Y.card ≤ (X + X + Y).card + 2 := by
    have h := sum_card_le_of_aperiodic (k := 3) (by decide) ![X, X, Y]
      (fun i => by fin_cases i <;> exact ⟨0, by assumption⟩)
      (show Aperiodic (0 + X + X + Y) by simpa only [zero_add] using Aperiodic.of_add hap)
    rw [Fin.sum_univ_three] at h
    change X.card + X.card + Y.card ≤ (0 + X + X + Y).card + (3 - 1) at h
    rw [zero_add] at h
    omega
  have hhalf := halfWordZMod e n (X + X + Y) hmiss'
  have hn₂ : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hclass)
  have hf : 2 * (2 * X.card + Y.card - 2) + (if e % 2 = 0 then 2 else 1) ≤ e := by
    split_ifs with hmod
    · have h2 := hhalf.2 (Nat.even_iff.mpr hmod) hn₂
      omega
    · have h1 := hhalf.1 (Nat.odd_iff.mpr (by omega))
      omega
  have hk : 1 ≤ Y.card := Finset.card_pos.mpr ⟨0, hY₀⟩
  exact ⟨e, he₀, he, hmiss', mixed_rank he₀ hD hk (Finset.card_le_card hYX) hviol hf, hYc⟩

private theorem trim_mixed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x : ℕ → ℕ} {a t u : ℝ} (hP : StandingProfile U S P a) (hx : IsActualPeriod U S x a)
    (hu : 0 ≤ u) (hut : u ≤ t) (hbudget : 4 * t + 2 * u ≤ 1 + a)
    (hviol : 14 / 25 * a < 2 * windowMass P a t + windowMass P a u) :
    ∃ T V : ℕ → ℕ, Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U
        (𝓝 (windowMass P a t)) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (V n)).card : ℝ) / n) U
        (𝓝 (windowMass P a u)) ∧
      ∀ᶠ n in U, V n ≤ T n ∧ 4 * T n + 2 * V n + 1 ≤ n + x n ∧
        14 * x n < 25 * (2 * (rowResidues (S n) (x n) (T n)).card +
          (rowResidues (S n) (x n) (V n)).card) := by
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let samples : Fin 6 → ℝ := ![t, t, u, t, t, u]
  have hnonneg (i : Fin 6) : 0 ≤ samples i := by
    fin_cases i <;> first | exact hu | exact hu.trans hut
  have hsum : (∑ i, samples i) ≤ 1 + a := by
    simp only [samples, Fin.sum_univ_six]
    simp
    linarith only [hbudget]
  obtain ⟨W, -, hlim, hb, horder, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 6 samples
    hP.toIsProfile hx hone (by linarith only [hx.pos]) hnonneg hsum
  have hW (n : ℕ) (i j : Fin 6) (hij : samples i = samples j) : W i n = W j n :=
    le_antisymm (horder i j hij.le n) (horder j i hij.ge n)
  refine ⟨W 0, W 2, hlim 0, hmass 0, hmass 2, ?_⟩
  have hmass' := (((hmass 0).const_mul (2 : ℝ)).add (hmass 2)).sub
    (hx.tendsto.const_mul (14 / 25 : ℝ))
  have hbig := hmass'.eventually (lt_mem_nhds (sub_pos.mpr hviol))
  filter_upwards [hb, hbig, hP.le_atTop (eventually_gt_atTop 0)] with n hn hgt hn₀
  refine ⟨horder 2 0 hut n, ?_, ?_⟩
  · rw [Fin.sum_univ_six, hW n 1 0 rfl, hW n 3 0 rfl, hW n 4 0 rfl, hW n 5 2 rfl] at hn
    omega
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h := sub_pos.mp hgt
    have h' : (14 * (x n : ℝ)) / n < (25 * (2 * ((rowResidues (S n) (x n) (W 0 n)).card : ℝ) +
        (rowResidues (S n) (x n) (W 2 n)).card)) / n := by
      rw [mul_div_assoc, mul_div_assoc, add_div, mul_div_assoc]
      linarith only [h]
    rw [div_lt_div_iff_of_pos_right hn'] at h'
    exact_mod_cast h'

private theorem rank_order_le : mixedRanks.all (fun r => decide (r.1 ≤ 23)) = true := by
  decide +kernel

/-- A limiting mixed violation realizes one fixed quotient, actual target and input supports. -/
private theorem exists_mixed_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x : ℕ → ℕ} {a t u : ℝ} (hP : StandingProfile U S P a) (hx : IsActualPeriod U S x a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < x n) (hu : 0 ≤ u) (hut : u ≤ t)
    (hbudget : 4 * t + 2 * u ≤ 1 + a)
    (hviol : 14 / 25 * a < 2 * windowMass P a t + windowMass P a u) :
    ∃ (e : ℕ) (T : ℕ → ℕ) (b : ZMod e) (X Y : Finset (ZMod e)),
      0 < e ∧ (e, X.card, Y.card) ∈ mixedRanks ∧ (0 : ZMod e) ∈ Y ∧ Y ⊆ X ∧
      b ∉ (X + X + Y) + (X + X + Y) ∧ (e : ℝ) * windowMass P a u ≤ Y.card * a ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U
        (𝓝 (windowMass P a t)) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < x n ∧ e ∣ x n ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = X := by
  obtain ⟨T, V, hlim, hmass, hmassV, hev⟩ := trim_mixed hP hx hu hut hbudget hviol
  let good (n e : ℕ) := MixedQuotient (S n) n (x n) e (T n) (V n)
  have hgood' : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hx.mem, hev] with n hc hn hxmem hv
    exact finite_mixed_quotient hn hc.1 hxmem hc.2 hv.1 hv.2.1 hv.2.2
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hgood'] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hstop : ∀ᶠ n in U, eₙ n ≤ 23 := hgood.mono fun _ h => by
    obtain ⟨_, _, _, hr, _⟩ := h
    exact of_decide_eq_true (List.all_eq_true.mp rank_order_le _ hr)
  obtain ⟨e, _, hconst⟩ := boundedEventuallyConst U eₙ 23 hstop
  have hfixed : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, hgood] with n hn hg
    simpa only [hn] using hg
  have he : 0 < e := hfixed.exists.choose_spec.1
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨X, hX⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨Y, hY⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (V n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨n, hXn, hYn, hbn, hvn, hact⟩ := (hX.and (hY.and (hb.and (hev.and hfixed)))).exists
  obtain ⟨_, _, hmm, hr, _⟩ := hact
  change (n : ZMod e) ∉ _ at hmm
  rw [hXn, hYn, hbn] at hmm
  rw [hXn, hYn] at hr
  have hY₀ : (0 : ZMod e) ∈ Y := hYn ▸
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hYX : Y ⊆ X := hXn ▸ hYn ▸ Finset.image_subset_image (rowResidues_mono _ _ hvn.1)
  have hcount : (e : ℝ) * windowMass P a u ≤ Y.card * a := by
    refine le_of_tendsto_of_tendsto (hmassV.const_mul (e : ℝ)) (hx.tendsto.const_mul (Y.card : ℝ))
      ?_
    filter_upwards [hfixed, hY, hP.le_atTop (eventually_gt_atTop 0)] with n hn hYn hn₀
    obtain ⟨_, _, _, _, hc⟩ := hn
    change (rowResidues (S n) (x n) (V n)).card * e ≤
      ((rowResidues (S n) (x n) (V n)).image (ZMod.cast : ZMod (x n) → ZMod e)).card * x n at hc
    rw [hYn] at hc
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hn', mul_comm (e : ℝ)]
    exact_mod_cast hc
  refine ⟨e, T, b, X, Y, he, hr, hY₀, hYX, hmm, hcount, hlim, hmass, ?_⟩
  filter_upwards [hb, hclass, hfixed, hX] with n hbn hcl hact hXn
  exact ⟨hbn, hcl.2, hact.2.1, hXn⟩

private theorem profileTail_add_input {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {d : ℕ} {Q : Finset (ZMod d)} {r q : ZMod d} {H t c : ℝ}
    (hQ : ∀ᶠ n : ℕ in U, d ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod d) = Q)
    (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (ht : t ≤ c) (hH : 0 ≤ H)
    (hq : q ∈ Q) (hr : ProfileTail U S (1 : ZMod d) r H) :
    ProfileTail U S (1 : ZMod d) (r + q) (H + c) := by
  classical
  intro ε hε
  have he : 0 < ε / 2 := by linarith
  have hc : t < c + ε / 2 := by linarith
  filter_upwards [hr (ε / 2) he, hQ, hT.eventually (gt_mem_nhds hc),
    hl (eventually_gt_atTop 0)] with n htail hQn hTn hn z hz hz'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqm : q ∈ (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod d) :=
    hQn.2 ▸ hq
  obtain ⟨q', hq', hqeq⟩ := Finset.mem_image.mp hqm
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq'
  obtain ⟨hwT, hwS⟩ := Finset.mem_filter.mp hw
  have hwT' : (w : ℝ) ≤ T n := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hwT))
  have hwq : (w : ZMod d) = q := by rwa [ZMod.cast_natCast hQn.1 w] at hqeq
  have hwlim := hwT'.trans_lt ((div_lt_iff₀ hn').mp hTn)
  have hnonneg : 0 ≤ (H + ε / 2) * (n : ℝ) :=
    mul_nonneg (by linarith only [hH, hε]) hn'.le
  have hwle' : (w : ℝ) ≤ z := by nlinarith only [hwlim, hz', hnonneg]
  have hwle : w ≤ z := by exact_mod_cast hwle'
  have hrest : z - w ∈ S n := by
    apply htail
    · rw [one_mul, Nat.cast_sub hwle, hwq]
      simpa only [one_mul, add_sub_cancel_right] using congrArg (· - q) hz
    · rw [Nat.cast_sub hwle]
      nlinarith only [hwlim, hz']
  simpa [Nat.sub_add_cancel hwle] using (S n).add_mem hrest hwS

/-- The tails of `2X` and `3X`: the weighted holes of a violation stay below one fiber, so every
pair of `X`-labels fills its sum label from `2t`, and one more `X`-label adds `t`. -/
private theorem mixed_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x T : ℕ → ℕ}
    {a t zt zu : ℝ} {e k : ℕ} {X : Finset (ZMod e)} (he : 0 < e) (hx : IsActualPeriod U S x a)
    (hl : (U : Filter ℕ) ≤ atTop) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 zt))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = X)
    (hrank : 2 * (X.card : ℝ) + k - 1 ≤ 14 / 25 * e) (hviol : 14 / 25 * a < 2 * zt + zu)
    (hzu : (e : ℝ) * zu ≤ k * a) (ht : 0 ≤ t) {h : ℕ} (hh : h = 2 ∨ h = 3) {r : ZMod e}
    (hr : r ∈ sumFinset (fun _ : Fin h => X)) :
    ProfileTail U S (1 : ZMod e) r (h * t) := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  let rate : ℝ := 14 / 25 - k / e
  have hrate : rate * e = 14 / 25 * e - k := by
    dsimp [rate]
    field_simp
  have hrank' : (X.card : ℝ) + X.card - 1 ≤ rate * e := by
    rw [hrate]
    linarith only [hrank]
  have hka : (k : ℝ) / e * a = k * a / e := by ring
  have hzu' : zu ≤ k / e * a := by
    rw [hka, le_div_iff₀ heR, mul_comm]
    exact hzu
  have hviol' : rate * a < zt + zt := by
    dsimp [rate]
    linarith only [hviol, hzu']
  have hpair (r : ZMod e) (hr : r ∈ sumFinset (fun _ : Fin 2 => X)) :
      ProfileTail U S (1 : ZMod e) r (2 * t) := by
    have hr' : r ∈ sumFinset (fun _ : Fin 1 => X + X) := by
      change r ∈ 0 + X + X at hr
      change r ∈ 0 + (X + X)
      rwa [← add_assoc]
    have htail := (repeated_core_profile_tails he hx hl hT hT hz hz
      (hQ.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2, hn.2.2⟩) hrank' hviol' one_pos hr').1
    exact htail.transport (by norm_num; linarith only) fun _ hz => hz
  rcases hh with rfl | rfl
  · exact_mod_cast hpair r hr
  · change r ∈ sumFinset (fun _ : Fin 2 => X) + X at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hr
    have htail := profileTail_add_input (hQ.mono fun _ hn => ⟨hn.2.1, hn.2.2⟩) hl hT le_rfl
      (by linarith only [ht]) hq (hpair p hp)
    exact htail.transport (by push_cast; linarith only) fun _ hz => hz

private theorem mixedGate_height (e b h : ℕ) :
    height (mixedGate e b) h = NQ.nsmul h (NQ.ofFrac 3323 18400) := by
  have htest : ¬ NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 (NQ.ofNat 0)) (NQ.ofNat 2))) = true := by
    rw [NQ.le_iff, NQ.val_nsmul, NQ.val_tsub, NQ.val_nsmul, NQ.val_ofNat, NQ.val_ofNat,
      NQ.val_ofNat]
    norm_num
  unfold height
  dsimp only [mixedGate]
  rw [ite_eq_right htest]

/-- A checked width total at each order closes the same mixed sixfold gate. -/
theorem mixedSixGate_of_widths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {total : ℕ → NQ}
    (hscores : mixedCases.all (fun c =>
      supportScoreOK { mixedGate c.1 c.2.1 with total := total c.1 } c.2.2.1 c.2.2.2) = true)
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 33 / 800 ≤ a) (hex : ∀ e : ℕ, 0 < e → ((total e).val : ℝ) < e * P (7 / 23))
    {t u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (ht : t ≤ 7 / 23 - 3 * (33 / 800)) (hbudget : 4 * t + 2 * u ≤ 1 + a) :
    2 * windowMass P a t + windowMass P a u ≤ 14 / 25 * a := by
  by_contra! hviol
  have ha₀ : 0 < a := by linarith only [ha]
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha₀
  obtain ⟨e, T, b, X, Y, he, hrank, hY₀, hYX, hmiss, hzu, hT, hz, hQ⟩ :=
    exists_mixed_profile hP hx hclass hu hut hbudget hviol
  have : NeZero e := ⟨he.ne'⟩
  -- The tails of `2X` and `3X`.
  have hk : 1 ≤ Y.card := Finset.card_pos.mpr ⟨0, hY₀⟩
  have hrankR : 2 * (X.card : ℝ) + Y.card - 1 ≤ 14 / 25 * e := by
    have h := mixed_rank_excess hrank
    have h' : ((25 * (2 * X.card + Y.card - 1) : ℕ) : ℝ) ≤ ((14 * e : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * X.card + Y.card)] at h'
    linarith only [h']
  have htails (h : ℕ) (hh : h = 2 ∨ h = 3) (r : ZMod e)
      (hr : r ∈ sumFinset (fun _ : Fin h => X)) : ProfileTail U S (1 : ZMod e) r (h * t) :=
    mixed_tails he hx hP.le_atTop hT hz (hQ.mono fun _ hn => hn.2) hrankR hviol hzu
      (hu.trans hut) hh hr
  -- Normalize the target.
  have hH₀ : (0 : ZMod e) ∈ X + X + Y :=
    Finset.mem_add.mpr ⟨0, Finset.mem_add.mpr ⟨0, hYX hY₀, 0, hYX hY₀, add_zero 0⟩, 0, hY₀,
      add_zero 0⟩
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hmiss (Finset.mem_add.mpr ⟨0, hH₀, 0, hH₀, add_zero 0⟩)
  have hdvd : Nat.gcd e 420 ∣ b.val := by
    obtain ⟨n, hn, hcl⟩ := (hQ.and hclass).exists
    rw [← hn.1, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left e 420)).mpr ((Nat.gcd_dvd_right e 420).trans hcl.1)
  obtain ⟨v, b', hv, hb'mem, hvb⟩ := exists_normalizer hrank b hb₀ hdvd
  obtain ⟨hb'pos, hb'lt⟩ := mixed_target_bounds hrank hb'mem
  let f : ZMod e →+ ZMod e := AddMonoidHom.mulLeft (v : ZMod e)
  have hinj : Function.Injective f := fun y z h => hv.mul_left_cancel h
  have hmiss' : (b' : ZMod e) ∉ (X.image f + X.image f + Y.image f) +
      (X.image f + X.image f + Y.image f) := by
    simp only [← Finset.image_add]
    intro hm
    obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp hm
    have hwb : w = b := hinj (hfw.trans hvb.symm)
    exact hmiss (hwb ▸ hw)
  have hsearch : mixedSearch e b' X.card Y.card (casesAt mixedCases e b') = true :=
    List.all_eq_true.mp (List.all_eq_true.mp mixedSearch_ok _ hrank) b' hb'mem
  obtain ⟨c, hc, hcX⟩ := mixed_listed hsearch hb'lt (Finset.card_image_of_injective _ hinj)
    (Finset.card_image_of_injective _ hinj) (Finset.mem_image.mpr ⟨0, hY₀, map_zero f⟩)
    (Finset.image_subset_image hYX) hmiss'
  obtain ⟨case, hcase, hcs⟩ := List.mem_map.mp hc
  obtain ⟨hcase, hsel⟩ := List.mem_filter.mp hcase
  simp only [Bool.and_eq_true, beq_iff_eq] at hsel
  have hscore := List.all_eq_true.mp hscores case hcase
  rw [hsel.1, hsel.2, hcs] at hscore
  -- Count the widths at `7/23`.
  let g : Gate := { mixedGate e b' with total := total e }
  have hlift (i : ℕ) (hi : i ∈ c) : ∃ y ∈ X, (v : ZMod e) * y = i := by
    have hi' : (i : ZMod e) ∈ X.image f := hcX ▸ Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩
    obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp hi'
    exact ⟨y, hy, hfy⟩
  have hrows (h : ℕ) (hh : 2 ≤ h) (hh' : h ≤ g.tailLimit) (i : ℕ)
      (hi : i ∈ power g.order c h) :
      ProfileTail U S (v : ZMod g.order) (i : ZMod g.order) (height g h).val := by
    obtain ⟨y, hy, hy'⟩ := power_list_lifts hlift h i hi
    have hh3 : h = 2 ∨ h = 3 := by
      change h ≤ 3 at hh'
      omega
    refine (htails h hh3 y hy).transport ?_ fun z hz => ?_
    · change (h : ℝ) * t ≤ (height (mixedGate e b') h).val
      rw [mixedGate_height, NQ.val_nsmul, NQ.val_ofFrac _ (by norm_num)]
      push_cast
      have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      nlinarith only [mul_le_mul_of_nonneg_left ht hh0]
    · rw [one_mul]
      exact hv.mul_left_cancel (hz.trans hy'.symm)
  have hC : (0 : ℝ) ≤ g.cutoff.val := by exact_mod_cast NQ.val_nonneg _
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hC he hv
  have htarget : ∀ᶠ n : ℕ in U, (v : ZMod g.order) * (n : ZMod g.order) = g.target :=
    hQ.mono fun n hn => by
      change (v : ZMod e) * (n : ZMod e) = b'
      rw [hn.1, hvb]
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows g c w := pure_widthRows_of_tails D hP hv
    (by norm_num [g, mixedGate, NQ.val_ofFrac]; linarith only [ha])
    (by norm_num [g, mixedGate, NQ.val_ofFrac]) hb'pos hb'lt htarget hrows
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr he
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ((List.range e).map w).sum = (e : ℝ) * P g.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  have hbound := supportScore_sound hscore hw
  change ((List.range e).map w).sum ≤ _ at hbound
  rw [hsum] at hbound
  have hle : (e : ℝ) * P (7 / 23) ≤ (total e).val := by
    simpa [g, mixedGate, NQ.val_ofFrac] using hbound
  exact (hex e he).not_ge hle

/-- **The mixed sixfold gate on the 420 class.** On multiples of `420`, at scales `a ≥ 33/800`,
if `P(7/23) > 3/55`, two windows through `t` and one through `u` with `0 ≤ u ≤ t`,
`t ≤ 7/23 - 3 · 33/800` and `4t + 2u ≤ 1 + a` have `2 z(t) + z(u) ≤ 14a/25`. -/
theorem mixedSixGate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 33 / 800 ≤ a) (hex : 3 / 55 < P (7 / 23)) {t u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (ht : t ≤ 7 / 23 - 3 * (33 / 800)) (hbudget : 4 * t + 2 * u ≤ 1 + a) :
    2 * windowMass P a t + windowMass P a u ≤ 14 / 25 * a := by
  refine mixedSixGate_of_widths (total := fun e => NQ.ofFrac (3 * e) 55) mixedScores_ok
    hP hclass ha (fun e he => ?_) hu hut ht hbudget
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  norm_num [NQ.val_ofFrac, Nat.cast_mul]
  nlinarith only [mul_lt_mul_of_pos_left hex heR]

end Erdos361.T5b
