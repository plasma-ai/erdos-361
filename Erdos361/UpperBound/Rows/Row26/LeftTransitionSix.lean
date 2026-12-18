module

public import Erdos361.UpperBound.Rows.Row26.LeftHighSix
import Erdos361.Certificates.A15Powers.SixCoverage
import Erdos361.Certificates.A15Powers.Sound
import Erdos361.Certificates.Row26Left.TransitionSix
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Row 26: sixfold windows in the upper transition

A window of mass greater than `167a/1000` fixes one of the rounded sixfold ranks. Fifth and
sixth tails with the most deficient label removed suffice away from the small exceptions.
Order 23 uses a full sixth tail. Order 9 cannot omit the target, order 17 has a full eighth tail,
and order 16 uses the checked rank-three support widths.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row26

open Shared A1 A15 T6 Certificates Certificates.A15Powers Certificates.Row26Left

private theorem transitionSixteen_height {h : ℕ} (hl : 2 ≤ h) (hr : h ≤ 6) :
    ((height transitionSixteen h).val : ℝ) =
      if h < 4 then (h : ℝ) * (1 + 8 / 125) / 6
      else (h : ℝ) * (1 + 623 / 10000) / 6 - ((h / 2 : ℕ) : ℝ) * (168 / 125) * (623 / 10000) := by
  have hq : (height transitionSixteen h).val =
      if h < 4 then (h : ℚ) * (1 + 8 / 125) / 6
      else (h : ℚ) * (1 + 623 / 10000) / 6 - ((h / 2 : ℕ) : ℚ) * (168 / 125) * (623 / 10000) := by
    interval_cases h <;> decide +kernel
  have hq' := congrArg (Rat.cast : ℚ → ℝ) hq
  by_cases hshort : h < 4
  · simp only [ite_eq_left hshort] at hq' ⊢
    push_cast at hq'
    exact hq'
  · simp only [ite_eq_right hshort] at hq' ⊢
    push_cast at hq'
    exact hq'

private theorem transitionSixteen_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z : ℝ} {B : Finset (ZMod 16)} (hx : IsActualPeriod U S x a)
    (hl : (U : Filter ℕ) ≤ atTop) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hB : ∀ᶠ n in U, 0 < x n ∧ 16 ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod 16) = B)
    (hj : B.card = 3) (ha : 623 / 10000 ≤ a) (ha' : a ≤ 8 / 125)
    (hbudget : 6 * t ≤ 1 + a) (hviol : 167 / 1000 * a < z)
    {h : ℕ} (hh : 2 ≤ h) (hh' : h ≤ 6) {q : ZMod 16} (hq : q ∈ sumFinset (fun _ : Fin h => B)) :
    ProfileTail U S 1 q (height transitionSixteen h).val := by
  have hcard : (B.card : ℝ) = 3 := by exact_mod_cast hj
  have hpair : (334 / 1000 : ℝ) * a < z + z := by linarith
  have hrank : 2 * (B.card : ℝ) - 1 ≤ (334 / 1000) * 16 := by norm_num [hcard]
  by_cases hshort : h < 4
  · have htail := pure_profile_tail (by decide : 0 < 16) hh hx hl hT hz hB hrank hpair
      (cap := (1 + a) / 6) (saving := 0) (by linarith) (by linarith) (Or.inl rfl) hq
    refine ProfileTail.transport htail ?_ fun _ hq => hq
    rw [transitionSixteen_height hh hh', ite_eq_left hshort]
    have hm := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α := ℝ) h)
    linarith
  · have hk : (2 : ℝ) ≤ ((h / 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ h / 2 by omega)
    have hfit : 1 ≤ 2 * ((h / 2 : ℕ) : ℝ) * (1 - (2 * (B.card : ℝ) - (334 / 1000 : ℝ) * 16)) := by
      rw [hcard]
      linarith
    have hsaving : (168 / 125 : ℝ) = 2 - (2 * (B.card : ℝ) - (334 / 1000 : ℝ) * 16) := by
      norm_num [hcard]
    have htail := pure_profile_tail (by decide : 0 < 16) hh hx hl hT hz hB hrank hpair
      (cap := (1 + a) / 6) (saving := 168 / 125) (by linarith) (by linarith)
      (Or.inr ⟨hsaving, hfit⟩) hq
    refine ProfileTail.transport htail ?_ fun _ hq => hq
    rw [transitionSixteen_height hh hh', ite_eq_right hshort]
    have hhr : (h : ℝ) ≤ 6 := by exact_mod_cast hh'
    have hcoeff : (h : ℝ) / 6 - ((h / 2 : ℕ) : ℝ) * (168 / 125) ≤ 0 := by linarith
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hcoeff (sub_nonneg.mpr ha)]

private theorem transitionSixteen_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {T : ℕ → ℕ} {b : ZMod 16} {B : Finset (ZMod 16)}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (hx : IsActualPeriod U S (fun n => leastPositive (S n)) a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 16) = b)
    (hB : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ 16 ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 16) = B)
    (hj : B.card = 3) (hB₀ : 0 ∈ B) (hmiss : b ∉ 6 • B)
    (ha : 623 / 10000 ≤ a) (ha' : a ≤ 8 / 125) (hbudget : 6 * t ≤ 1 + a)
    (hviol : 167 / 1000 * a < windowMass P a t) :
    P (7 / 23) ≤ 3 / 55 := by
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hmiss (by simpa only [nsmul_zero] using (Finset.nsmul_mem_nsmul (n := 6) hB₀))
  have hbpos := Nat.pos_of_ne_zero (show b.val ≠ 0 from fun h => hb₀ (by
    rw [← ZMod.natCast_zmod_val b, h, Nat.cast_zero]))
  have hdiv : b.val % 4 = 0 := by
    obtain ⟨n, hbn, hn⟩ := (hb.and hclass).exists
    rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16)]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 4 ∣ 4620).trans hn)
  obtain ⟨u, hu, hc⟩ := six_sixteen_normalize ⟨b.val, b.val_lt⟩ hbpos hdiv
  have hv := (ZMod.isUnit_iff_coprime u.val 16).mpr hu
  obtain ⟨xs, hlen, hxs, hbound, hlabels⟩ := power_support_list hv hB₀
  have hnot {c : ℕ} (hmod : (u.val * b.val) % 16 = c) {l : List ℕ} (hsub : l ⊆ 0 :: xs) :
      c ∉ power 16 l 6 := by
    intro h
    have hbc : (u.val : ZMod 16) * b = (c : ZMod 16) := by
      rw [← ZMod.natCast_zmod_val b, ← Nat.cast_mul]
      exact (ZMod.natCast_mod (u.val * b.val) 16).symm.trans (congrArg (Nat.cast : ℕ → ZMod 16) hmod)
    obtain ⟨v, hv', hvc⟩ := power_list_lifts (fun r hr => hlabels r (hsub hr)) 6 c h
    rw [sumFinset_const] at hv'
    exact hmiss ((hv.mul_left_cancel (hvc.trans hbc.symm)) ▸ hv')
  rcases hc with h₄ | h₈
  · exact (hnot h₄ (fun _ h => h) (six_sixteen_hits_four (by omega) hxs hbound)).elim
  obtain ⟨s, r, rfl⟩ := List.length_eq_two.mp (show xs.length = 2 by omega)
  have hrs : r < s := (List.pairwise_cons.mp hxs).1 r (by simp)
  have hr := (hbound r (by simp)).1
  have hs := (hbound s (by simp)).2
  have hsub : ([0, r, s] : List ℕ) ⊆ [0, s, r] := by
    intro j hj
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_comm, or_left_comm] using hj
  have hcore : coreOK transitionSixteen r s = true :=
    sixAnchor_core ⟨r, hrs.trans hs⟩ ⟨s, hs⟩ hr hrs (hnot h₈ hsub)
  have htarget : ∀ᶠ n : ℕ in U, (u.val : ZMod 16) * (n : ZMod 16) = 8 := by
    filter_upwards [hb] with n hn
    rw [hn, ← ZMod.natCast_zmod_val b, ← Nat.cast_mul, ← ZMod.natCast_mod, h₈]
    norm_num
  have ht (h : ℕ) (hh : 2 ≤ h) (hh' : h ≤ 6) (j : ℕ) (hj' : j ∈ power 16 [0, r, s] h) :
      ProfileTail U S (u.val : ZMod 16) (j : ZMod 16) (height transitionSixteen h).val := by
    obtain ⟨q, hq, hqj⟩ := power_list_lifts (fun i hi => hlabels i (hsub hi)) h j hj'
    exact (transitionSixteen_tails hx hP.le_atTop hT hz hB hj ha ha' hbudget hviol hh hh' hq).transport
      le_rfl (fun x hx => by rw [one_mul]; apply hv.mul_left_cancel; rwa [hqj])
  have hcut : (0 : ℝ) ≤ transitionSixteen.cutoff.val := by
    exact_mod_cast NQ.val_nonneg transitionSixteen.cutoff
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hcut (by decide : 0 < 16) hv
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows transitionSixteen [0, r, s] w :=
    pure_widthRows_of_tails D hP hv (by simpa [transitionSixteen, NQ.val_ofFrac] using ha)
      (by norm_num [transitionSixteen, six, NQ.val_ofFrac]) (by decide) (by decide) htarget ht
  have hsubrange : insert 0 E ⊆ Finset.range 16 := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_range.mpr (by decide)
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hj)).2
  have hsum : ((List.range 16).map w).sum = 16 * P transitionSixteen.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ j ∈ insert 0 E, w j := (Finset.sum_subset hsubrange fun j _ hj =>
        ite_eq_right (fun h => hj (Finset.mem_insert.mpr h))).symm
      _ = ∑ j ∈ insert 0 E, D.mass j := Finset.sum_congr rfl fun j hj =>
        ite_eq_left (Finset.mem_insert.mp hj)
      _ = _ := D.total.symm
  have h := certificateOK_sound transitionSixteen_ok hr hrs hs hcore hw
  change ((List.range 16).map w).sum ≤ (transitionSixteen.total.val : ℝ) at h
  rw [hsum] at h
  norm_num [transitionSixteen, six, NQ.val_ofFrac] at h
  linarith

/-- The regular sixfold ranks are paid for by two reflected tails. -/
private theorem transitionSix_layers {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} {T : ℕ → ℕ} {e : ℕ} [NeZero e] {b w : ZMod e} {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (ha : 623 / 10000 ≤ a) (hbudget : 6 * t ≤ 1 + a)
    (hviol : 167 / 1000 * a < windowMass P a t)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hB : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧ e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = B ∧
        ∀ r ∈ B, windowHoles (S n) (leastPositive (S n)) e (T n) r ≤
          windowHoles (S n) (leastPositive (S n)) e (T n) w)
    (hw : w ∈ B) (hgrow : ∀ k ≤ 6, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1))
    (hδ₀ : 0 ≤ transitionDeficit e B.card) (hδ₁ : transitionDeficit e B.card ≤ 1 / 2)
    (h23 : e = 23 → B.card = 4)
    (hcert : transitionSixScore e B.card ≤ (e : ℚ) * (3 / 55)) :
    P (7 / 23) ≤ 3 / 55 := by
  let g5 : ℝ := (transitionTopFive e B.card : ℚ)
  let g6 : ℝ := (transitionTopSix e B.card : ℚ)
  let δ : ℝ := (transitionDeficit e B.card : ℚ)
  let D : ℝ := (B.card : ℝ) * a - e * windowMass P a t
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hdval : δ = (B.card : ℝ) - 167 / 1000 * e := by
    dsimp [δ, transitionDeficit]
    push_cast
    ring
  have hδ₀' : 0 ≤ δ := by dsimp [δ]; exact_mod_cast hδ₀
  have hδ₁' : δ ≤ 1 / 2 := by
    simpa only [δ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hδ₁
  have hs : D < δ * a := by
    have h := mul_lt_mul_of_pos_left hviol he'
    dsimp [D]
    rw [hdval]
    nlinarith only [h]
  have ha₀ : 0 < a := by linarith
  have hhalf : 2 * D < a := by
    have h := mul_le_mul_of_nonneg_right hδ₁' ha₀.le
    linarith
  have h55 : g5 = min (7 / 23) (1 - (5 * ((1 + 623 / 10000) / 6 - 623 / 10000) +
      4 * δ * (623 / 10000))) := by
    simp only [g5, transitionTopFive, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_div, Rat.cast_one, δ]
  have h66 : g6 = min g5 (1 - (6 * ((1 + 623 / 10000) / 6 - 623 / 10000) +
      (if e = 23 then 6 else 5) * δ * (623 / 10000))) := by
    by_cases h : e = 23 <;>
      simp [g6, g5, transitionTopSix, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, h, δ]
  have hg5 : g5 ≤ (7 / 23 : ℝ) := by rw [h55]; exact min_le_left _ _
  have hg6 : g6 ≤ g5 := by rw [h66]; exact min_le_left _ _
  have hg5lo : (623 / 10000 : ℝ) ≤ g5 := by rw [h55]; exact le_min (by norm_num) (by linarith)
  have hg6lo : (623 / 10000 : ℝ) ≤ g6 := by
    rw [h66]
    refine le_min hg5lo ?_
    split <;> linarith
  have hf5 : 5 * (t - a) + 4 * D < 1 - g5 := by
    have hcap : g5 ≤ 1 - (5 * ((1 + 623 / 10000) / 6 - 623 / 10000) +
        4 * δ * (623 / 10000)) := by
      rw [h55]
      exact min_le_right _ _
    have hslope : (5 : ℝ) / 6 - 5 + 4 * δ ≤ 0 := by linarith
    nlinarith only [hs, hbudget, hcap, mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr ha)]
  have hf6 : 6 * (t - a) + (if e = 23 then 6 else 5) * D < 1 - g6 := by
    have hcap : g6 ≤ 1 - (6 * ((1 + 623 / 10000) / 6 - 623 / 10000) +
        (if e = 23 then 6 else 5) * δ * (623 / 10000)) := by
      rw [h66]
      exact min_le_right _ _
    by_cases h : e = 23
    · simp only [h, ite_true] at hcap ⊢
      have hslope : (6 : ℝ) / 6 - 6 + 6 * δ ≤ 0 := by linarith
      nlinarith only [hs, hbudget, hcap, mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr ha)]
    · simp only [h, ite_false] at hcap ⊢
      have hslope : (6 : ℝ) / 6 - 6 + 5 * δ ≤ 0 := by linarith
      nlinarith only [hs, hbudget, hcap, mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr ha)]
  have hw5 : 5 • w ∈ 5 • B := Finset.nsmul_mem_nsmul hw
  have hw6 : 6 • w ∈ 6 • B := Finset.nsmul_mem_nsmul hw
  have h5 := hgrow 5 (by decide) (by decide)
  have h6 := hgrow 6 (by decide) (by decide)
  have hl5 := layer_le_of_tail (k := 5 * (B.card - 1)) (l := g6) (m := g5) hP hb
    (worst_tail he hP.le_atTop hw hT hP.scale hz hB hhalf (h := 5) (by decide)
      (by change 5 * (t - a) + (5 - 1 : ℝ) * D < _; linarith))
    (by linarith) hg6 (by linarith) (by rw [Finset.card_erase_of_mem hw5]; omega)
  have hl6 : (P g6 - P (623 / 10000)) * e ≤
      ((e - transitionSixExcluded e B.card : ℕ) : ℝ) * (g6 - 623 / 10000) := by
    by_cases he23 : e = 23
    · have hd : δ = (159 / 1000 : ℝ) := by rw [hdval, h23 he23, he23]; norm_num
      have hB' := hB.mono fun _ h =>
        And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.1))
      have htail := pair_tail he hP.le_atTop hT hP.scale hz hB' (m := 3) (q := 0) (H₀ := 1 - g6)
        (by change a < 2 * (3 : ℝ) * (a - 2 * D); rw [hd] at hs; linarith)
        (by simp only [he23, ite_true] at hf6; change 6 * (t - a + D) < _; linarith)
      exact layer_le_of_tail hP hb htail (by norm_num) hg6lo (by linarith)
        (by simp only [transitionSixExcluded, he23, ite_true]; change 6 * (B.card - 1) + 1 ≤ (6 • B).card; omega)
    · exact layer_le_of_tail hP hb
        (worst_tail he hP.le_atTop hw hT hP.scale hz hB hhalf (h := 6) (by decide)
          (by simp only [he23, ite_false] at hf6; change 6 * (t - a) + (6 - 1 : ℝ) * D < _; linarith))
        (by norm_num) hg6lo (by linarith)
        (by rw [Finset.card_erase_of_mem hw6]; simp only [transitionSixExcluded, he23, ite_false, add_zero]; omega)
  have hu := mul_le_mul_of_nonneg_right (profile_sub_le hP.toIsProfile hg5) he'.le
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (623 / 10000) ha
  have hcert' := (Rat.cast_le (K := ℝ)).mpr hcert
  simp only [transitionSixScore, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_natCast] at hcert'
  change ((e - transitionSixExcluded e B.card : ℕ) : ℝ) * (g6 - 623 / 10000) +
    ((e - 5 * (B.card - 1) : ℕ) : ℝ) * (g5 - g6) + (e : ℝ) * (7 / 23 - g5) ≤
    (e : ℝ) * (3 / 55) at hcert'
  apply le_of_mul_le_mul_right _ he'
  rw [hzero, sub_zero] at hl6
  nlinarith only [hl5, hl6, hu, hcert']

/-- The sixfold cap at the third window in the upper transition. -/
theorem leftTransitionSix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) (ha : 623 / 10000 ≤ a) (ha' : a ≤ 8 / 125)
    (hbudget : 6 * s - 1 ≤ 13 * a) (hex : bound s < P s) :
    windowMass P a (s - 2 * a) ≤ 167 / 1000 * a := by
  by_contra! hviol
  let t := s - 2 * a
  have hviol' : 167 / 1000 * a < windowMass P a t := hviol
  have ht6 : 6 * t ≤ 1 + a := by dsimp [t]; linarith
  have hx := leastPositive_actualPeriod hP (show 0 < a by linarith)
  obtain ⟨e, T, b, w, B, he, hd, hlow, -, hodd, heven, hB₀, hw, hmiss, hgrow, hT, hz, hfix⟩ :=
    Row3.exists_powerIndexOn (h := 6) hP hx hclass (by decide)
      (by norm_num) (by norm_num) (by dsimp [t]; linarith) (by exact_mod_cast ht6) hviol'
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hstrict : 167 * e < 1000 * B.card := by
    exact_mod_cast (show 167 * (e : ℝ) < 1000 * B.card by linarith)
  have hrank : B.card ≤ transitionRank e := by
    unfold transitionRank
    split
    · have := heven (by decide) (by assumption)
      omega
    · have := hodd (by decide) (by omega)
      omega
  have her : e < 1500 := by
    unfold transitionRank at hrank
    split at hrank <;> omega
  have hstrictRank : 167 * e < 1000 * transitionRank e := by omega
  obtain ⟨hunique, hcert⟩ := transitionSix_arithmetic ⟨e, her⟩ he hd hstrictRank
  change 1000 * (transitionRank e - 1) ≤ 167 * e at hunique
  have hj : B.card = transitionRank e := by omega
  have hb := hfix.mono fun _ h => h.1
  have hB := hfix.mono fun _ h => h.2
  have hB' := hB.mono fun _ h =>
    And.intro h.1 (And.intro h.2.2.1 h.2.2.2.1)
  have hB'' := hB.mono fun _ h =>
    And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.1))
  have hδ₀ : 0 ≤ transitionDeficit e B.card := by
    unfold transitionDeficit
    have h : (167 : ℚ) * e < 1000 * B.card := by exact_mod_cast hstrict
    linarith
  have hδ₁ : transitionDeficit e B.card ≤ 1 / 2 := by
    have h : 6 * B.card ≤ e + 3 := by unfold transitionRank at hrank; split at hrank <;> omega
    have h' : (6 : ℚ) * B.card ≤ e + 3 := by exact_mod_cast h
    unfold transitionDeficit
    have heq : (0 : ℚ) ≤ e := Nat.cast_nonneg _
    linarith
  have hex' : 3 / 55 < P (7 / 23) := by
    have hm := profile_monotone hP.toIsProfile hr
    unfold bound at hex
    linarith
  rcases hcert with hsmall | hregular
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
    rcases hsmall with rfl | rfl | rfl
    · have hj₂ : B.card = 2 := by simpa [transitionRank] using hj
      refine sixth_omission_false (Or.inl rfl) hj₂ hB₀ hmiss ?_
      obtain ⟨n, hbn, hn⟩ := (hb.and hclass).exists
      rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
      exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 4620).trans hn)
    · exact hex'.not_ge (transitionSixteen_score hP hclass hx hT hz hb hB'
        (by simpa [transitionRank] using hj) hB₀ hmiss ha ha' ht6 hviol')
    · have hj₃ : B.card = 3 := by simpa [transitionRank] using hj
      have hjR : (B.card : ℝ) = 3 := by exact_mod_cast hj₃
      have hdef : (B.card : ℝ) * a - 17 * windowMass P a t < 161 / 1000 * a := by
        rw [hjR]
        linarith only [hviol']
      have htail := pair_tail (by decide : 0 < 17) hP.le_atTop hT hP.scale hz hB''
        (m := 4) (q := 0) (H₀ := 1) (by norm_num; linarith) (by norm_num; linarith)
      have hfull : 8 • B = Finset.univ := by
        have : Fact (Nat.Prime 17) := ⟨by decide⟩
        have h := cauchyDavenportMulti 17 8 (fun _ => B) (by norm_num) fun _ => ⟨0, hB₀⟩
        rw [sumFinset_const] at h
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hj₃, smul_eq_mul] at h
        have hc := Finset.card_le_univ (8 • B)
        rw [ZMod.card] at hc
        exact Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
      obtain ⟨n, hn, hbn, hnS⟩ := (htail.and (hb.and hP.omits)).exists
      exact hnS (hn n (by rw [hfull]; exact Finset.mem_univ _) (one_mul _).le)
  · exact hex'.not_ge (transitionSix_layers hP ha ht6 hviol' hT hz hb hB hw hgrow hδ₀ hδ₁
      (fun he23 => by simpa [he23, transitionRank] using hj) (by simpa [hj] using hregular))

end Erdos361.Row26
