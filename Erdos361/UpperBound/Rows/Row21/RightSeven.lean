module

public import Erdos361.UpperBound.Rows.Row21.Basic
import Erdos361.Certificates.A15Powers.Sound
import Erdos361.UpperBound.Rows.T5b.SevenFourth
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A15.HighSevenQuotient
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # The sevenfold window at the right cutoffs of Row 21 -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row21

open Shared T6 A15 Certificates Certificates.A15Powers Certificates.T5bSeven

private def rightSevenSpec (e b r : ℕ) : Gate :=
  { seven420 e b r with
    cutoff := NQ.ofFrac 43 140
    total := NQ.ofFrac 3179 5250
    fixedSample := some (NQ.ofFrac 501 3500) }

private theorem rightSeven_eleven_checked : ∀ u : Fin 11, 0 < u.val → 1 ∉ power 11 [0, u.val] 7 →
    supportScoreOK (rightSevenSpec 11 1 2) [0, u.val] (elevenChoices u.val) = true := by
  decide +kernel

private theorem rightSeven_profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z : ℝ} {e b : ℕ} {Q : Finset (ZMod e)}
    (he : 0 < e) (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q)
    (hrank : (e, Q.card) ∈ sevenRanks) (hviol : (1 / 6 : ℝ) * a < z)
    (ht : t ≤ 501 / 3500) (ha₀ : 41 / 1000 ≤ a) (ha₁ : a ≤ 501 / 3500)
    {h : ℕ} (hh : 2 ≤ h) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin h => Q)) :
    ProfileTail U S (1 : ZMod e) r (height (rightSevenSpec e b Q.card) h).val := by
  let g := rightSevenSpec e b Q.card
  let k := Nat.div h 2
  let p : ℝ := g.pair.val
  let cap : ℝ := 501 / 3500
  have hp : g.pair.val = 2 - (2 * (Q.card : ℚ) - (1 / 3 : ℚ) * e) ∧
      1 ≤ g.pair.val ∧ g.pair.val ≤ 2 := pair_eq (b := b) hrank
  have hp₁ : 1 ≤ p := by
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hp.2.1
  have hp₂ : p ≤ 2 := by
    simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hp.2.2
  have hpair := congrArg (Rat.cast : ℚ → ℝ) hp.1
  push_cast at hpair
  change p = 2 - (2 * (Q.card : ℝ) - (1 / 3 : ℝ) * e) at hpair
  have hrank' : 2 * (Q.card : ℝ) - 1 ≤ (1 / 3 : ℝ) * e := by linarith only [hpair, hp₁]
  have hviol' : (1 / 3 : ℝ) * a < z + z := by linarith only [hviol]
  have hbase : 0 ≤ 2 * cap - p * a := by
    have hm := mul_le_mul_of_nonneg_right hp₂ hx.pos.le
    dsimp [cap]
    linarith only [hm, ha₁]
  let test := NQ.le (NQ.ofNat 1) (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2)))
  by_cases htest : test = true
  · have htest' := (NQ.le_iff _ _).mp htest
    have hnum : 1 ≤ (k : ℝ) * max (2 * p - 2) 0 := by
      simpa [p, NQ.val_ofNat, NQ.val_nsmul, NQ.val_tsub, Rat.cast_max] using
        (show ((NQ.ofNat 1).val : ℝ) ≤
          (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))).val from by exact_mod_cast htest')
    rw [max_eq_left (by linarith only [hp₁])] at hnum
    have hfit : 1 ≤ 2 * (k : ℝ) * (1 - (2 * (Q.card : ℝ) - (1 / 3 : ℝ) * e)) := by
      nlinarith only [hnum, congrArg (fun u : ℝ => 2 * (k : ℝ) * u) hpair]
    have htail := pure_profile_tail he hh hx hl hT hz hQ hrank' hviol' ht hbase
      (Or.inr ⟨hpair, hfit⟩) hr
    apply htail.transport _ (fun _ hw => hw)
    change (h : ℝ) * cap - (k : ℝ) * p * a ≤ (height g h).val
    change NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))) = true at htest
    have hheight : (height g h).val =
        max ((h : ℝ) * cap - (k : ℝ) * (p * (41 / 1000))) 0 := by
      unfold height
      rw [ite_eq_left htest]
      change ((NQ.tsub (NQ.nsmul h (NQ.ofFrac 501 3500))
        (NQ.nsmul k (NQ.mul g.pair (NQ.ofFrac 41 1000)))).val : ℝ) = _
      norm_num [cap, p, NQ.val_tsub, NQ.val_nsmul, NQ.val_mul, NQ.val_ofNat,
        NQ.val_ofFrac, Rat.cast_max]
    rw [hheight]
    apply le_max_of_le_left
    have hnonneg : 0 ≤ (k : ℝ) * p :=
      mul_nonneg (Nat.cast_nonneg k) (by linarith only [hp₁])
    nlinarith only [mul_le_mul_of_nonneg_left ha₀ hnonneg]
  · have hbase' : 0 ≤ 2 * cap - (0 : ℝ) * a := by norm_num [cap]
    have htail := pure_profile_tail he hh hx hl hT hz hQ hrank' hviol' ht hbase' (Or.inl rfl) hr
    apply htail.transport _ (fun _ hw => hw)
    change (h : ℝ) * cap - ((h / 2 : ℕ) : ℝ) * 0 * a ≤ (height g h).val
    change ¬ NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))) = true at htest
    unfold height
    rw [ite_eq_right htest]
    norm_num [g, rightSevenSpec, seven420, cap, NQ.val_nsmul, NQ.val_ofFrac]

private theorem pair_of_rank_two {d : ℕ} {Q : Finset (ZMod d)} (hQ : Q.card = 2)
    (hz : 0 ∈ Q) : ∃ r : ZMod d, r ≠ 0 ∧ Q = {0, r} := by
  obtain ⟨r, s, hrs, hQeq⟩ := Finset.card_eq_two.mp hQ
  rw [hQeq] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h | h
  · subst r
    exact ⟨s, hrs.symm, hQeq⟩
  · subst s
    exact ⟨r, hrs, hQeq.trans (Finset.pair_comm _ _)⟩

private theorem copies_in_power {d : ℕ} {Q : Finset (ZMod d)} {r : ZMod d}
    (hz : 0 ∈ Q) (hr : r ∈ Q) (h j : ℕ) (hle : j ≤ h) :
    (j : ZMod d) * r ∈ sumFinset (fun _ : Fin h => Q) := by
  induction h generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [sumFinset]
  | succ h ih =>
    change (j : ZMod d) * r ∈ sumFinset (fun _ : Fin h => Q) + Q
    cases j with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact Finset.mem_add.mpr ⟨0, by simpa using ih 0 (Nat.zero_le h), 0, hz, by simp⟩
    | succ j =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact Finset.mem_add.mpr ⟨_, ih j (by omega), r, hr, rfl⟩

private theorem nine_hits : ∀ (b r : ZMod 9), b.val % 3 = 0 → r ≠ 0 →
    ∃ j : Fin 8, (j.val : ZMod 9) * r = b := by decide +kernel

private theorem order_nine_impossible {U : Ultrafilter ℕ} {b : ZMod 9} {Q : Finset (ZMod 9)}
    (hclass : ∀ᶠ n in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b)
    (hQ : Q.card = 2) (hz : 0 ∈ Q) (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q)) : False := by
  obtain ⟨r, hr₀, hQr⟩ := pair_of_rank_two hQ hz
  have hr : r ∈ Q := by simp [hQr]
  obtain ⟨n, hn, hbn⟩ := (hclass.and hb).exists
  have hbdiv : b.val % 3 = 0 := by
    rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 420).trans hn)
  obtain ⟨j, hj⟩ := nine_hits b r hbdiv hr₀
  exact hmiss (hj ▸ copies_in_power hz hr 7 j.val (by omega))

private theorem eleven_unit : ∀ b : ZMod 11, b ≠ 0 →
    ∃ u : Fin 11, u.val.Coprime 11 ∧ (u.val : ZMod 11) * b = 1 := by decide +kernel

private theorem rightSeven_eleven_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 41 / 1000 ≤ a)
    {b : ZMod 11} {Q : Finset (ZMod 11)} (hQ : Q.card = 2) (hz : 0 ∈ Q)
    (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htails : ∀ h, 2 ≤ h → ∀ r ∈ sumFinset (fun _ : Fin h => Q),
      ProfileTail U S (1 : ZMod 11) r (height (rightSevenSpec 11 0 Q.card) h).val) :
    P (43 / 140) ≤ 289 / 5250 := by
  have hb₀ : b ≠ 0 := by
    intro hb₀
    apply hmiss
    rw [hb₀]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hz, by simp⟩
  obtain ⟨u, hu, hub⟩ := eleven_unit b hb₀
  let v : ZMod 11 := u.val
  have hu' : IsUnit v := (ZMod.isUnit_iff_coprime u.val 11).mpr hu
  obtain ⟨r, hr₀, hQr⟩ := pair_of_rank_two hQ hz
  let j := (v * r).val
  have hj₀ : 0 < j := Nat.pos_of_ne_zero fun h => hr₀ (hu'.mul_left_cancel (by
    rw [mul_zero, ← ZMod.natCast_zmod_val (v * r), ← show j = (v * r).val from rfl, h,
      Nat.cast_zero]))
  have hj₁ : j < 11 := ZMod.val_lt (v * r)
  have hlift (i : ℕ) (hi : i ∈ [0, j]) : ∃ y ∈ Q, v * y = (i : ZMod 11) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨0, hz, by simp⟩
    · exact ⟨r, by simp [hQr], (ZMod.natCast_zmod_val _).symm⟩
  have hword : 1 ∉ power 11 [0, j] 7 := by
    intro h
    obtain ⟨y, hy, hy'⟩ := power_list_lifts hlift 7 1 h
    have he : y = b := hu'.mul_left_cancel (hy'.trans hub.symm)
    exact hmiss (he ▸ hy)
  let g := rightSevenSpec 11 1 2
  have hg (h : ℕ) : height (rightSevenSpec 11 0 Q.card) h = height g h := by rw [hQ]; rfl
  have hrows (h : ℕ) (hh : 2 ≤ h) (_ : h ≤ g.tailLimit) (i : ℕ)
      (hi : i ∈ power g.order [0, j] h) :
      ProfileTail U S v (i : ZMod g.order) (height g h).val := by
    obtain ⟨y, hy, hy'⟩ := power_list_lifts hlift h i hi
    have htail := htails h hh y hy
    rw [hg] at htail
    exact htail.transport le_rfl fun z hz' => by
      rw [one_mul]
      exact hu'.mul_left_cancel (hz'.trans hy'.symm)
  have hc : (g.cutoff.val : ℝ) = 43 / 140 := by norm_num [g, rightSevenSpec, seven420, NQ.val_ofFrac]
  have hC : (0 : ℝ) ≤ g.cutoff.val := by rw [hc]; norm_num
  have hu'' : IsUnit (u.val : ZMod g.order) := hu'
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hC (by decide : 0 < g.order) hu''
  have htarget : ∀ᶠ n : ℕ in U, (u.val : ZMod g.order) * (n : ZMod g.order) = g.target :=
    hb.mono fun n hn => by
      change (u.val : ZMod 11) * (n : ZMod 11) = 1
      rwa [hn]
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows g [0, j] w := pure_widthRows_of_tails D hP hu''
    (by simpa [g, rightSevenSpec, seven420, NQ.val_ofFrac] using ha)
    (by norm_num [g, rightSevenSpec, seven420, NQ.val_ofFrac]) (by decide) (by decide) htarget hrows
  have hsub : insert 0 E ⊆ Finset.range 11 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr (by decide)
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ((List.range 11).map w).sum = (11 : ℝ) * P g.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  have hbound := supportScore_sound (rightSeven_eleven_checked ⟨j, hj₁⟩ hj₀ hword) hw
  change ((List.range 11).map w).sum ≤ (g.total.val : ℝ) at hbound
  rw [hsum, hc] at hbound
  norm_num [g, rightSevenSpec, seven420, NQ.val_ofFrac] at hbound ⊢
  linarith only [hbound]

private theorem layer_le_of_power_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u v H : ℝ} {e h : ℕ} (hP : StandingProfile U S P a) (he : 0 < e)
    {b : ZMod e} {Q : Finset (ZMod e)} (hz : 0 ∈ Q)
    (haper : Aperiodic (sumFinset (fun _ : Fin 7 => Q)))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ 7) (hu₀ : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hH : H < 1 - v)
    (htails : ∀ r ∈ sumFinset (fun _ : Fin h => Q), ProfileTail U S (1 : ZMod e) r H) :
    (P v - P u) * e ≤ ((e : ℝ) - (h * ((Q.card : ℝ) - 1) + 1)) * (v - u) := by
  let _ : NeZero e := ⟨he.ne'⟩
  let F := sumFinset (fun _ : Fin h => Q)
  let ε := 1 - v - H
  have hε : 0 < ε := by dsimp [ε]; linarith
  have htail := F.eventually_all.mpr fun r hr => htails r hr ε hε
  have hEq : H + ε = 1 - v := by dsimp [ε]; ring
  have htail' : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ F → (1 - v) * n ≤ z → z ∈ S n := by
    filter_upwards [htail] with n hn z hz hzH
    exact hn _ hz z (one_mul _) (by simpa only [hEq] using hzH)
  have hA : Aperiodic F := aperiodic_initial (fun _ : Fin 7 => Q) haper h hh₁
  have hc := sum_card_le_of_aperiodic hh₀ (fun _ : Fin h => Q) (fun _ => ⟨0, hz⟩) hA
  have hc' : h * Q.card ≤ F.card + (h - 1) := by
    simpa [F, Finset.sum_const, mul_comm] using hc
  have hcR : (h : ℝ) * Q.card ≤ (F.card : ℝ) + ((h - 1 : ℕ) : ℝ) := by exact_mod_cast hc'
  rw [Nat.cast_sub hh₀, Nat.cast_one] at hcR
  have hcount : (h : ℝ) * ((Q.card : ℝ) - 1) + 1 ≤ F.card := by linarith only [hcR]
  have hLayer := A1.layer_le_card hP hb htail' hu₀ huv hv le_rfl
  have hF : F.card ≤ e := by simpa [ZMod.card] using F.card_le_univ
  rw [A1.card_filter_sub_notMem, Nat.cast_sub hF] at hLayer
  exact hLayer.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hcount _) (sub_nonneg.mpr huv))

private theorem rightSeven_sixteen_six :
    ((height (rightSevenSpec 16 0 3) 6).val : ℝ) < 1 - 3 / 10 := by
  simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_lt (K := ℝ)).mpr (show (height (rightSevenSpec 16 0 3) 6).val < 1 - 3 / 10 by decide +kernel)

private theorem rightSeven_seventeen_six :
    ((height (rightSevenSpec 17 0 3) 6).val : ℝ) < 1 - 43 / 140 := by
  simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_lt (K := ℝ)).mpr (show (height (rightSevenSpec 17 0 3) 6).val < 1 - 43 / 140 by decide +kernel)

private theorem rightSeven_seventeen_seven :
    ((height (rightSevenSpec 17 0 3) 7).val : ℝ) < 1 - 1 / 5 := by
  simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_lt (K := ℝ)).mpr (show (height (rightSevenSpec 17 0 3) 7).val < 1 - 1 / 5 by decide +kernel)

private theorem rightSeven_twentythree_six :
    ((height (rightSevenSpec 23 0 4) 6).val : ℝ) < 1 - 43 / 140 := by
  simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_lt (K := ℝ)).mpr (show (height (rightSevenSpec 23 0 4) 6).val < 1 - 43 / 140 by decide +kernel)

/-- The fourth-slot pure-seven cap through the right endpoint. The order-eleven widths are
counted through `43/140`; the other surviving orders use the tail ranks in one or two layers. -/
theorem rightSevenGate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (ha₀ : 41 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hex : bound s < P s) (ht : 0 ≤ t) (hsmall : t ≤ 501 / 3500) (hb : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ a / 6 := by
  by_contra! hstrict
  have ha : 0 < a := by linarith
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  obtain ⟨e, T, b, Q, he, hr, hz, hmiss, haper, hT, hm, hQ⟩ :=
    exists_highSeven_profile hP hx hclass ht hb hstrict
  have htails (h : ℕ) (hh : 2 ≤ h) (r : ZMod e) (hr' : r ∈ sumFinset (fun _ : Fin h => Q)) :
      ProfileTail U S (1 : ZMod e) r (height (rightSevenSpec e 0 Q.card) h).val :=
    rightSeven_profile_tail (b := 0) he hx hP.le_atTop hT hm (hQ.mono fun _ hn => hn.2)
      hr (by linarith only [hstrict]) hsmall ha₀ (by linarith) hh hr'
  have hb' := hQ.mono fun _ hn => hn.1
  have hbase := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (41 / 1000) ha₀
  have hmono := profile_monotone hP.toIsProfile hs₁
  unfold bound at hex
  simp only [sevenRanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · exact order_nine_impossible (hclass.mono fun _ hn => hn.1) hb' hr hz hmiss
  · have h := rightSeven_eleven_profile_le hP ha₀ hr hz hmiss hb' htails
    linarith only [h, hex, hs₀, hmono]
  · have h6 := layer_le_of_power_tails (u := 41 / 1000) (v := 3 / 10) (h := 6)
      (H := (height (rightSevenSpec 16 0 Q.card) 6).val) hP he hz haper hb'
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_sixteen_six) (htails 6 (by decide))
    have hclip := profile_sub_le hP.toIsProfile (by norm_num : (3 / 10 : ℝ) ≤ 43 / 140)
    norm_num [hr] at h6
    linarith only [h6, hclip, hbase, hex, hs₀, hmono]
  · have h6 := layer_le_of_power_tails (u := 1 / 5) (v := 43 / 140) (h := 6)
      (H := (height (rightSevenSpec 17 0 Q.card) 6).val) hP he hz haper hb'
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_seventeen_six) (htails 6 (by decide))
    have h7 := layer_le_of_power_tails (u := 41 / 1000) (v := 1 / 5) (h := 7)
      (H := (height (rightSevenSpec 17 0 Q.card) 7).val) hP he hz haper hb'
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_seventeen_seven) (htails 7 (by decide))
    norm_num [hr] at h6 h7
    linarith only [h6, h7, hbase, hex, hs₀, hmono]
  · have h6 := layer_le_of_power_tails (u := 41 / 1000) (v := 43 / 140) (h := 6)
      (H := (height (rightSevenSpec 23 0 Q.card) 6).val) hP he hz haper hb'
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_twentythree_six) (htails 6 (by decide))
    norm_num [hr] at h6
    linarith only [h6, hbase, hex, hs₀, hmono]

end Erdos361.Row21
