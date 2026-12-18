module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidSevenWidths
import Erdos361.Exact.TenSideMidSixLayers
import all Erdos361.UpperBound.Rows.Row26.LeftTransitionSix
import Erdos361.Certificates.A15Powers.SixCoverage
import Erdos361.Certificates.A15Powers.Sound
import Erdos361.Certificates.Row26Left.TransitionSix
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The sixfold transition window at equality

For the exceptional order sixteen the zero label saves strictly below
the upper cutoff. The regular orders use the three clipped layers.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared Row26 A1 A15 T6 Certificates Certificates.A15Powers Certificates.Row26Left

private theorem sixteen_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c t : ℝ} {T : ℕ → ℕ} {b : ZMod 16} {B : Finset (ZMod 16)}
    (D : TenSideMidRamp U S P a c) (hR : c ≤ 7 / 23)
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
    False := by
  have hP := D.hP
  have hclass := D.hS.mono fun _ h => h.1
  rcases eq_or_lt_of_le hR with heq | hcut
  · have h := transitionSixteen_score hP hclass hx hT hz hb hB hj hB₀ hmiss ha ha' hbudget hviol
    have hm := D.hm
    rw [heq] at hm
    linarith only [h, hm]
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
  obtain ⟨w, hw, hsum⟩ := strict_pure_widthRows_of_tails (g := transitionSixteen)
    (core := [0, r, s]) hP hv (by simpa [transitionSixteen, NQ.val_ofFrac] using ha)
    (by linarith only [D.hb, D.hl] : a ≤ c)
    (by simpa [transitionSixteen, six, NQ.val_ofFrac] using hcut) (by decide) (by decide) htarget ht
  have h := hsum.trans_le (certificateOK_sound transitionSixteen_ok hr hrs hs hcore hw)
  norm_num [transitionSixteen, six, NQ.val_ofFrac] at h
  linarith only [h, D.hl, D.hm]

/-- The third window has rate at most `167/1000` under the sixfold budget. -/
theorem ten_side_mid_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideMidRamp U S P a s)
    (hr : s ≤ 7 / 23) (ha : 623 / 10000 ≤ a) (ha' : a ≤ 8 / 125)
    (hbudget : 6 * s - 1 ≤ 13 * a) :
    windowMass P a (s - 2 * a) ≤ 167 / 1000 * a := by
  have hP := D.hP
  have hclass := D.hS.mono fun _ h => h.1
  have hl := D.hl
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
  rcases hcert with hsmall | hregular
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
    rcases hsmall with rfl | rfl | rfl
    · have hj₂ : B.card = 2 := by simpa [transitionRank] using hj
      refine sixth_omission_false (Or.inl rfl) hj₂ hB₀ hmiss ?_
      obtain ⟨n, hbn, hn⟩ := (hb.and hclass).exists
      rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
      exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 4620).trans hn)
    · exact sixteen_false D hr hx hT hz hb hB'
        (by simpa [transitionRank] using hj) hB₀ hmiss ha ha' ht6 hviol'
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
  · have hcard : 6 * B.card ≤ e + 3 := by unfold transitionRank at hrank; split at hrank <;> omega
    exact ten_side_mid_six_layers D hr hcard ha ht6 hviol' hT hz hb hB hw hgrow hδ₀ hδ₁
      (fun he23 => by simpa [he23, transitionRank] using hj) (by simpa [hj] using hregular)

end Erdos361.Reciprocal
