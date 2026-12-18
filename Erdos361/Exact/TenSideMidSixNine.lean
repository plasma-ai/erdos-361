module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidSevenWidths
import all Erdos361.UpperBound.Rows.Row26.LeftTransitionNine
import Erdos361.Certificates.A15Powers.Sound
import Erdos361.Certificates.Row26Left.TransitionNine
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The ninefold bound at the order-ten transition

At order thirteen use the zero-class saving on the shorter interval.
At order twenty-nine the four remaining labels already give a strict
bound at seven twenty-thirds.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared Row26 A1 A15 T6 Certificates Certificates.A15Powers Certificates.Row26Left

private theorem thirteen_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {b : ZMod 13} {B : Finset (ZMod 13)}
    (D : TenSideMidRamp U S P a s) (hr : s ≤ 7 / 23) (ha : 623 / 10000 ≤ a)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b)
    (hj : B.card = 2) (hB₀ : 0 ∈ B) (hmiss : b ∉ 9 • B)
    (htails : ∀ h, 2 ≤ h → h ≤ 13 → ∀ r ∈ sumFinset (fun _ : Fin h => B),
      ProfileTail U S 1 r (height transitionThirteen h).val) :
    False := by
  rcases eq_or_lt_of_le hr with heq | hs
  · have h := transitionThirteen_score D.hP ha hb hj hB₀ hmiss htails
    have hm := D.hm
    rw [heq] at hm
    linarith only [h, hm]
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hmiss (by simpa only [nsmul_zero] using (Finset.nsmul_mem_nsmul (n := 9) hB₀))
  have hbpos := Nat.pos_of_ne_zero (show b.val ≠ 0 from fun h => hb₀ (by
    rw [← ZMod.natCast_zmod_val b, h, Nat.cast_zero]))
  obtain ⟨u, hu, hc⟩ := thirteen_normalize ⟨b.val, b.val_lt⟩ hbpos
  have hv := (ZMod.isUnit_iff_coprime u.val 13).mpr hu
  have hbc : (u.val : ZMod 13) * b = 1 := by
    rw [← ZMod.natCast_zmod_val b, ← Nat.cast_mul, ← ZMod.natCast_mod, hc]
    norm_num
  obtain ⟨xs, hlen, -, hbound, hlabels⟩ := power_support_list hv hB₀
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
  have hr := hbound r (by simp)
  have hnot : 1 ∉ power 13 [0, r] 9 := by
    intro h
    obtain ⟨q, hq, hqc⟩ := power_list_lifts hlabels 9 1 h
    rw [sumFinset_const] at hq
    exact hmiss ((hv.mul_left_cancel (hqc.trans (by simpa using hbc.symm))) ▸ hq)
  obtain ⟨row, -, -, hrow⟩ := transitionThirteen_ok ⟨r, hr.2⟩ hr.1 hnot
  have htarget : ∀ᶠ n : ℕ in U, (u.val : ZMod 13) * (n : ZMod 13) = transitionThirteen.target :=
    hb.mono fun n h => by
      change (u.val : ZMod 13) * (n : ZMod 13) = 1
      rw [h, hbc]
  have ht (h : ℕ) (hh : 2 ≤ h) (hh' : h ≤ 13) (j : ℕ) (hj' : j ∈ power 13 [0, r] h) :
      ProfileTail U S (u.val : ZMod 13) (j : ZMod 13) (height transitionThirteen h).val := by
    obtain ⟨q, hq, hqj⟩ := power_list_lifts hlabels h j hj'
    exact ProfileTail.transport (htails h hh hh' q hq) le_rfl
      (fun x hx => by rw [one_mul]; apply hv.mul_left_cancel; rwa [hqj])
  obtain ⟨w, hw, hsum⟩ := strict_pure_widthRows_of_tails (g := transitionThirteen)
    (core := [0, r]) D.hP hv (by norm_num [transitionThirteen, NQ.val_ofFrac]; exact ha)
    (by linarith only [D.hb, D.hl] : a ≤ s)
    (by simpa [transitionThirteen, NQ.val_ofFrac] using hs) (by decide) (by decide) htarget ht
  have h := hsum.trans_le (supportScore_sound hrow hw)
  norm_num [transitionThirteen, NQ.val_ofFrac] at h
  linarith only [h, D.hl, D.hm]

/-- The fourth window has rate at most `59/500` in the left upper transition. -/
theorem ten_side_mid_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideMidRamp U S P a s)
    (hr : s ≤ 7 / 23) (ha : 623 / 10000 ≤ a) (ha' : a ≤ 8 / 125) :
    windowMass P a (s - 3 * a) ≤ 59 / 500 * a := by
  have hP := D.hP
  have hclass := D.hS.mono fun _ h => h.1
  have hl := D.hl
  by_contra! hviol
  let t := s - 3 * a
  have hviol' : 59 / 500 * a < windowMass P a t := hviol
  have hx := leastPositive_actualPeriod hP (show 0 < a by linarith)
  obtain ⟨e, T, b, w, B, he, hd, -, hj, -, -, hB₀, -, hmiss, hgrow, hT, hz, hfix⟩ :=
    Row3.exists_powerIndexOn (h := 9) hP hx hclass (by decide)
      (by norm_num) (by norm_num) (by dsimp [t]; linarith) (by dsimp [t]; linarith) hviol'
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hb := hfix.mono fun _ h => h.1
  have hB := hfix.mono fun _ h =>
    And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 h.2.2.2.2.1)))
  have hB' := hfix.mono fun _ h =>
    And.intro h.2.1 (And.intro h.2.2.2.1 h.2.2.2.2.1)
  have ht : a < t := by dsimp [t]; linarith
  have hcap : t ≤ 27013 / 230000 := by dsimp [t]; linarith
  have hspan : t - a ≤ 3171 / 57500 := by dsimp [t]; linarith
  have hz0 : P a = 0 := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hzt : P (t - a) = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by dsimp [t]; linarith)
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B := by
    filter_upwards [hB'] with n hn z hz hzT
    rw [← hn.2.2]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hz hzT, ZMod.cast_natCast hn.2.1 z⟩
  have hphys := Row3.window_layer hP hT hlab (show 0 ≤ a by linarith) ht.le le_rfl
  rw [hz0, sub_zero] at hphys
  have hvP := hviol'
  unfold windowMass at hvP
  rw [hzt, sub_zero] at hvP
  have hstrict : 845411 * e < 6342000 * B.card := by
    have h₀ := mul_lt_mul_of_pos_right hvP he'
    have h₁ := mul_le_mul_of_nonneg_right ha (show 0 ≤ (59 / 500 : ℝ) * e by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hspan (Nat.cast_nonneg (α := ℝ) B.card)
    exact_mod_cast (show 845411 * (e : ℝ) < 6342000 * B.card by nlinarith only [hphys, h₀, h₁, h₂])
  have her : e < 64 := by omega
  have hjer : B.card < 9 := by omega
  have hrs := transitionNine_ranks ⟨e, her⟩ ⟨B.card, hjer⟩ he hd hj hstrict
  let σ : ℝ := (B.card : ℝ) * (t - a) - e * (59 / 500 * a)
  have hgap : B.card * (t - a) - e * windowMass P a t < σ := by
    dsimp [σ]
    have h := mul_lt_mul_of_pos_left hviol' he'
    linarith
  rcases hrs with h | h
  · obtain ⟨rfl, hj⟩ := Prod.mk.inj h
    have hj' : (B.card : ℝ) = 2 := by exact_mod_cast hj
    refine thirteen_false D hr ha hb hj hB₀ hmiss fun k hk hk' r hr => ?_
    by_cases hshort : k < 4
    · have hv : (59 / 250 : ℝ) * a < windowMass P a t + windowMass P a t := by linarith only [hviol']
      have htail := pure_profile_tail (by decide : 0 < 13) hk hx hP.le_atTop hT hz hB'
        (rate := 59 / 250) (by norm_num [hj']) hv hcap (saving := 0) (by linarith) (Or.inl rfl) hr
      refine ProfileTail.transport htail ?_ fun _ hq => hq
      rw [thirteen_shortHeight hk hshort, mul_zero, zero_mul, sub_zero]
    · have hspan' : a < 2 * (2 : ℝ) * (t - a - 2 * σ) := by
        dsimp [σ]
        rw [hj']
        linarith
      have hσ' : a + σ ≤ 8858157 / 115000000 := by dsimp [σ]; rw [hj']; linarith
      have hheight := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hσ' (Nat.cast_nonneg k))
        (thirteen_longHeight (by omega) hk')
      have htail := short_fiber_tail hP (by decide : 0 < 13) ht hT hz hB hgap (g := 2) (h := k)
        (by omega) (by simpa only [Nat.cast_ofNat] using hspan') hheight
      intro ε hε
      filter_upwards [htail] with n hn z hz hfloor
      have hz' : (z : ZMod 13) = r := by simpa only [one_mul] using hz
      refine hn z (by rw [hz', ← sumFinset_const]; exact hr) ?_
      exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hfloor
  · obtain ⟨rfl, hj⟩ := Prod.mk.inj h
    have hj' : (B.card : ℝ) = 4 := by exact_mod_cast hj
    have hspan' : a < 2 * (1 : ℝ) * (t - a - 2 * σ) := by
      dsimp [σ]
      rw [hj']
      linarith
    have hheight : (8 : ℝ) * (a + σ) < 1 - 7 / 23 := by dsimp [σ]; rw [hj']; linarith
    have htail := short_fiber_tail hP (by decide : 0 < 29) ht hT hz hB hgap (g := 1) (h := 8)
      (by decide) (by simpa only [Nat.cast_one] using hspan') hheight
    have h8 := hgrow 8 (by decide) (by decide)
    have h := layer_le_of_tail (k := 25) (l := 623 / 10000) (m := 7 / 23) hP hb htail
      (by norm_num) (by norm_num) (by norm_num) (by omega)
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (623 / 10000) ha
    norm_num at h
    linarith only [h, hzero, D.hm, hl, profile_monotone hP.toIsProfile hr]

end Erdos361.Reciprocal
