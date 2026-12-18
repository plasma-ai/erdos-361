module

public import Erdos361.UpperBound.Rows.Row26.LeftHighSix
import Erdos361.Certificates.A15Powers.Sound
import Erdos361.Certificates.Row26Left.TransitionNine
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Rows.Row3.Ninefold
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Row 26: the ninefold side of the upper transition

The last window lies in the physical aperture `(a, s - 3a]`. A violation of `59a/500`
leaves just orders 13 and 29 by the aperture width. The short-window fiber runs fill the
eighth power at order 29 and the checked complementary tails at order 13.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row26

open Shared A1 A15 T6 Certificates Certificates.A15Powers Certificates.Row26Left

/-- Use the actual physical aperture from the least element to the sampled cutoff. -/
theorem short_fiber_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t z σ : ℝ} {T : ℕ → ℕ} {e : ℕ} {b : ZMod e} {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (he : 0 < e) (ht : a < t)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 z))
    (hfix : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧
      e ∣ leastPositive (S n) ∧ (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = B)
    (hgap : B.card * (t - a) - e * z < σ) {g h : ℕ} (hgh : 2 * g ≤ h)
    (hg : a < 2 * g * (t - a - 2 * σ)) {H : ℝ} (hH : (h : ℝ) * (a + σ) < H) :
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ h • B → H * n ≤ z → z ∈ S n := by
  have hl := hP.le_atTop
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  -- The window `(T - y, T]` of length `y = e ⌊(T - x)/e⌋`, with `y / n → t - a`.
  obtain ⟨y, hydef⟩ : ∃ y : ℕ → ℕ, ∀ n, y n = e * ((T n - leastPositive (S n)) / e) :=
    ⟨_, fun _ => rfl⟩
  have hxT : ∀ᶠ n : ℕ in U, leastPositive (S n) < T n := by
    filter_upwards [eventually_lt_of_tendsto (f := fun n => (leastPositive (S n) : ℝ))
      (g := fun n => (T n : ℝ)) hl hP.scale hT ht] with n hn
    exact_mod_cast hn
  have hmod : Tendsto (fun n => (((T n - leastPositive (S n)) % e : ℕ) : ℝ) / n) U (𝓝 0) :=
    tendsto_div_of_abs_sub_le (K := e) hl (Eventually.of_forall fun n => by
      rw [zero_mul, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.mod_lt _ he).le)
  have hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 (t - a)) := by
    have h := (hT.sub hP.scale).sub hmod
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hxT] with n hn
    have hsplit : (T n - leastPositive (S n)) % e + y n = T n - leastPositive (S n) := by
      rw [hydef n]
      exact Nat.mod_add_div _ _
    have hsplit' : (((T n - leastPositive (S n)) % e : ℕ) : ℝ) + y n =
        T n - leastPositive (S n) := by
      rw [← Nat.cast_sub hn.le]
      exact_mod_cast hsplit
    rw [div_sub_div_same, div_sub_div_same]
    congr 1
    linarith
  -- The physical count bounds the total holes of the short window.
  have hcount : ∀ᶠ n : ℕ in U, (rowResidues (S n) (leastPositive (S n)) (T n)).card +
      ∑ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤
        B.card * ((T n - leastPositive (S n)) / e) + e + 1 := by
    filter_upwards [hfix] with n hn
    obtain ⟨-, -, -, hdvd, hBn⟩ := hn
    have h := Row3.card_add_holes_le he hdvd (fun z hz hz0 => Nat.sInf_le ⟨hz0, hz⟩) hBn
    rwa [← hydef n] at h
  have hbound : ∀ᶠ n : ℕ in U,
      (e : ℝ) * ((∑ r ∈ B, windowHoles (S n) (y n) e (T n) r : ℕ) : ℝ) < σ * n := by
    have hf : Tendsto (fun n => ((B.card : ℝ) * y n + e * (e + 1) -
        e * (rowResidues (S n) (leastPositive (S n)) (T n)).card) / n) U
        (𝓝 (B.card * (t - a) - e * z)) := by
      have := ((hy.const_mul (B.card : ℝ)).add (he0.const_mul ((e : ℝ) + 1))).sub
        (hz.const_mul (e : ℝ))
      rw [mul_zero, add_zero] at this
      refine this.congr fun n => ?_
      ring
    have hg : Tendsto (fun n : ℕ => σ * n / n) U (𝓝 σ) :=
      tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
    filter_upwards [hcount, eventually_lt_of_tendsto hl hf hg hgap] with n hc hlt
    have hc' : ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) +
        ((∑ r ∈ B, windowHoles (S n) (y n) e (T n) r : ℕ) : ℝ) ≤
          B.card * ((T n - leastPositive (S n)) / e : ℕ) + e + 1 := by
      exact_mod_cast hc
    have hy' : (y n : ℝ) = e * ((T n - leastPositive (S n)) / e : ℕ) := by
      rw [hydef n]
      push_cast
      ring
    rw [hy'] at hlt
    have := mul_le_mul_of_nonneg_left hc' hepos.le
    linarith
  have hσ0 : 0 < σ := by
    obtain ⟨n, hn, hn0⟩ := (hbound.and (hl (eventually_gt_atTop 0))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h0 : (0 : ℝ) ≤ e * ((∑ r ∈ B, windowHoles (S n) (y n) e (T n) r : ℕ) : ℝ) := by
      positivity
    nlinarith
  -- The hole bound `D = ⌊σ n / e⌋`.
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℕ, ∀ n, D n = ⌊σ * n / e⌋₊ := ⟨_, fun _ => rfl⟩
  have hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 σ) :=
    tendsto_div_of_abs_sub_le (K := e) hl (Eventually.of_forall fun n => by
      rw [hDdef n]
      have h0 : 0 ≤ σ * n / e := div_nonneg (mul_nonneg hσ0.le (Nat.cast_nonneg _)) hepos.le
      have h1 := mul_le_mul_of_nonneg_left (Nat.floor_le h0) hepos.le
      have h2 := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (σ * n / e)) hepos
      have h3 : (e : ℝ) * (σ * n / e) = σ * n := by field_simp
      rw [abs_le]
      constructor <;> nlinarith)
  have hfix' : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧
      e ∣ leastPositive (S n) ∧ e ∣ y n ∧ ∑ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ D n := by
    filter_upwards [hfix, hbound] with n hn hbn
    obtain ⟨-, hx0, hxS, hdvd, -⟩ := hn
    refine ⟨hx0, hxS, hdvd, ⟨_, hydef n⟩, ?_⟩
    rw [hDdef n]
    apply Nat.le_floor
    rw [le_div_iff₀ hepos]
    linarith
  have hT' : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (a + (t - a))) := by
    convert hT using 2
    ring
  have htail := Row3.fiber_tail he hl hT' hP.scale hy hD hfix' (q := h - 2 * g) hg
    (by rw [Nat.add_sub_cancel' hgh]; exact hH)
  rwa [Nat.add_sub_cancel' hgh] at htail

private theorem transitionNine_ranks : ∀ (e : Fin 64) (j : Fin 9),
    0 < e.val → ¬ e.val ∣ 4620 → 9 * j.val + 2 ≤ e.val + 9 →
    845411 * e.val < 6342000 * j.val → (e.val, j.val) = (13, 2) ∨ (e.val, j.val) = (29, 4) := by
  decide +kernel

private theorem thirteen_normalize (b : Fin 13) (hb : 0 < b.val) :
    ∃ u : Fin 13, u.val.Coprime 13 ∧ (u.val * b.val) % 13 = 1 := by
  revert b
  decide +kernel

private theorem thirteen_shortHeight {h : ℕ} (h₂ : 2 ≤ h) (h₄ : h < 4) :
    ((height transitionThirteen h).val : ℝ) = (h : ℝ) * (27013 / 230000) := by
  have hq : (height transitionThirteen h).val = (h : ℚ) * (27013 / 230000) := by
    interval_cases h <;> decide +kernel
  simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using
    congrArg (fun q : ℚ => (q : ℝ)) hq

private theorem thirteen_longHeight {h : ℕ} (h₄ : 4 ≤ h) (h₁₃ : h ≤ 13) :
    (h : ℝ) * (8858157 / 115000000) < (height transitionThirteen h).val := by
  have hq : (h : ℚ) * (8858157 / 115000000) < (height transitionThirteen h).val := by
    interval_cases h <;> decide +kernel
  simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using
    (Rat.cast_lt (K := ℝ)).mpr hq

/-- The normalized pair at order thirteen has a checked width for each allowed support. -/
private theorem transitionThirteen_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {b : ZMod 13} {B : Finset (ZMod 13)}
    (hP : StandingProfile U S P a) (ha : 623 / 10000 ≤ a) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b)
    (hj : B.card = 2) (hB₀ : 0 ∈ B) (hmiss : b ∉ 9 • B)
    (htails : ∀ h, 2 ≤ h → h ≤ 13 → ∀ r ∈ sumFinset (fun _ : Fin h => B),
      ProfileTail U S 1 r (height transitionThirteen h).val) :
    P (7 / 23) ≤ 3 / 55 := by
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
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData (s := (transitionThirteen.cutoff.val : ℝ)) hP
    (by norm_num [transitionThirteen, NQ.val_ofFrac]) (by decide : 0 < 13) hv
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows transitionThirteen [0, r] w :=
    pure_widthRows_of_tails D hP hv (by norm_num [transitionThirteen, NQ.val_ofFrac]; exact ha)
      (by norm_num [transitionThirteen, NQ.val_ofFrac]) (by decide) (by decide) htarget ht
  have hsub : insert 0 E ⊆ Finset.range 13 := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_range.mpr (by decide)
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hj)).2
  have hsum : ((List.range 13).map w).sum = 13 * P transitionThirteen.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ j ∈ insert 0 E, w j := (Finset.sum_subset hsub fun j _ hj =>
        ite_eq_right (fun h => hj (Finset.mem_insert.mpr h))).symm
      _ = ∑ j ∈ insert 0 E, D.mass j := Finset.sum_congr rfl fun j hj =>
        ite_eq_left (Finset.mem_insert.mp hj)
      _ = _ := D.total.symm
  have h := supportScore_sound hrow hw
  change ((List.range 13).map w).sum ≤ _ at h
  rw [hsum] at h
  norm_num [transitionThirteen, NQ.val_ofFrac] at h
  linarith

/-- The fourth window has mass at most `59a/500` in the left upper transition. -/
theorem leftTransitionNine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) (ha : 623 / 10000 ≤ a) (ha' : a ≤ 8 / 125)
    (hex : bound s < P s) :
    windowMass P a (s - 3 * a) ≤ 59 / 500 * a := by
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
  have hex' : 3 / 55 < P (7 / 23) := by
    have hm := profile_monotone hP.toIsProfile hr
    unfold bound at hex
    linarith
  let σ : ℝ := (B.card : ℝ) * (t - a) - e * (59 / 500 * a)
  have hgap : B.card * (t - a) - e * windowMass P a t < σ := by
    dsimp [σ]
    have h := mul_lt_mul_of_pos_left hviol' he'
    linarith
  rcases hrs with h | h
  · obtain ⟨rfl, hj⟩ := Prod.mk.inj h
    have hj' : (B.card : ℝ) = 2 := by exact_mod_cast hj
    refine hex'.not_ge (transitionThirteen_score hP ha hb hj hB₀ hmiss fun k hk hk' r hr => ?_)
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
    linarith

end Erdos361.Row26
