module

public import Erdos361.UpperBound.Rows.Row26.LeftGrowthHoles
import Erdos361.Certificates.Row26Left.GrowthHolesData
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The reflected holes in the upper part of the surviving growth bracket

The residual parameter boxes use either direct physical holes, or holes transported back by
copies of the least positive element into the five last windows. The two doubled comparisons
and window growth then bound the total mass.
-/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared Certificates.Row26Left.GrowthHoles
open Certificates.LevBranches (levL levU)

private structure InBox (B : Box) (s a : ℝ) : Prop where
  cutoffLo : (B.sLo : ℝ) ≤ s
  cutoffHi : s ≤ B.sHi
  scaleLo : (B.aLo : ℝ) ≤ a
  scaleHi : a ≤ B.aHi

private theorem benchmark_cast (s : ℚ) : ((benchmark s : ℚ) : ℝ) = bound s := by
  norm_num [benchmark, bound, Rat.cast_sub, Rat.cast_div, Rat.cast_mul]

private theorem affine_bounds {B : Box} {s a b p : ℝ} (hbox : InBox B s a)
    (hscore : bound s < 7 * a / 8 + p) (hlo : a + p ≤ b) (hb : b ≤ s - 4 * a)
    (hU : levU 1 1 16 b a p ≤ 1) :
    (B.base : ℝ) ≤ a + p ∧ 0 ≤ b - a - p ∧ b - a - p ≤ B.deficit := by
  have hbase : (B.base : ℝ) ≤ a + p := by
    simp only [Box.base, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, benchmark_cast]
    unfold bound at hscore ⊢
    linarith only [hbox.cutoffLo, hbox.scaleLo, hscore]
  norm_num [levU] at hU
  refine ⟨hbase, by linarith only [hlo], ?_⟩
  simp only [Box.deficit, Rat.cast_min, Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
    Rat.cast_one, Rat.cast_ofNat]
  exact le_min (by linarith only [hbox.cutoffHi, hbox.scaleLo, hb, hbase])
    (by linarith only [hU, hbase])

private noncomputable def origin (s a : ℝ) : Option ℕ → ℝ
  | none => 0
  | some i => s - ((i : ℝ) + 1) * a

private theorem reflected_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {B : Box} {s a b p : ℝ} {slot : Option ℕ} {H : Hole}
    (hP : StandingProfile U S P a) (hfill : LeftUnitFills U S a b p) (ha : 0 < a)
    (hbox : InBox B s a) (hK : (B.base : ℝ) ≤ a + p) (hd : 0 ≤ b - a - p)
    (hD : b - a - p ≤ B.deficit) (hok : H.ok B slot = true)
    (hR₀ : 0 ≤ origin s a slot + (H.hi : ℝ)) :
    P (origin s a slot + (H.hi : ℝ)) = P (origin s a slot + (H.lo : ℝ)) := by
  let low : ℚ := slot.elim 0 fun i => B.shiftLo ((H.shift : ℚ) - i - 1)
  let high : ℚ := slot.elim 0 fun i => B.shiftHi ((H.shift : ℚ) - i - 1)
  have hcheck : 2 ≤ H.arity ∧ 0 < H.copies ∧ H.lo ≤ H.hi ∧
      B.reflectionLo H < low + H.lo ∧ high + H.hi < B.reflectionHi H :=
    of_decide_eq_true hok
  obtain ⟨hh, hg, hlu, hlow, hhigh⟩ := hcheck
  have hh' : (2 : ℝ) ≤ H.arity := by exact_mod_cast hh
  have hg' : (0 : ℝ) < H.copies := by exact_mod_cast hg
  have hr₀ : (0 : ℝ) ≤ B.deficit := hd.trans hD
  have hA₀ : (0 : ℝ) ≤ B.aHi := ha.le.trans hbox.scaleHi
  have hLL : levL 1 1 H.arity b a p ≤ (H.arity : ℝ) * B.aHi + 2 * B.deficit := by
    norm_num [levL]
    nlinarith only [mul_le_mul_of_nonneg_left hbox.scaleHi (Nat.cast_nonneg (α := ℝ) H.arity), hD]
  have hUU : (H.arity : ℝ) * B.base ≤ levU 1 1 H.arity b a p := by
    norm_num [levU]
    nlinarith only [mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) H.arity),
      mul_nonneg (sub_nonneg.mpr hh') hd]
  let j : ℕ := slot.elim 0 fun _ => H.shift
  have hshift : (low : ℝ) ≤ origin s a slot + (j : ℝ) * a ∧
      origin s a slot + (j : ℝ) * a ≤ (high : ℝ) := by
    cases slot with
    | none => simp [low, high, origin, j]
    | some i =>
      let q : ℝ := (H.shift : ℝ) - i - 1
      have hlow' : min (q * (B.aLo : ℝ)) (q * (B.aHi : ℝ)) ≤ q * a := by
        rcases le_total 0 q with hq | hq
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hbox.scaleLo hq)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hbox.scaleHi hq)
      have hhigh' : q * a ≤ max (q * (B.aLo : ℝ)) (q * (B.aHi : ℝ)) := by
        rcases le_total 0 q with hq | hq
        · exact (mul_le_mul_of_nonneg_left hbox.scaleHi hq).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hbox.scaleLo hq).trans (le_max_left _ _)
      have hshift : origin s a (some i) + (j : ℝ) * a = s + q * a := by
        simp only [origin, j, Option.elim, q]
        ring
      rw [hshift]
      change ((B.shiftLo ((H.shift : ℚ) - i - 1) : ℚ) : ℝ) ≤ s + q * a ∧
        s + q * a ≤ (B.shiftHi ((H.shift : ℚ) - i - 1) : ℝ)
      simpa only [Box.shiftLo, Box.shiftHi, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast,
        Rat.cast_one, Rat.cast_min, Rat.cast_max, Rat.cast_mul, q] using
        And.intro (add_le_add hbox.cutoffLo hlow') (add_le_add hbox.cutoffHi hhigh')
  let u := origin s a slot + (H.lo : ℝ)
  let v := origin s a slot + (H.hi : ℝ)
  have hlow' : (B.reflectionLo H : ℝ) < (low : ℝ) + H.lo := by exact_mod_cast hlow
  have hhigh' : (high : ℝ) + H.hi < (B.reflectionHi H : ℝ) := by exact_mod_cast hhigh
  have hl : (B.reflectionLo H : ℝ) < u + (j : ℝ) * a := by
    dsimp [u]
    linarith only [hlow', hshift.1]
  have hr : v + (j : ℝ) * a < (B.reflectionHi H : ℝ) := by
    dsimp [v]
    linarith only [hhigh', hshift.2]
  let L := ((B.reflectionLo H : ℝ) + (u + j * a)) / 2
  let R := ((B.reflectionHi H : ℝ) + (v + j * a)) / 2
  have hL : (B.reflectionLo H : ℝ) < L := by dsimp [L]; linarith only [hl]
  have hR : R < (B.reflectionHi H : ℝ) := by dsimp [R]; linarith only [hr]
  have hLc : 1 - (H.arity : ℝ) * B.base < H.copies * L := by
    rw [mul_comm (H.copies : ℝ) L]
    apply (div_lt_iff₀ hg').mp
    simpa only [Box.reflectionLo, Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_one] using hL
  have hRc : (H.copies : ℝ) * R < 1 - (H.arity * B.aHi + 2 * B.deficit) := by
    rw [mul_comm]
    apply (lt_div_iff₀ hg').mp
    simpa only [Box.reflectionHi, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using hR
  have hG : (H.copies : ℝ) * R ≤ 1 := by
    have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) H.arity) hA₀
    linarith only [h₀, hr₀, hRc]
  apply leftUnit_shifted_profile_eq (u := u) (v := v) (L := L) (R := R)
    (j := j) (g := H.copies) hP hfill ha
    (add_le_add_right (by exact_mod_cast hlu : (H.lo : ℝ) ≤ H.hi) _) hR₀
    (by dsimp [L]; linarith only [hl]) (by dsimp [R]; linarith only [hr]) hh hG
  · linarith only [hLL, hRc]
  · linarith only [hUU, hLc]

private theorem chain_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {B : Box} {s a b p : ℝ} (hP : StandingProfile U S P a)
    (hfill : LeftUnitFills U S a b p) (ha : 0 < a) (hbox : InBox B s a)
    (hK : (B.base : ℝ) ≤ a + p) (hd : 0 ≤ b - a - p) (hD : b - a - p ≤ B.deficit)
    (slot : Option ℕ) (right : ℚ) :
    ∀ (holes : List Hole) (left : ℚ), chain B slot right left holes = true →
      0 ≤ origin s a slot + (left : ℝ) →
      P (origin s a slot + (right : ℝ)) ≤
        P (origin s a slot + (left : ℝ)) + (remaining left right holes : ℝ) := by
  intro holes
  induction holes with
  | nil =>
    intro left hc _
    have hl : left ≤ right := of_decide_eq_true hc
    have hl' : (left : ℝ) ≤ right := by exact_mod_cast hl
    have h := profile_sub_le hP.toIsProfile
      (add_le_add_right hl' (origin s a slot))
    norm_num [remaining, Rat.cast_sub]
    linarith only [h]
  | cons H holes ih =>
    intro left hc hl
    have hc' : (decide (left ≤ H.lo) && H.ok B slot) = true ∧
        chain B slot right H.hi holes = true := Bool.and_eq_true_iff.mp hc
    obtain ⟨hstart, hcheck⟩ := Bool.and_eq_true_iff.mp hc'.1
    have hleft : left ≤ H.lo := of_decide_eq_true hstart
    have hmid : H.lo ≤ H.hi := by
      unfold Hole.ok at hcheck
      simp only [decide_eq_true_eq] at hcheck
      exact hcheck.2.2.1
    have hl' : (left : ℝ) ≤ H.lo := by exact_mod_cast hleft
    have hm' : (H.lo : ℝ) ≤ H.hi := by exact_mod_cast hmid
    have hright : 0 ≤ origin s a slot + (H.hi : ℝ) := by linarith only [hl, hl', hm']
    have h₁ := profile_sub_le hP.toIsProfile (add_le_add_right hl' (origin s a slot))
    have h₂ := reflected_eq hP hfill ha hbox hK hd hD hcheck hright
    have h₃ := ih H.hi hc'.2 hright
    simp only [remaining, List.map_cons, List.sum_cons, Hole.length,
      Rat.cast_sub, Rat.cast_add] at h₃ ⊢
    linarith only [h₁, h₂, h₃]

private theorem window_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {B : Box} {s a b p : ℝ} {i : ℕ} {holes : List Hole} (hi : i ≤ 4)
    (hP : StandingProfile U S P a) (hfill : LeftUnitFills U S a b p) (ha : 0 < a)
    (hbox : InBox B s a) (hlarge : 5 * a < s)
    (hK : (B.base : ℝ) ≤ a + p) (hd : 0 ≤ b - a - p) (hD : b - a - p ≤ B.deficit)
    (hc : chain B (some i) B.aHi (B.windowStart i) holes = true) :
    windowMass P a (s - (i : ℝ) * a) ≤ (remaining (B.windowStart i) B.aHi holes : ℝ) := by
  let t := s - ((i : ℝ) + 1) * a
  have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
  have ht : 0 ≤ t := by
    dsimp [t]
    nlinarith only [hlarge, mul_le_mul_of_nonneg_right hi' ha.le]
  have hstart : (B.windowStart i : ℝ) = max 0 (((i : ℝ) + 2) * B.aLo - B.sHi) := by
    simp only [Box.windowStart, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
  have h₀ : 0 ≤ t + (B.windowStart i : ℝ) := by rw [hstart]; linarith [le_max_left (0 : ℝ) (((i : ℝ) + 2) * B.aLo - B.sHi)]
  have hchain := chain_sound hP hfill ha hbox hK hd hD (some i) B.aHi holes
    (B.windowStart i) hc h₀
  change P (t + (B.aHi : ℝ)) ≤ P (t + (B.windowStart i : ℝ)) + _ at hchain
  have htop := profile_monotone hP.toIsProfile (add_le_add_right hbox.scaleHi t)
  have hbot : P (t + (B.windowStart i : ℝ)) ≤ P t := by
    rw [hstart]
    rcases le_total (((i : ℝ) + 2) * B.aLo - B.sHi) 0 with hneg | hpos
    · rw [max_eq_left hneg, add_zero]
    · rw [max_eq_right hpos, profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ?_]
      · exact profile_nonneg hP.toIsProfile _
      · have h := mul_le_mul_of_nonneg_left hbox.scaleLo (show (0 : ℝ) ≤ i + 2 by positivity)
        dsimp [t]
        nlinarith only [h, hbox.cutoffHi]
  unfold windowMass
  rw [show s - (i : ℝ) * a = t + a by dsimp [t]; ring, add_sub_cancel_right]
  linarith only [hchain, htop, hbot]

private theorem five_window_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} {hi z₀ z₁ z₂ z₃ z₄ : ℚ} (hP : StandingProfile U S P a)
    (ha : 119 / 2000 < a) (hs₁ : s ≤ 7 / 23) (hlarge : 5 * a < s) (hhi : a ≤ hi)
    (hpair : WindowPairCapUpTo P a s)
    (hgrow : 2 * windowMass P a (s - 3 * a) ≤ windowMass P a (2 * (s - 3 * a)))
    (h₀ : windowMass P a s ≤ z₀) (h₁ : windowMass P a (s - a) ≤ z₁)
    (h₂ : windowMass P a (s - 2 * a) ≤ z₂) (h₃ : windowMass P a (s - 3 * a) ≤ z₃)
    (h₄ : windowMass P a (s - 4 * a) ≤ z₄) :
    P s ≤ (windowCap hi z₀ z₁ z₂ z₃ z₄ : ℝ) := by
  have h02 := hpair s (s - 2 * a) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  have h11 := hpair (s - a) (s - a) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have h1w := hpair (s - a) (2 * (s - 3 * a)) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hz : P (s - 5 * a) = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)
  have hsum : P s = windowMass P a s + windowMass P a (s - a) + windowMass P a (s - 2 * a) +
      windowMass P a (s - 3 * a) + windowMass P a (s - 4 * a) := by
    unfold windowMass
    rw [show s - a - a = s - 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring,
      show s - 3 * a - a = s - 4 * a by ring, show s - 4 * a - a = s - 5 * a by ring, hz]
    ring
  let v : ℝ := min (z₁ : ℝ) ((hi : ℝ) / 4)
  have hv : windowMass P a (s - a) ≤ v :=
    le_min h₁ (by linarith only [h11, hhi])
  have hf : windowMass P a s + windowMass P a (s - 2 * a) ≤
      min ((hi : ℝ) / 2) ((z₀ : ℝ) + z₂) :=
    le_min (by linarith only [h02, hhi]) (by linarith only [h₀, h₂])
  have hh : windowMass P a (s - a) + windowMass P a (s - 3 * a) ≤
      min (v + z₃) ((hi : ℝ) / 4 + v / 2) :=
    le_min (by linarith only [hv, h₃]) (by linarith only [h1w, hgrow, hhi, hv])
  simp only [windowCap, Rat.cast_add, Rat.cast_min, Rat.cast_div, Rat.cast_ofNat]
  change P s ≤ min ((hi : ℝ) / 2) ((z₀ : ℝ) + z₂) +
    min (v + z₃) ((hi : ℝ) / 4 + v / 2) + z₄
  linarith only [hsum, hf, hh, h₄]

private theorem cover_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a b p : ℝ} (hP : StandingProfile U S P a) (hfill : LeftUnitFills U S a b p)
    (ha : 119 / 2000 < a) (hs₁ : s ≤ 7 / 23) (hlarge : 5 * a < s)
    (hpair : WindowPairCapUpTo P a s)
    (hgrow : 2 * windowMass P a (s - 3 * a) ≤ windowMass P a (2 * (s - 3 * a)))
    (hscore : bound s < 7 * a / 8 + p) (hlo : a + p ≤ b) (hb : b ≤ s - 4 * a)
    (hU : levU 1 1 16 b a p ≤ 1) :
    ∀ (tree : Node) (B : Box), InBox B s a → check tree B = true → P s ≤ bound s := by
  have ha₀ : 0 < a := by linarith only [ha]
  intro tree
  induction tree with
  | affine =>
    intro B hbox hc
    have h : B.deficit < 0 := of_decide_eq_true hc
    have h' : (B.deficit : ℝ) < 0 := by exact_mod_cast h
    have ⟨_, hd, hD⟩ := affine_bounds hbox hscore hlo hb hU
    exact (h'.not_ge (hd.trans hD)).elim
  | direct holes =>
    intro B hbox hc
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hK, hd, hD⟩ := affine_bounds hbox hscore hlo hb hU
    have hfloor : P (B.aLo : ℝ) = 0 := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ hbox.scaleLo
    have hleft : 0 ≤ (B.aLo : ℝ) := by
      have hguard : (0 : ℚ) ≤ B.aLo := hc.2.1
      exact_mod_cast hguard
    have hchain := chain_sound hP hfill ha₀ hbox hK hd hD none B.sHi holes B.aLo hc.1
      (by simpa only [origin, zero_add] using hleft)
    simp only [origin, zero_add, hfloor] at hchain
    have hcut := profile_monotone hP.toIsProfile hbox.cutoffHi
    have hscore' : (remaining B.aLo B.sHi holes : ℝ) ≤ bound (B.sLo : ℝ) := by
      rw [← benchmark_cast]
      exact_mod_cast hc.2.2
    unfold bound at hscore' ⊢
    linarith only [hchain, hcut, hscore', hbox.cutoffLo]
  | windows z₀ z₁ z₂ z₃ z₄ =>
    intro B hbox hc
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hc₀, hc₁⟩, hc₂⟩, hc₃⟩, hc₄⟩, hcap⟩ := hc
    obtain ⟨hK, hd, hD⟩ := affine_bounds hbox hscore hlo hb hU
    have h₀ := window_sound (by decide : 0 ≤ 4) hP hfill ha₀ hbox hlarge hK hd hD hc₀
    have h₁ := window_sound (by decide : 1 ≤ 4) hP hfill ha₀ hbox hlarge hK hd hD hc₁
    have h₂ := window_sound (by decide : 2 ≤ 4) hP hfill ha₀ hbox hlarge hK hd hD hc₂
    have h₃ := window_sound (by decide : 3 ≤ 4) hP hfill ha₀ hbox hlarge hK hd hD hc₃
    have h₄ := window_sound (by decide : 4 ≤ 4) hP hfill ha₀ hbox hlarge hK hd hD hc₄
    norm_num at h₀ h₁ h₂ h₃ h₄
    have h := five_window_score hP ha hs₁ hlarge hbox.scaleHi hpair hgrow h₀ h₁ h₂ h₃ h₄
    let rem := fun i => remaining (B.windowStart i) B.aHi
    have hcap' : (windowCap B.aHi (rem 0 z₀) (rem 1 z₁) (rem 2 z₂) (rem 3 z₃) (rem 4 z₄) : ℝ) ≤
        bound (B.sLo : ℝ) := by
      rw [← benchmark_cast]
      exact_mod_cast hcap
    dsimp [rem] at hcap'
    unfold bound at hcap' ⊢
    linarith only [h, hcap', hbox.cutoffLo]
  | splitCutoff lower upper ihl ihu =>
    intro B hbox hc
    obtain ⟨hc₀, hc₁⟩ := Bool.and_eq_true_iff.mp hc
    rcases le_total s (((B.sLo + B.sHi) / 2 : ℚ) : ℝ) with hm | hm
    · exact ihl (B.splitCutoff true) ⟨hbox.cutoffLo, hm, hbox.scaleLo, hbox.scaleHi⟩ hc₀
    · exact ihu (B.splitCutoff false) ⟨hm, hbox.cutoffHi, hbox.scaleLo, hbox.scaleHi⟩ hc₁
  | splitScale lower upper ihl ihu =>
    intro B hbox hc
    obtain ⟨hc₀, hc₁⟩ := Bool.and_eq_true_iff.mp hc
    rcases le_total a (((B.aLo + B.aHi) / 2 : ℚ) : ℝ) with hm | hm
    · exact ihl (B.splitScale true) ⟨hbox.cutoffLo, hbox.cutoffHi, hbox.scaleLo, hm⟩ hc₀
    · exact ihu (B.splitScale false) ⟨hbox.cutoffLo, hbox.cutoffHi, hm, hbox.scaleHi⟩ hc₁

/-- The remaining boxes close the unit-step growth bracket. -/
theorem leftGrowthUnit_upper {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) :
    LeftGrowthUnitDonor s (119 / 2000) := by
  intro U S P a b hP _ ha htop hlarge _ hpair hgrow hscore hlo _ hb hU _ hfill
  have hbox : InBox region s a := by
    constructor <;> norm_num [region, Rat.cast_div, Rat.cast_ofNat] <;>
      first | exact hs₀ | exact hs₁ | exact ha.le | exact htop.le
  exact cover_sound hP hfill ha hs₁ hlarge hpair hgrow hscore hlo hb hU cover region hbox cover_ok

/-- The left growth scale strip holds on all multiples of 4620. -/
theorem growth {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) (91 / 1650) (623 / 10000) :=
  growth_of_donor hs₀ hs₁ (leftGrowthDonor_of_unit hs₀ hs₁
    (unit_growth_of_upper hs₀ hs₁ (leftGrowthUnit_upper hs₀ hs₁)))

end Erdos361.Row26
