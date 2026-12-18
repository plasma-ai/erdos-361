module

public import Erdos361.Exact.TenSideMidData
public import Erdos361.UpperBound.Rows.Row26.LeftGrowthHoles
import all Erdos361.UpperBound.Rows.Row26.LeftGrowthUpper
import Erdos361.Certificates.Row26Left.GrowthHolesData
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict bounds from the reflected holes on the upper growth boxes -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared Row26 Certificates.Row26Left.GrowthHoles
open Certificates.LevBranches (levU)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a b p : ℝ}

/-- The bounds on the donor span remain valid with weak mass inequality. -/
private theorem upper_affine {B : Box} (hbox : InBox B s a)
    (hscore : bound s ≤ 7 * a / 8 + p) (hlo : a + p ≤ b) (hb : b ≤ s - 4 * a)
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

/-- The strict right inequality in the certificate lets a hole
extend beyond its listed endpoint. -/
private theorem upper_extend {B : Box} {slot : Option ℕ} {H : Hole} (hc : H.ok B slot = true) :
    ∃ r : ℚ, H.hi < r ∧ ({H with hi := r} : Hole).ok B slot = true := by
  let low : ℚ := slot.elim 0 fun i => B.shiftLo ((H.shift : ℚ) - i - 1)
  let high : ℚ := slot.elim 0 fun i => B.shiftHi ((H.shift : ℚ) - i - 1)
  have h : 2 ≤ H.arity ∧ 0 < H.copies ∧ H.lo ≤ H.hi ∧
      B.reflectionLo H < low + H.lo ∧ high + H.hi < B.reflectionHi H :=
    of_decide_eq_true hc
  obtain ⟨r, hr, hr'⟩ := exists_between (show H.hi < B.reflectionHi H - high by
    linarith only [h.2.2.2.2])
  refine ⟨r, hr, ?_⟩
  unfold Hole.ok
  exact decide_eq_true ⟨h.1, h.2.1, h.2.2.1.trans hr.le, h.2.2.2.1,
    show high + r < B.reflectionHi H by linarith only [hr']⟩

/-- If the profile vanishes on a right neighborhood of the left
endpoint, a positive mass costs strictly less than the remaining
length. A hole starting at the endpoint propagates the neighborhood. -/
private theorem upper_chain {B : Box} (hP : StandingProfile U S P a)
    (hfill : LeftUnitFills U S a b p) (ha : 0 < a) (hbox : InBox B s a)
    (hK : (B.base : ℝ) ≤ a + p) (hd : 0 ≤ b - a - p) (hD : b - a - p ≤ B.deficit)
    (slot : Option ℕ) (right : ℚ) (hp : 0 < P (origin s a slot + (right : ℝ))) :
    ∀ (holes : List Hole) (left : ℚ), chain B slot right left holes = true →
      0 ≤ origin s a slot + (left : ℝ) →
      (∃ x : ℝ, origin s a slot + (left : ℝ) < x ∧ P x = 0) →
      P (origin s a slot + (right : ℝ)) < (remaining left right holes : ℝ) := by
  intro holes
  induction holes with
  | nil =>
    rintro left _ _ ⟨x, hx, hz⟩
    have hxr : x ≤ origin s a slot + (right : ℝ) := by
      by_contra! h
      linarith only [hz, hp, profile_monotone hP.toIsProfile h.le]
    norm_num [remaining, Rat.cast_sub]
    linarith only [profile_sub_le hP.toIsProfile hxr, hx, hz]
  | cons H holes ih =>
    rintro left hc hl ⟨x, hx, hz⟩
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
    simp only [remaining, List.map_cons, List.sum_cons, Hole.length, Rat.cast_sub, Rat.cast_add]
    rcases hleft.eq_or_lt with rfl | hlt
    · obtain ⟨r, hr, hr'⟩ := upper_extend hcheck
      have hr'' : (H.hi : ℝ) < r := by exact_mod_cast hr
      have he : P (origin s a slot + (r : ℝ)) = P (origin s a slot + (H.lo : ℝ)) :=
        reflected_eq hP hfill ha hbox hK hd hD hr' (by
          change 0 ≤ origin s a slot + (r : ℝ)
          linarith only [hright, hr''])
      have hz' : P (origin s a slot + (r : ℝ)) = 0 := by
        linarith only [he, hz, profile_monotone hP.toIsProfile hx.le,
          profile_nonneg hP.toIsProfile (origin s a slot + (H.lo : ℝ))]
      have h := ih H.hi hc'.2 hright
        ⟨origin s a slot + (r : ℝ), by linarith only [hr''], hz'⟩
      simp only [remaining, Rat.cast_sub] at h
      linarith only [h]
    · have hlt' : (left : ℝ) < H.lo := by exact_mod_cast hlt
      have h₁ : P (origin s a slot + (H.lo : ℝ)) < (H.lo : ℝ) - left := by
        rcases le_total x (origin s a slot + (H.lo : ℝ)) with he | he
        · linarith only [profile_sub_le hP.toIsProfile he, hx, hz]
        · linarith only [profile_monotone hP.toIsProfile he, hz, hlt']
      have h₂ := reflected_eq hP hfill ha hbox hK hd hD hcheck hright
      have h₃ := chain_sound hP hfill ha hbox hK hd hD slot right holes H.hi hc'.2 hright
      simp only [remaining, Rat.cast_sub] at h₃
      linarith only [h₁, h₂, h₃]

/-- The last window begins below a, with a nonzero mass after a.
Its left margin gives a strict saving in the window total. -/
private theorem upper_last {B : Box} (hP : StandingProfile U S P a)
    (hfill : LeftUnitFills U S a b p) (hbox : InBox B s a)
    (ha : 119 / 2000 < a) (hs : s ≤ 7 / 23) (hlarge : 5 * a < s)
    (hleft : (B.aLo : ℝ) < a) (hp : 0 < P (s - 4 * a))
    (hK : (B.base : ℝ) ≤ a + p) (hd : 0 ≤ b - a - p) (hD : b - a - p ≤ B.deficit)
    {holes : List Hole} (hc : chain B (some 4) B.aHi (B.windowStart 4) holes = true) :
    windowMass P a (s - 4 * a) < (remaining (B.windowStart 4) B.aHi holes : ℝ) := by
  have hstart : (B.windowStart 4 : ℝ) = max (0 : ℝ) (6 * (B.aLo : ℝ) - (B.sHi : ℝ)) := by
    norm_num [Box.windowStart, Rat.cast_max, Rat.cast_sub, Rat.cast_mul]
  have ho : origin s a (some 4) = s - 5 * a := by norm_num [origin]
  have htop : s - 4 * a ≤ origin s a (some 4) + (B.aHi : ℝ) := by
    linarith only [ho, hbox.scaleHi]
  have hwidth : origin s a (some 4) + (B.windowStart 4 : ℝ) < a := by
    rw [ho, hstart, ← lt_sub_iff_add_lt']
    exact max_lt (by linarith only [ha, hs]) (by linarith only [hleft, hbox.cutoffHi])
  have hpos : 0 ≤ origin s a (some 4) + (B.windowStart 4 : ℝ) := by
    rw [ho, hstart]
    exact add_nonneg (by linarith only [hlarge]) (le_max_left _ _)
  have h := upper_chain hP hfill (by linarith) hbox hK hd hD (some 4) B.aHi
    (hp.trans_le (profile_monotone hP.toIsProfile htop)) holes _ hc hpos
    ⟨a, hwidth, profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl⟩
  unfold windowMass
  exact lt_of_le_of_lt ((sub_le_self _ (profile_nonneg hP.toIsProfile _)).trans
    (profile_monotone hP.toIsProfile htop)) h

/-- A point on a shared scale boundary belongs to the lower box,
so the open left scale margin survives every split. -/
private theorem upper_cover (D : TenSideMidRamp U S P a s)
    (hs : s ≤ 7 / 23) (ha : 119 / 2000 < a) (htop : a < 596 / 9867)
    (hlarge : 5 * a < s)
    (hgrow : 2 * windowMass P a (s - 3 * a) ≤ windowMass P a (2 * (s - 3 * a)))
    (hscore : bound s ≤ 7 * a / 8 + P (s - 4 * a))
    (hlo : a + P (s - 4 * a) ≤ b) (hb : b ≤ s - 4 * a)
    (hU : levU 1 1 16 b a (P (s - 4 * a)) ≤ 1)
    (hfill : LeftUnitFills U S a b (P (s - 4 * a))) :
    ∀ (tree : Node) (B : Box), InBox B s a → (B.aLo : ℝ) < a → check tree B = true → False := by
  have ha₀ : 0 < a := by linarith only [ha]
  have hpair : WindowPairCapUpTo P a s := fun u v hu _ hv _ => D.hp u v hu hv
  have hm : P s = bound s := D.hm
  intro tree
  induction tree with
  | affine =>
    intro B hbox _ hc
    have h : B.deficit < 0 := of_decide_eq_true hc
    have h' : (B.deficit : ℝ) < 0 := by exact_mod_cast h
    have ⟨_, hd, hD⟩ := upper_affine hbox hscore hlo hb hU
    exact h'.not_ge (hd.trans hD)
  | direct holes =>
    intro B hbox hleft hc
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hK, hd, hD⟩ := upper_affine hbox hscore hlo hb hU
    have hlow : 0 ≤ (B.aLo : ℝ) := by
      have hguard : (0 : ℚ) ≤ B.aLo := hc.2.1
      exact_mod_cast hguard
    have hcut := profile_monotone D.hP.toIsProfile hbox.cutoffHi
    have hp : 0 < P (origin s a none + (B.sHi : ℝ)) := by
      simp only [origin, zero_add]
      linarith only [D.hm, D.hl, hcut]
    have hchain := upper_chain D.hP hfill ha₀ hbox hK hd hD none B.sHi hp holes B.aLo hc.1
      (by simpa only [origin, zero_add] using hlow)
      ⟨a, by simpa only [origin, zero_add] using hleft,
        profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl⟩
    simp only [origin, zero_add] at hchain
    have hcap : (remaining B.aLo B.sHi holes : ℝ) ≤ bound (B.sLo : ℝ) := by
      rw [← benchmark_cast]
      exact_mod_cast hc.2.2
    unfold bound at hm hcap
    linarith only [hchain, hcut, hcap, hm, hbox.cutoffLo]
  | windows z₀ z₁ z₂ z₃ z₄ =>
    intro B hbox hleft hc
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hc₀, hc₁⟩, hc₂⟩, hc₃⟩, hc₄⟩, hcap⟩ := hc
    obtain ⟨hK, hd, hD⟩ := upper_affine hbox hscore hlo hb hU
    have h₀ := window_sound (by decide : 0 ≤ 4) D.hP hfill ha₀ hbox hlarge hK hd hD hc₀
    have h₁ := window_sound (by decide : 1 ≤ 4) D.hP hfill ha₀ hbox hlarge hK hd hD hc₁
    have h₂ := window_sound (by decide : 2 ≤ 4) D.hP hfill ha₀ hbox hlarge hK hd hD hc₂
    have h₃ := window_sound (by decide : 3 ≤ 4) D.hP hfill ha₀ hbox hlarge hK hd hD hc₃
    have hp : 0 < P (s - 4 * a) := by
      unfold bound at hscore
      linarith only [D.hl, htop, hscore]
    have h₄ := upper_last D.hP hfill hbox ha hs hlarge hleft hp hK hd hD hc₄
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h₄
    norm_num at h₀ h₁ h₂ h₃
    have h := five_window_score D.hP ha hs hlarge hbox.scaleHi hpair hgrow h₀ h₁ h₂ h₃ hq.le
    let rem := fun i => remaining (B.windowStart i) B.aHi
    have hcap' : (windowCap B.aHi (rem 0 z₀) (rem 1 z₁) (rem 2 z₂) (rem 3 z₃) (rem 4 z₄) : ℝ) ≤
        bound (B.sLo : ℝ) := by
      rw [← benchmark_cast]
      exact_mod_cast hcap
    dsimp [rem] at hcap'
    simp only [windowCap, Rat.cast_add] at h hcap'
    unfold bound at hm hcap'
    linarith only [h, hq', hcap', hm, hbox.cutoffLo]
  | splitCutoff lower upper ihl ihu =>
    intro B hbox hleft hc
    obtain ⟨hc₀, hc₁⟩ := Bool.and_eq_true_iff.mp hc
    rcases le_total s (((B.sLo + B.sHi) / 2 : ℚ) : ℝ) with h | h
    · exact ihl (B.splitCutoff true) ⟨hbox.cutoffLo, h, hbox.scaleLo, hbox.scaleHi⟩ hleft hc₀
    · exact ihu (B.splitCutoff false) ⟨h, hbox.cutoffHi, hbox.scaleLo, hbox.scaleHi⟩ hleft hc₁
  | splitScale lower upper ihl ihu =>
    intro B hbox hleft hc
    obtain ⟨hc₀, hc₁⟩ := Bool.and_eq_true_iff.mp hc
    rcases le_or_gt a (((B.aLo + B.aHi) / 2 : ℚ) : ℝ) with h | h
    · exact ihl (B.splitScale true) ⟨hbox.cutoffLo, hbox.cutoffHi, hbox.scaleLo, h⟩ hleft hc₀
    · exact ihu (B.splitScale false) ⟨hbox.cutoffLo, hbox.cutoffHi, h.le, hbox.scaleHi⟩ h hc₁

/-- Even with equality in the initial score, the upper part of
the unit-step growth bracket cannot attain the ramp bound. -/
theorem ten_side_mid_upper (D : TenSideMidRamp U S P a s)
    (hs : s ≤ 7 / 23) (ha : 119 / 2000 < a) (htop : a < 596 / 9867)
    (hlarge : 5 * a < s)
    (hgrow : 2 * windowMass P a (s - 3 * a) ≤ windowMass P a (2 * (s - 3 * a)))
    (hscore : Row26.bound s ≤ 7 * a / 8 + P (s - 4 * a)) {b : ℝ}
    (hlo : a + P (s - 4 * a) ≤ b) (hb : b ≤ s - 4 * a)
    (hU : levU 1 1 16 b a (P (s - 4 * a)) ≤ 1)
    (hfill : Row26.LeftUnitFills U S a b (P (s - 4 * a))) : False := by
  have hbox : InBox region s a := by
    constructor <;> norm_num [region, Rat.cast_div, Rat.cast_ofNat] <;>
      first | exact D.hl | exact hs | exact ha.le | exact htop.le
  have hleft : (region.aLo : ℝ) < a := by norm_num [region]; exact ha
  exact upper_cover D hs ha htop hlarge hgrow hscore hlo hb hU hfill cover region hbox hleft cover_ok

end Erdos361.Reciprocal
