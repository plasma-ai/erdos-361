module

public import Erdos361.Certificates.T4Generator.Ledgers
public import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Rows.Row19.Ledgers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict cutoff cover for the intermediate scales of row 19

On each scale slab, the run collars form a chain in the cutoff. A weak
benchmark gives an open collar and a strict benchmark gives a closed
one. Two consecutive collars may just touch if either is closed.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.T4Generator

namespace FourthElevenCover

private def strictWhen (strict : Bool) (x y : ℝ) : Prop :=
  if strict then x < y else x ≤ y

private def checkLE (strict : Bool) (x y : NQ) : Bool :=
  if strict then NQ.lt x y else NQ.le x y

private theorem checkLE_sound {c : Bool} {x y : NQ} (h : checkLE c x y = true) :
    strictWhen c x.val y.val := by
  cases c
  · exact cast_le (a := x) (b := y) h
  · change (x.val : ℝ) < y.val
    change NQ.lt x y = true at h
    exact_mod_cast (NQ.lt_iff _ _).mp h

/-- The flag on each rectangle says whether its cutoff interval is closed. -/
private def chain (lo hi : NQ) : List (Bool × Rect) → NQ → Bool → Bool
  | [], reach, closed => checkLE (!closed) (NQ.ofFrac 19 80) reach
  | (c, R) :: rs, reach, closed =>
    NQ.le R.aLo lo && NQ.le hi R.aHi && checkLE (!(closed || c)) R.sLo reach &&
      chain lo hi rs R.sHi c

private theorem chain_sound {lo hi : NQ} {s a : ℝ} (hlo : (lo.val : ℝ) ≤ a)
    (hhi : a ≤ hi.val) (hs : s ≤ 19 / 80) :
    ∀ (rs : List (Bool × Rect)) (reach : NQ) (closed : Bool),
      strictWhen closed reach.val s → chain lo hi rs reach closed = true →
      ∃ p ∈ rs, (p.2.aLo.val : ℝ) ≤ a ∧ a ≤ p.2.aHi.val ∧
        strictWhen (!p.1) p.2.sLo.val s ∧ strictWhen (!p.1) s p.2.sHi.val := by
  intro rs
  induction rs with
  | nil =>
    intro reach closed hreach hcov
    simp only [chain] at hcov
    have he := checkLE_sound hcov
    cases closed <;> norm_num [strictWhen, NQ.val_ofFrac] at he hreach <;> linarith
  | cons p rs ih =>
    obtain ⟨c, R⟩ := p
    intro reach closed hreach hcov
    simp only [chain, Bool.and_eq_true] at hcov
    obtain ⟨⟨⟨hal, hah⟩, hjoin⟩, hrest⟩ := hcov
    have hl : strictWhen (!c) R.sLo.val s := by
      have he := checkLE_sound hjoin
      cases closed <;> cases c
      · exact lt_of_lt_of_le he hreach
      · exact le_trans he hreach
      · exact lt_of_le_of_lt he hreach
      · exact le_of_lt (lt_of_le_of_lt he hreach)
    by_cases hr : strictWhen (!c) s R.sHi.val
    · exact ⟨(c, R), List.mem_cons_self, (cast_le hal).trans hlo,
        hhi.trans (cast_le hah), hl, hr⟩
    have hnext : strictWhen c R.sHi.val s := by
      cases c <;> simp [strictWhen] at hr ⊢ <;> assumption
    obtain ⟨p, hp, h⟩ := ih _ _ hnext hrest
    exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

private def collar (r : Run) : Rect :=
  ⟨rampInv r.benchmark, collarEnd r.cutoff r.benchmark, r.low, r.high⟩

private theorem collar_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) {r : Run}
    (hb : belowRamp r = true) (c : Bool)
    (hv : strictWhen c (P r.cutoff.val) r.benchmark.val)
    (hl : strictWhen (!c) (collar r).sLo.val s)
    (hu : strictWhen (!c) s (collar r).sHi.val) :
    P s < (3 * s - 3 / 10) / 11 := by
  simp only [collar, Row19.cast_rampInv, Row19.cast_collarEnd hb] at hl hu
  rcases le_total s (r.cutoff.val : ℝ) with ht | ht
  · have hm := Shared.profile_monotone hP.toIsProfile ht
    cases c <;> simp [strictWhen] at hv hl <;> linarith only [hm, hv, hl]
  · have hm := Shared.profile_sub_le hP.toIsProfile ht
    cases c <;> simp [strictWhen] at hv hu <;> linarith only [hm, hv, hu]

private def strictRuns : List Run := [leftCollar0, leftCollar1, leftCollarRepair0, middle10]

private theorem strict_below : strictRuns.all belowRamp = true := by
  simp only [strictRuns, List.all_cons, List.all_nil, leftCollar0_below, leftCollar1_below,
    leftCollarRepair0_below, middle10_below, Bool.and_self]

private def refined : List Rect := [
  ⟨NQ.ofFrac 5 22, NQ.ofFrac 19 80, NQ.ofFrac 23 625, NQ.ofFrac 61 1620⟩,
  ⟨NQ.ofFrac 229 1000, NQ.ofFrac 19 80, NQ.ofFrac 23 625, NQ.ofFrac 341 9000⟩,
  ⟨NQ.ofFrac 667 2860, NQ.ofFrac 19 80, NQ.ofFrac 23 625, NQ.ofFrac 1 26⟩,
  ⟨NQ.ofFrac 1343 5720, NQ.ofFrac 19 80, NQ.ofFrac 23 625, NQ.ofFrac 181 4680⟩]

private theorem refined_ok : refined.all refinedOK = true := by decide +kernel

private def boxes : List (Bool × Rect) :=
  ledgerRuns.map (fun r => (false, collar r)) ++
    (strictRuns.map (fun r => (true, collar r)) ++
      (sixfoldRect :: refined).map (fun R => (true, R)))

/-- Scale slabs with cutoff chains. Indices 0–66 are open collars, 67–70
closed collars, 71 the sixfold rectangle and 72–75 the refined rectangles. -/
private def slabs : List Slab := [
  ⟨⟨23, 624⟩, ⟨2419, 64999⟩, [67, 8, 17, 24, 0, 72]⟩,
  ⟨⟨2419, 64999⟩, ⟨973, 25999⟩, [67, 8, 17, 24, 0, 72]⟩,
  ⟨⟨973, 25999⟩, ⟨9757, 259999⟩, [67, 8, 17, 24, 0, 72]⟩,
  ⟨⟨9757, 259999⟩, ⟨341, 8999⟩, [67, 8, 17, 24, 0, 70, 73]⟩,
  ⟨⟨341, 8999⟩, ⟨1, 25⟩, [67, 8, 17, 24, 0, 70, 37, 38, 39, 43, 74]⟩,
  ⟨⟨1, 25⟩, ⟨181, 4679⟩, [67, 8, 17, 24, 0, 70, 36, 39, 43, 50, 75]⟩,
  ⟨⟨181, 4679⟩, ⟨7, 179⟩, [67, 8, 17, 24, 0, 70, 36, 42, 43, 50, 1, 4]⟩,
  ⟨⟨7, 179⟩, ⟨2, 50⟩, [67, 8, 17, 24, 0, 70, 36, 42, 46, 47, 50, 1, 4]⟩,
  ⟨⟨2, 50⟩, ⟨161, 4079⟩, [67, 8, 17, 24, 0, 70, 36, 42, 46, 47, 50, 3, 4]⟩,
  ⟨⟨161, 4079⟩, ⟨538317, 13599999⟩, [67, 8, 17, 24, 0, 70, 36, 42, 46, 47, 50, 2, 4]⟩,
  ⟨⟨538317, 13599999⟩, ⟨7421, 187199⟩, [67, 8, 17, 24, 0, 70, 36, 42, 46, 47, 52, 53, 2, 4]⟩,
  ⟨⟨7421, 187199⟩, ⟨581, 14399⟩, [67, 8, 17, 24, 0, 70, 36, 40, 46, 47, 52, 53, 2, 4]⟩,
  ⟨⟨581, 14399⟩, ⟨418691, 10199999⟩, [67, 8, 17, 24, 0, 70, 36, 40, 44, 52, 53, 2, 4]⟩,
  ⟨⟨418691, 10199999⟩, ⟨1577, 38399⟩, [67, 8, 17, 24, 0, 70, 36, 40, 44, 51, 2, 4]⟩,
  ⟨⟨1577, 38399⟩, ⟨817, 19199⟩, [67, 8, 17, 24, 0, 70, 36, 40, 44, 51, 2, 6, 7]⟩,
  ⟨⟨817, 19199⟩, ⟨2009, 44999⟩, [67, 8, 17, 24, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨2009, 44999⟩, ⟨5201287, 115199999⟩, [67, 11, 12, 17, 24, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨5201287, 115199999⟩, ⟨26117, 575999⟩, [69, 11, 12, 17, 24, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨26117, 575999⟩, ⟨13117, 287999⟩, [69, 13, 14, 17, 24, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨13117, 287999⟩, ⟨4401089, 95999999⟩, [69, 13, 14, 20, 21, 24, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨4401089, 95999999⟩, ⟨22099, 479999⟩, [68, 13, 14, 20, 21, 24, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨22099, 479999⟩, ⟨11099, 239999⟩, [68, 9, 20, 21, 24, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨11099, 239999⟩, ⟨18629, 399999⟩, [68, 9, 18, 24, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨18629, 399999⟩, ⟨1248143, 26399999⟩, [68, 9, 18, 27, 28, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨1248143, 26399999⟩, ⟨46207, 959999⟩, [68, 9, 18, 25, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨46207, 959999⟩, ⟨14063, 287999⟩, [68, 15, 16, 18, 25, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨14063, 287999⟩, ⟨7063, 143999⟩, [68, 10, 18, 25, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨7063, 143999⟩, ⟨130403, 2639999⟩, [68, 10, 22, 23, 25, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨130403, 2639999⟩, ⟨71639, 1439999⟩, [68, 10, 22, 23, 29, 30, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨71639, 1439999⟩, ⟨1322659, 26399999⟩, [68, 10, 19, 29, 30, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨1322659, 26399999⟩, ⟨55887, 1099999⟩, [68, 10, 19, 31, 32, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨55887, 1099999⟩, ⟨133, 2399⟩, [68, 10, 19, 26, 0, 70, 36, 40, 44, 51, 2, 5]⟩,
  ⟨⟨133, 2399⟩, ⟨539, 9599⟩, [68, 10, 19, 26, 0, 70, 36, 40, 48, 49, 51, 2, 5]⟩,
  ⟨⟨539, 9599⟩, ⟨5, 65⟩, [68, 10, 19, 26, 0, 70, 36, 40, 45, 51, 2, 5]⟩,
  ⟨⟨5, 65⟩, ⟨2, 24⟩, [68, 57, 58, 59, 60, 70, 36, 40, 45, 51, 2, 5]⟩,
  ⟨⟨2, 24⟩, ⟨49, 499⟩, [68, 57, 58, 59, 60, 64, 65, 66, 62, 63]⟩,
  ⟨⟨49, 499⟩, ⟨8500099, 86399999⟩, [71, 60, 64, 65, 66, 62, 63]⟩,
  ⟨⟨8500099, 86399999⟩, ⟨13, 131⟩, [71, 60, 64, 65, 66, 62, 63]⟩,
  ⟨⟨13, 131⟩, ⟨1, 9⟩, [71, 60, 64, 65, 66, 62, 63]⟩]

private def selected (b : Slab) : List (Bool × Rect) :=
  b.rects.filterMap fun i => boxes[i]?

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cover_ok :
    cutoffCover (NQ.ofFrac 1 10) slabs (NQ.ofFrac 23 625) = true ∧
    slabs.all (fun b => chain b.lo b.hi (selected b) (NQ.ofFrac 2 9) false) = true := by
  decide +kernel

end FourthElevenCover

open FourthElevenCover

/-- The four strict run bounds, the refined estimate and the sixfold estimate
give strict inequality throughout the intermediate scale range of row 19. -/
theorem fourth_profile_eleven_cover {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hs₀ : 2 / 9 ≤ s) (hs₁ : s ≤ 19 / 80) (ha₀ : 23 / 625 ≤ a) (ha₁ : a < 1 / 10)
    (h : ∀ r ∈ ledgerRuns, (r.low.val : ℝ) ≤ a → a ≤ r.high.val →
      P r.cutoff.val ≤ r.benchmark.val)
    (h' : ∀ r ∈ [leftCollar0, leftCollar1, leftCollarRepair0, middle10],
      (r.low.val : ℝ) ≤ a → a ≤ r.high.val → P r.cutoff.val < r.benchmark.val)
    (href : 5 / 22 ≤ s → a ≤ (11 * s + 11 / 20) / 81 → P s < (3 * s - 3 / 10) / 11)
    (hsix : 49 / 500 ≤ a → s ≤ 18629 / 82500 → P s < (3 * s - 3 / 10) / 11) :
    P s < (3 * s - 3 / 10) / 11 := by
  obtain ⟨b, hb, hlo, hhi⟩ := cutoffCover_sound (s := a) (finish := NQ.ofFrac 1 10)
    (by norm_num [NQ.val_ofFrac]; exact ha₁.le) slabs (NQ.ofFrac 23 625)
    (by norm_num [NQ.val_ofFrac]; exact ha₀) (by norm_num [NQ.val_ofFrac]) cover_ok.1
  obtain ⟨p, hp, hal, hah, hsl, hsh⟩ := chain_sound hlo hhi hs₁ (selected b) (NQ.ofFrac 2 9)
    false (by norm_num [strictWhen, NQ.val_ofFrac]; exact hs₀) (List.all_eq_true.mp cover_ok.2 b hb)
  have hmem : p ∈ boxes := by
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hp
    exact List.mem_of_getElem? hi
  simp only [boxes, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨R, hR, rfl⟩
  · have hb := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp ledgerRuns_ok r hr)).2
    exact collar_lt hP hb false (h r hr hal hah) hsl hsh
  · have hb := List.all_eq_true.mp strict_below r hr
    exact collar_lt hP hb true (h' r hr hal hah) hsl hsh
  · change (R.sLo.val : ℝ) ≤ s at hsl
    change s ≤ (R.sHi.val : ℝ) at hsh
    change a ≤ (R.aHi.val : ℝ) at hah
    change (R.aLo.val : ℝ) ≤ a at hal
    rcases List.mem_cons.mp hR with rfl | hr
    · norm_num [sixfoldRect, NQ.val_ofFrac] at hal hsh
      exact hsix hal hsh
    · have hr' := List.all_eq_true.mp refined_ok R hr
      simp only [refinedOK, Bool.and_eq_true] at hr'
      have e₁ := cast_le hr'.1.1.1
      have e₂ := cast_le hr'.2
      norm_num [NQ.val_ofFrac, NQ.val_divNat, NQ.val_add, NQ.val_nsmul] at e₁ e₂
      exact href (e₁.trans hsl) (by linarith only [hsl, hah, e₂])

end Erdos361.Reciprocal
