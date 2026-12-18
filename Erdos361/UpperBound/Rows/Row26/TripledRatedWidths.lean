module

public import Erdos361.UpperBound.Rows.Row26.TripledRatedEight
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.Certificates.Row26Left.RatedCover
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row26.TripledCores
import Erdos361.UpperBound.Rows.T5b.Widths
import Erdos361.UpperBound.Rows.T6.Order50Cover
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The four ordinary Row 26 width tables -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row26

open Shared A15 Certificates Certificates.MovingWidths Certificates.T6TripledWidths
open Certificates.Row26Left.RatedWidths (admits denominator numerator of_fifty of_known setting)

private def strengthIndex : TripledStrength → Fin 4
  | .full => 0
  | .nineTenths => 1
  | .fourFifths => 2
  | .threeQuarters => 3

private def ratedSetting (g : TripledStrength) (e : ℕ) : Setting :=
  setting (numerator (strengthIndex g)) (denominator (strengthIndex g)) e

private def baseHeight (strength : TripledStrength) (e k : ℕ) : ℚ :=
  if 1 ≤ (k : ℚ) * (2 * ratedFiber strength e - 2) then
    (k : ℚ) * (1 / 3 + (1 / 3 - ratedFiber strength e) * (7 / 250))
  else (k : ℚ) * (26 / 75)

private theorem order_facts (g : TripledStrength) :
    ∀ e : Fin 62, e.val ∈ g.orders →
      (e.val = 50 ∨ admits (strengthIndex g) e.val = true) ∧
      (11 / 36 ≤ ((ratedSetting g e.val).height 1).c0.val ∧
        ((ratedSetting g e.val).height 1).c0.val ≤ 26 / 75) ∧
      ((ratedSetting g e.val).height 2).c0.val ≤ 52 / 75 ∧
      ∀ k : Fin 4, 1 ≤ k.val →
        0 ≤ ((ratedSetting g e.val).height k.val).c0.val ∧
        ((ratedSetting g e.val).height k.val).c1.val = 0 ∧
        baseHeight g e.val k.val ≤ ((ratedSetting g e.val).height k.val).c0.val := by
  cases g <;> decide +kernel

private theorem height_cast {g : TripledStrength} {e k : ℕ} {s : ℝ}
    (he : e < 62) (he' : e ∈ g.orders) (hk₀ : 1 ≤ k) (hk₁ : k ≤ 3) :
    ((ratedSetting g e).height k).val s = ((ratedSetting g e).height k).c0.val := by
  have hf := (order_facts g ⟨e, he⟩ he').2.2.2 ⟨k, by omega⟩ hk₀
  simp only [Affine.val]
  have hzero : ((ratedSetting g e).height k).c1.val = 0 := hf.2.1
  rw [hzero, Rat.cast_zero, zero_mul, add_zero]

private theorem rated_height_le {g : TripledStrength} {e k : ℕ} {s : ℝ}
    (he : e < 62) (he' : e ∈ g.orders) (hk₀ : 1 ≤ k) (hk₁ : k ≤ 3) :
    ratedHeight g e k s (7 / 250) (1 / 25) ≤ ((ratedSetting g e).height k).val s := by
  have hf := (order_facts g ⟨e, he⟩ he').2.2.2 ⟨k, by omega⟩ hk₀
  have hl : (baseHeight g e k : ℝ) ≤ ((ratedSetting g e).height k).c0.val := by
    exact_mod_cast hf.2.2
  rw [height_cast he he' hk₀ hk₁]
  apply le_trans _ hl
  unfold ratedHeight baseHeight
  split_ifs with h
  · simp [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
  · simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by norm_num)) (Nat.cast_nonneg _)

private theorem normalize_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {e k u : ℕ}
    {B : Finset (ZMod e)} {L : List ℕ} {h : ℝ}
    (hB : T5b.coreSet e L = B.image ((u : ZMod e) * ·)) (hu : IsUnit (u : ZMod e))
    {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => T5b.coreSet e L))
    (htail : ∀ z ∈ sumFinset (fun _ : Fin k => B), ProfileTail U S (1 : ZMod e) z h) :
    ProfileTail U S (u : ZMod e) r h := by
  obtain ⟨f, hf, rfl⟩ := (mem_sumFinset_iff _ _).mp hr
  have h (i : Fin k) := Finset.mem_image.mp (hB ▸ hf i)
  choose g hg hgf using h
  have hsum := (mem_sumFinset_iff _ _).mpr ⟨g, hg, rfl⟩
  refine ProfileTail.transport (htail (∑ i, g i) hsum) le_rfl ?_
  intro z hz
  rw [one_mul]
  apply hu.mul_left_cancel
  rw [hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hgf i).symm

private theorem profile_le_of_rated_cert {g : TripledStrength} {e u : ℕ} {s a : ℝ}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {B : Finset (ZMod e)} {K : CoreCert}
    (hP : StandingProfile U S P a) (hK : coreOK (ratedSetting g e)
      Certificates.Row26Left.RatedWidths.start Certificates.Row26Left.RatedWidths.finish K = true)
    (he : 0 < e) (he₁ : e < 62) (he' : e ∈ g.orders) (hu : IsUnit (u : ZMod e))
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 7 / 250 ≤ a)
    (hzero : 0 ∈ K.support) (hB : T5b.coreSet e K.support = B.image ((u : ZMod e) * ·))
    (htarget : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = K.target)
    (htails : ∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k => B),
      ProfileTail U S (1 : ZMod e) r (ratedHeight g e k s (7 / 250) (1 / 25))) : P s ≤ bound s := by
  let st := ratedSetting g e
  have hlen : st.heights.length = 3 := rfl
  have hf := order_facts g ⟨e, he₁⟩ he'
  have h₁L : (11 / 36 : ℝ) ≤ (st.height 1).val s := by
    rw [height_cast he₁ he' le_rfl (by decide)]
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hf.2.1.1
  have h₁U : (st.height 1).val s ≤ 26 / 75 := by
    rw [height_cast he₁ he' le_rfl (by decide)]
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hf.2.1.2
  have h₂U : (st.height 2).val s ≤ 52 / 75 := by
    rw [height_cast he₁ he' (by decide) (by decide)]
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hf.2.2.1
  have hnonneg (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ st.heights.length) : 0 ≤ (st.height k).val s := by
    rw [hlen] at hk'
    rw [height_cast he₁ he' hk hk']
    exact_mod_cast (hf.2.2.2 ⟨k, by omega⟩ hk).1
  have h := T5b.profile_le_of_core (st := st) (u := u) hP hK hu htarget hzero
    (by simpa [Certificates.Row26Left.RatedWidths.start, NQ.val_ofFrac] using hs₀)
    (by simpa [Certificates.Row26Left.RatedWidths.finish, NQ.val_ofFrac] using hs₁)
    (by linarith) hnonneg (hs₁.trans h₁L)
    (by linarith only [hs₁, h₂U]) (by linarith only [hs₁, h₁U])
    (fun k hk hk' r hr => by
      rw [hlen] at hk'
      exact ProfileTail.transport (normalize_tails hB hu hr (htails k hk hk'))
        (rated_height_le he₁ he' hk hk') (fun _ h => h))
    (by simpa [st, ratedSetting, setting, Affine.val, SQ.val_ofNQ, SQ.val_ofNat, NQ.val_ofFrac] using ha₀)
    (by
      have ha := le_min ha₀ (show (7 / 250 : ℝ) ≤ s by linarith)
      norm_num [st, ratedSetting, setting, Affine.val, SQ.val_negate, SQ.val_ofNQ, SQ.val_ofNat, NQ.val_ofFrac]
      linarith only [ha])
  have hbench : st.bench.val s = (e : ℝ) * bound s := by
    norm_num [st, ratedSetting, setting, Affine.val, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac, bound]
    ring
  rw [hbench] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr he)

private theorem known_zero : knownKeys.all (fun key => key.support.contains 0) = true := by decide +kernel
private theorem fifty_zero : Certificates.T6Order50.cores.all (fun C => C.contains 0) = true := by decide +kernel

/-- The four ordinary width comparisons, including the extra full-rate orders 25 and 50. -/
theorem rated_ordinary {g : TripledStrength} {s : ℝ}
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) :
    ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ} {e : ℕ},
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
      7 / 250 ≤ a → (Q : RatedTripledPair U S P a t u g.rate e) → e ∈ g.orders →
      (Q.leftLabels + Q.rightLabels).card = (e + 1) / 3 →
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels),
        ProfileTail U S (1 : ZMod e) r (ratedHeight g e k s (7 / 250) (1 / 25))) → P s ≤ bound s := by
  intro U S P a t u e hP hclass ha Q he hcard htail
  let C := Q.leftLabels + Q.rightLabels
  have hC₀ : (0 : ZMod e) ∈ C :=
    Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  obtain ⟨n, hn, -, hn', -, -⟩ := (hclass.and Q.labels).exists
  have hmiss : Q.target ∉ C + C + C := Q.omits
  have haper : Aperiodic (C + C + C) := Q.aperiodic
  rcases (order_facts g ⟨e, Q.order_lt⟩ he).1 with h50 | hadmit
  · change e = 50 at h50
    subst e
    have hg : g = .full := by
      cases g with
      | full => rfl
      | nineTenths => exact ((by decide : 50 ∉ TripledStrength.nineTenths.orders) he).elim
      | fourFifths => exact ((by decide : 50 ∉ TripledStrength.fourFifths.orders) he).elim
      | threeQuarters => exact ((by decide : 50 ∉ TripledStrength.threeQuarters.orders) he).elim
    subst g
    have hmiss' : (n : ZMod 50) ∉ C + C + C := by rwa [hn']
    have hc : C.card = 17 := hcard
    obtain ⟨w, L, hw, hwb, hL, hC⟩ := T6.order50_cover_actual hn.1 hC₀ hc hmiss'
    obtain ⟨K, hb, hk, hK⟩ := of_fifty hL
    have hk₀ : 0 ∈ K.support := by
      rw [hk]
      exact List.contains_iff_mem.mp (List.all_eq_true.mp fifty_zero L hL)
    have hB : T5b.coreSet 50 K.support = C.image ((w.val : ZMod 50) * ·) := by
      rw [T5b.coreSet, hk, hC, Finset.image_image]
      apply Finset.image_congr
      intro x _
      change (((w * x).val : ℕ) : ZMod 50) = (w.val : ZMod 50) * x
      simp only [ZMod.natCast_zmod_val]
    have ht : ∀ᶠ n : ℕ in U, (w.val : ZMod 50) * (n : ZMod 50) = K.target := by
      filter_upwards [Q.labels] with m hm
      rw [ZMod.natCast_zmod_val, hm.2.1, ← hn', hb]
      exact hwb
    exact profile_le_of_rated_cert (g := .full) (e := 50) (u := w.val) (B := C)
      hP hK Q.order_pos Q.order_lt he
      (by simpa only [ZMod.natCast_zmod_val] using hw) hs₀ hs₁ ha hk₀ hB ht htail
  have hnorm : CoreListed e C Q.target := by
    by_cases h : e = 25
    · subst e
      exact core_listed_25 hcard hC₀ hmiss haper hn.1 hn'
    · have hmem : e ∈ tripledOrders := by
        cases g with
        | full =>
          change e ∈ insert 25 (insert 50 tripledOrders) at he
          have hne : e ≠ 50 := by
            intro h
            subst e
            norm_num [admits, strengthIndex, Row26Widths.orders] at hadmit
          simpa only [Finset.mem_insert, h, hne, false_or] using he
        | nineTenths => exact he
        | fourFifths => exact Finset.mem_of_mem_erase he
        | threeQuarters => exact Finset.mem_of_mem_erase he
      exact core_listed hmem hcard hC₀ hmiss haper hn.1 hn'
  obtain ⟨key, hkey, w, rfl, hw, hb, hB⟩ := hnorm
  obtain ⟨K, hk, hK', hK⟩ := of_known (strengthIndex g) hkey hadmit
  have hz : 0 ∈ K.support := by
    rw [hK']
    exact List.contains_iff_mem.mp (List.all_eq_true.mp known_zero key hkey)
  have ht : ∀ᶠ n : ℕ in U, (w : ZMod key.order) * (n : ZMod key.order) = K.target := by
    filter_upwards [Q.labels] with m hm
    rw [hm.2.1, hk, hb]
  have hset : T5b.coreSet key.order K.support = C.image ((w : ZMod key.order) * ·) := by
    simpa only [T5b.coreSet, hK'] using hB
  exact profile_le_of_rated_cert (g := g) (e := key.order) (u := w) (B := C)
    hP hK Q.order_pos Q.order_lt he hw hs₀ hs₁ ha hz hset ht htail

/-- The four rated comparisons on the complete Row 26 cutoff interval. -/
theorem rated_widths {g : TripledStrength} {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) :
    RatedWidths g s (7 / 250) (1 / 25) := by
  constructor
  · intro U S P a t u hP hclass ha hau _ hu Q
    have hpos : 0 < a := by linarith only [ha]
    rcases le_or_gt (179 / 500 : ℝ) (g.rate : ℝ) with hg | _
    · exact Q.profile_le_of_orderEight hP hclass hg hpos hau hs₀ hs₁ hu
    · have hrate : 71 / 200 ≤ (g.rate : ℝ) := by cases g <;> norm_num [TripledStrength.rate]
      exact Q.profile_le_of_rated_eight hP hclass hrate hpos hau hs₀ hs₁ hu
  · intro U S P a t u e hP hclass ha _ _ _ Q he hcard htail
    exact rated_ordinary hs₀ hs₁ hP hclass ha Q he hcard htail

/-- A budgeted tripled pair obeys the selected rate when its smaller sample fits the required width. -/
theorem ratedTripledGate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t u : ℝ} {g : TripledStrength} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 7 / 250 ≤ a) (ha₁ : a ≤ 1 / 25)
    (hex : bound s < P s) (ht : 0 ≤ t) (htu : t ≤ u) (hus : u ≤ s) (hb : 3 * (t + u) ≤ 1 + a)
    (hshort : g = .full ∨ t ≤ (1 + (g.width : ℝ)) * a) :
    windowMass P a t + windowMass P a u ≤ (g.rate : ℝ) * a :=
  ratedTripledGate_of_widths (rated_widths hs₀ hs₁) hP hclass (by linarith only [ha₀]) ha₀ ha₁
    (by linarith only [hs₁, ha₁]) hex ht htu hus hb hshort

end Erdos361.Row26
