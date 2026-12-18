module

public import Erdos361.UpperBound.Rows.Row26.TripledRated
public import Erdos361.Exact.TenSideSmallData
import Erdos361.Exact.TenSideSmallEight
import Erdos361.Exact.TenSideSmallRatedCert
import Erdos361.Exact.TenSideSmallWidthsCert
import all Erdos361.UpperBound.Rows.Row26.TripledRatedWidths
import Erdos361.Certificates.Row26Left.RatedCover
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row26.TripledCores
import Erdos361.UpperBound.Rows.T5b.Widths
import Erdos361.UpperBound.Rows.T6.Order50Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rated window bounds on the order-thirteen ramp -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row26

open Shared A15 Certificates Certificates.MovingWidths Certificates.T6TripledWidths
open Certificates.Row26Left.RatedWidths
  (StrictRange admits denominator numerator strict_range_fifty strict_range_known setting)

private theorem profile_lt_of_rated_range {g : TripledStrength} {e u : ℕ} {s a : ℝ}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {B : Finset (ZMod e)} {K : CoreCert}
    (hP : StandingProfile U S P a) (hK : coreOK (ratedSetting g e)
      Certificates.Row26Left.RatedWidths.start Certificates.Row26Left.RatedWidths.finish K = true)
    (hstrict : StrictRange (ratedSetting g e) K) (he : 0 < e) (he₁ : e < 62) (he' : e ∈ g.orders)
    (hu : IsUnit (u : ZMod e)) (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 7 / 250 ≤ a)
    (hzero : 0 ∈ K.support) (hB : T5b.coreSet e K.support = B.image ((u : ZMod e) * ·))
    (htarget : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = K.target)
    (htails : ∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k => B),
      ProfileTail U S (1 : ZMod e) r (ratedHeight g e k s (7 / 250) (1 / 25))) : P s < bound s := by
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
  have h := T5b.profile_lt_of_core_range (st := st) (u := u) hP hK hu htarget hzero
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
      linarith only [ha]) hstrict
  have hbench : st.bench.val s = (e : ℝ) * bound s := by
    norm_num [st, ratedSetting, setting, Affine.val, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac, bound]
    ring
  rw [hbench] at h
  exact lt_of_mul_lt_mul_left h (Nat.cast_pos.mpr he).le

/-- The four ordinary width comparisons, including the extra full-rate orders 25 and 50. -/
private theorem rated_range_lt {g : TripledStrength} {s : ℝ}
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) :
    ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ} {e : ℕ},
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
      7 / 250 ≤ a → (Q : RatedTripledPair U S P a t u g.rate e) → e ∈ g.orders →
      (Q.leftLabels + Q.rightLabels).card = (e + 1) / 3 →
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels),
        ProfileTail U S (1 : ZMod e) r (ratedHeight g e k s (7 / 250) (1 / 25))) → P s < bound s := by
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
    obtain ⟨K, hb, hk, hK, hstrict⟩ := strict_range_fifty hL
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
    exact profile_lt_of_rated_range (g := .full) (e := 50) (u := w.val) (B := C)
      hP hK hstrict Q.order_pos Q.order_lt he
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
  obtain ⟨K, hk, hK', hK, hstrict⟩ := strict_range_known (strengthIndex g) hkey hadmit
  have hz : 0 ∈ K.support := by
    rw [hK']
    exact List.contains_iff_mem.mp (List.all_eq_true.mp known_zero key hkey)
  have ht : ∀ᶠ n : ℕ in U, (w : ZMod key.order) * (n : ZMod key.order) = K.target := by
    filter_upwards [Q.labels] with m hm
    rw [hm.2.1, hk, hb]
  have hset : T5b.coreSet key.order K.support = C.image ((w : ZMod key.order) * ·) := by
    simpa only [T5b.coreSet, hK'] using hB
  exact profile_lt_of_rated_range (g := g) (e := key.order) (u := w) (B := C)
    hP hK hstrict Q.order_pos Q.order_lt he hw hs₀ hs₁ ha hz hset ht htail

/-- The ordinary quotients are strictly below the benchmark all the
way through the upper endpoint. Only order eight needs a separate test. -/
private theorem rated_pair_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t u : ℝ} {g : TripledStrength} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 133 / 440 ≤ s) (hu : s ≤ 11 / 36) (hm : P s = bound s)
    (ha : 7 / 250 ≤ a) (hb : a ≤ 1 / 25) (ht : 0 ≤ t) (htu : t ≤ u)
    (hbud : 3 * (t + u) ≤ 1 + a)
    (hshort : g = .full ∨ t ≤ (1 + (g.width : ℝ)) * a)
    (h8 : RatedTripledPair U S P a t u g.rate 8 → 71 / 200 ≤ (g.rate : ℝ) → 0 < a → False) :
    windowMass P a t + windowMass P a u ≤ (g.rate : ℝ) * a := by
  by_contra! hviol
  have hrate : 71 / 200 ≤ (g.rate : ℝ) := by cases g <;> norm_num [TripledStrength.rate]
  have hpos : 0 < a := by linarith only [ha]
  obtain ⟨e, ⟨Q⟩⟩ := exists_ratedTripledPair hP hpos hrate hS ht htu hbud hviol
  rcases Q.ranks hP hpos (hS.mono fun _ h => h.1) hshort with rfl | ⟨he, hcore, hslots⟩
  · exact h8 Q hrate hpos
  · refine hm.not_lt (rated_range_lt (g := g) hl hu hP hS ha Q he hcore ?_)
    intro k hk _ r hr
    exact Q.width_tail hP (hS.mono fun _ h => h.2) hpos he hslots ha hb
      (by linarith only [hb, hu]) hbud hk hr

end Erdos361.Row26

namespace Erdos361.Reciprocal

open Row26

/-- A strict violation of any of the four rates would leave the total
profile strictly below its prescribed mass. -/
theorem ten_side_rated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t u : ℝ} {g : TripledStrength} (D : TenSideSmallData U S P a s)
    (ha : 7 / 250 ≤ a) (hb : a ≤ 1 / 25) (ht : 0 ≤ t) (htu : t ≤ u)
    (hus : u ≤ s) (hbud : 3 * (t + u) ≤ 1 + a)
    (hshort : g = .full ∨ t ≤ (1 + (g.width : ℝ)) * a) :
    windowMass P a t + windowMass P a u ≤ (g.rate : ℝ) * a := by
  exact rated_pair_le D.hP D.hS D.hl D.hu.le D.hm ha hb ht htu hbud hshort
    fun Q hrate hpos => ten_side_small_eight_rated D Q hrate hpos hb hus

end Erdos361.Reciprocal
