module

public import Erdos361.UpperBound.Rows.Row26.Basic
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.Certificates.A15Powers.SixCoverage
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The sixfold cap in the last left strip

Above `8/125`, a violation of the rate `3/17` at `t = s - 2a` leaves just orders
`9, 16, 27, 39, 45`. The sixth-power support search excludes 9, 27 and 39. At 16 the fifth and
sixth tails count two layers through `7/23`; at 45 the fifth tail counts the whole interval
above `8/125`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row26

open Shared A1 A15 Certificates.A15Powers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem highSix_rank_table : ∀ (e : Fin 52) (j : Fin 10),
    0 < e.val → ¬ e.val ∣ 4620 → 3 * e.val < 17 * j.val →
    (if e.val % 2 = 0 then 6 * j.val ≤ e.val + 2 else 6 * j.val ≤ e.val + 3) →
    (e.val, j.val) ∈ [(9, 2), (16, 3), (27, 5), (39, 7), (45, 8)] := by
  simp only [ite_prop_iff_or]
  decide +kernel

private theorem highSix_ranks {e j : ℕ} (he : 0 < e) (hd : ¬ e ∣ 4620) (hlo : 3 * e < 17 * j)
    (hodd : e % 2 = 1 → 6 * j ≤ e + 3) (heven : e % 2 = 0 → 6 * j ≤ e + 2) :
    (e, j) ∈ [(9, 2), (16, 3), (27, 5), (39, 7), (45, 8)] := by
  have hr : 6 * j ≤ e + 3 := by
    by_cases he' : e % 2 = 0
    · exact (heven he').trans (by omega)
    · exact hodd (by omega)
  have heb : e < 52 := by omega
  have hjb : j < 10 := by omega
  refine highSix_rank_table ⟨e, heb⟩ ⟨j, hjb⟩ he hd hlo ?_
  split
  · exact heven (by assumption)
  · exact hr

private theorem sixThirtyNine_normalize (b : Fin 39) (hb : 0 < b.val) (hdiv : b.val % 3 = 0) :
    ∃ u : Fin 39, u.val.Coprime 39 ∧ (u.val * b.val) % 39 = 3 := by
  revert b
  decide +kernel

private theorem sixThirtyNine_empty : sixLevels 39 3 6 = [] := by
  decide +kernel

/-- List the normalized residues of a support containing zero, with the nonzero labels descending. -/
theorem power_support_list {e u : ℕ} [NeZero e] {B : Finset (ZMod e)}
    (hunit : IsUnit (u : ZMod e)) (hB₀ : 0 ∈ B) :
    ∃ xs : List ℕ, xs.length + 1 = B.card ∧ xs.Pairwise (· > ·) ∧
      (∀ x ∈ xs, 0 < x ∧ x < e) ∧ (∀ x ∈ 0 :: xs, ∃ v ∈ B, (u : ZMod e) * v = (x : ZMod e)) := by
  let R := B.image (fun v => ((u : ZMod e) * v).val)
  have hR₀ : 0 ∈ R := Finset.mem_image.mpr ⟨0, hB₀, by simp⟩
  have hRcard : R.card = B.card := by
    rw [Finset.card_image_of_injective _ ?_]
    intro v w h
    apply hunit.mul_left_cancel
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod e) h
  let xs := ((R.erase 0).sort (· ≤ ·)).reverse
  have hlen : xs.length + 1 = B.card := by
    rw [show xs.length = (R.erase 0).card by simp [xs], Finset.card_erase_of_mem hR₀, hRcard]
    have hpos := Finset.card_pos.mpr ⟨0, hB₀⟩
    omega
  have hxs : xs.Pairwise (· > ·) := List.pairwise_reverse.mpr (Finset.sortedLT_sort _).pairwise
  have hlist : (0 :: xs).toFinset = R := by
    rw [List.toFinset_cons, show xs.toFinset = R.erase 0 by simp [xs], Finset.insert_erase hR₀]
  have hbound (x : ℕ) (hx : x ∈ xs) : 0 < x ∧ x < e := by
    obtain ⟨hx₀, hxR⟩ := Finset.mem_erase.mp (show x ∈ R.erase 0 by simpa [xs] using hx)
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxR
    exact ⟨Nat.pos_of_ne_zero hx₀, ZMod.val_lt _⟩
  have hlift (x : ℕ) (hx : x ∈ 0 :: xs) : ∃ v ∈ B, (u : ZMod e) * v = (x : ZMod e) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hlist ▸ List.mem_toFinset.mpr hx)
    exact ⟨v, hv, (ZMod.natCast_zmod_val _).symm⟩
  exact ⟨xs, hlen, hxs, hbound, hlift⟩

/-- The three excluded sixth-power orders have empty support levels at their normalized targets. -/
theorem sixth_omission_false {e j : ℕ} [NeZero e] {B : Finset (ZMod e)} {b : ZMod e}
    (hcase : (e, j) = (9, 2) ∨ (e, j) = (27, 5) ∨ (e, j) = (39, 7))
    (hcard : B.card = j) (hB₀ : 0 ∈ B) (hmiss : b ∉ 6 • B) (hdiv : b.val % 3 = 0) :
    False := by
  have hb₀ : b ≠ 0 := by
    intro h
    apply hmiss
    rw [h]
    simpa only [nsmul_zero] using (Finset.nsmul_mem_nsmul (n := 6) hB₀)
  have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => by
    apply hb₀
    rw [← ZMod.natCast_zmod_val b, h, Nat.cast_zero]
  obtain ⟨u, c, hu, hc, hmod⟩ : ∃ u c : ℕ, u.Coprime e ∧
      (∀ xs : List ℕ, xs.length + 1 = j → xs.Pairwise (· > ·) →
        (∀ x ∈ xs, 0 < x ∧ x < e) → c ∈ power e (0 :: xs) 6) ∧ (u * b.val) % e = c := by
    rcases hcase with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨u, hu, hmod⟩ := six_nine_normalize ⟨b.val, b.val_lt⟩ hbpos hdiv
      exact ⟨u.val, 3, hu, fun xs hlen hxs hbound => six_nine_hits (by omega) hxs hbound, hmod⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨u, hu, hc⟩ := six_twentySeven_normalize ⟨b.val, b.val_lt⟩ hbpos hdiv
      rcases hc with hc | hc
      · exact ⟨u.val, 3, hu, fun xs hlen hxs hbound =>
          six_twentySeven_hits (by omega) hxs hbound (Or.inl rfl), hc⟩
      · exact ⟨u.val, 9, hu, fun xs hlen hxs hbound =>
          six_twentySeven_hits (by omega) hxs hbound (Or.inr rfl), hc⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨u, hu, hmod⟩ := sixThirtyNine_normalize ⟨b.val, b.val_lt⟩ hbpos hdiv
      refine ⟨u.val, 3, hu, ?_, hmod⟩
      intro xs hlen hxs hbound
      by_contra hmiss
      have hm := mem_sixLevels hxs hbound hmiss
      rw [show xs.length = 6 by omega, sixThirtyNine_empty] at hm
      exact List.not_mem_nil hm
  have hunit := (ZMod.isUnit_iff_coprime u e).mpr hu
  have hb : (u : ZMod e) * b = (c : ZMod e) := by
    rw [← ZMod.natCast_zmod_val b, ← Nat.cast_mul]
    exact (ZMod.natCast_mod (u * b.val) e).symm.trans (congrArg (Nat.cast : ℕ → ZMod e) hmod)
  obtain ⟨xs, hlen, hxs, hbound, hlift⟩ := power_support_list hunit hB₀
  rw [hcard] at hlen
  obtain ⟨v, hv, hvb⟩ := power_list_lifts hlift 6 c (hc xs hlen hxs hbound)
  rw [sumFinset_const] at hv
  exact hmiss ((hunit.mul_left_cancel (hvb.trans hb.symm)) ▸ hv)

/-- A filled tail in at least `k` labels bounds each layer below its reflected height. -/
theorem layer_le_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a l m : ℝ} {e k : ℕ} [NeZero e] {b : ZMod e} {F : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ᶠ n : ℕ in U, ∀ x : ℕ, (x : ZMod e) ∈ F → (1 - m) * n ≤ x → x ∈ S n)
    (hl : 0 ≤ l) (hlm : l ≤ m) (hm : m ≤ 1) (hk : k ≤ F.card) :
    (P m - P l) * e ≤ ((e - k : ℕ) : ℝ) * (m - l) := by
  have h := layer_le_card hP hb htail hl hlm hm le_rfl
  rw [card_filter_sub_notMem] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hlm))
  exact_mod_cast Nat.sub_le_sub_left hk e

/-- The last left strip has sixfold rate `3/17` at its third window. -/
theorem leftHighSix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) (ha : 8 / 125 ≤ a)
    (ha' : a ≤ 327 / 5000) (hex : bound s < P s) :
    windowMass P a (s - 2 * a) ≤ 3 / 17 * a := by
  by_contra! hviol
  let t := s - 2 * a
  have hviol' : 3 / 17 * a < windowMass P a t := hviol
  have hapos : 0 < a := by linarith
  obtain ⟨e, T, b, w, B, he, hd, hrank, -, hodd, heven, hB₀, -, hmiss, hgrow, hT, hz, hfix⟩ :=
    Row3.exists_powerIndexOn (h := 6) hP (leastPositive_actualPeriod hP hapos) hclass (by decide)
      (by norm_num) (by norm_num) (by dsimp [t]; linarith) (by dsimp [t]; linarith) hviol'
  have : NeZero e := ⟨he.ne'⟩
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hstrict : 3 * e < 17 * B.card := by
    exact_mod_cast (show 3 * (e : ℝ) < 17 * B.card by linarith)
  have hrs := highSix_ranks he hd hstrict
    (fun h => by have := hodd (by decide) h; omega)
    (fun h => by have := heven (by decide) h; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
  have hb := hfix.mono fun _ hn => hn.1
  have hfix4 := hfix.mono fun _ h =>
    And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 h.2.2.2.2.1))
  have hs : (B.card : ℝ) * a - e * windowMass P a t < ((B.card : ℝ) - e * (3 / 17)) * a := by
    have := mul_lt_mul_of_pos_left hviol' heR
    linarith
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (8 / 125) ha
  have hPex : 3 / 55 < P (7 / 23) := by
    have hm := profile_monotone hP.toIsProfile hr
    unfold bound at hex
    linarith
  rcases hrs with h | h | h | h | h
  · have he9 := (Prod.mk.inj h).1
    refine sixth_omission_false (Or.inl h) rfl hB₀ hmiss ?_
    obtain ⟨n, hbn, hn⟩ := (hb.and hclass).exists
    rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [he9]; decide)]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 4620).trans hn)
  · obtain ⟨rfl, hj⟩ := Prod.mk.inj h
    norm_num [hj] at hs
    have htail5 := pair_tail (by norm_num : 0 < 16) hP.le_atTop hT hP.scale hz hfix4
      (m := 2) (q := 1) (H₀ := 1 - 7 / 23)
      (by norm_num [hj]; linarith only [hs, hapos])
      (by
        dsimp only [t] at hs ⊢
        norm_num [hj]
        linarith only [hs, hr, ha])
    have htail6 := pair_tail (by norm_num : 0 < 16) hP.le_atTop hT hP.scale hz hfix4
      (m := 3) (q := 0) (H₀ := 1 - 1 / 4)
      (by norm_num [hj]; linarith only [hs, hapos])
      (by
        dsimp only [t] at hs ⊢
        norm_num [hj]
        linarith only [hs, hr, ha])
    have h5 := hgrow 5 (by decide) (by decide)
    have h6 := hgrow 6 (by decide) (by decide)
    have hlo := layer_le_of_tail (k := 13) (l := 8 / 125) (m := 1 / 4) hP hb htail6 (by norm_num)
      (by norm_num) (by norm_num) (by change 13 ≤ (6 • B).card; omega)
    have hhi := layer_le_of_tail (k := 11) (l := 1 / 4) (m := 7 / 23) hP hb htail5 (by norm_num)
      (by norm_num) (by norm_num) (by change 11 ≤ (5 • B).card; omega)
    norm_num at hlo hhi
    linarith
  · have he27 := (Prod.mk.inj h).1
    refine sixth_omission_false (Or.inr (Or.inl h)) rfl hB₀ hmiss ?_
    obtain ⟨n, hbn, hn⟩ := (hb.and hclass).exists
    rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [he27]; decide)]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 4620).trans hn)
  · have he39 := (Prod.mk.inj h).1
    refine sixth_omission_false (Or.inr (Or.inr h)) rfl hB₀ hmiss ?_
    obtain ⟨n, hbn, hn⟩ := (hb.and hclass).exists
    rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [he39]; decide)]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 4620).trans hn)
  · obtain ⟨rfl, hj⟩ := Prod.mk.inj h
    norm_num [hj] at hs
    have htail := pair_tail (by norm_num : 0 < 45) hP.le_atTop hT hP.scale hz hfix4
      (m := 2) (q := 1) (H₀ := 1 - 7 / 23)
      (by norm_num [hj]; linarith only [hs, hapos])
      (by
        dsimp only [t] at hs ⊢
        norm_num [hj]
        linarith only [hs, hr, ha])
    have h5 := hgrow 5 (by decide) (by decide)
    have h := layer_le_of_tail (k := 36) (l := 8 / 125) (m := 7 / 23) hP hb htail (by norm_num)
      (by norm_num) (by norm_num) (by change 36 ≤ (5 • B).card; omega)
    norm_num at h
    linarith

end Erdos361.Row26
