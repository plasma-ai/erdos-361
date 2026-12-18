module

public import Erdos361.Exact.TenSideMidData
import all Erdos361.UpperBound.Rows.Row26.LeftHighSix
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The last left sixfold bound at equality

Orders sixteen and forty-five already give strict savings from
the layer counts through seven twenty-thirds.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row26 A1 A15

/-- The third window in the upper strip has rate at most three seventeenths. -/
theorem ten_side_mid_high_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideMidRamp U S P a s)
    (hr : s ≤ 7 / 23) (ha : 8 / 125 ≤ a) :
    windowMass P a (s - 2 * a) ≤ 3 / 17 * a := by
  have hP := D.hP
  have hclass := D.hS.mono fun _ h => h.1
  have hl := D.hl
  have ha' := D.hb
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
  have hPex : 3 / 55 ≤ P (7 / 23) :=
    le_trans (show 3 / 55 ≤ P s by linarith only [D.hm, hl]) (profile_monotone hP.toIsProfile hr)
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

end Erdos361.Reciprocal
