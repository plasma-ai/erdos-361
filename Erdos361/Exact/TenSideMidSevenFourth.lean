module

public import Erdos361.Exact.TenSideMidData
import all Erdos361.UpperBound.Rows.Row21.RightSeven
import Erdos361.UpperBound.Anchors.A15.HighSevenQuotient
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The fourth-window seventh power at the order-ten transition

At equality the mass through 7/23 is at least 3/55. Order eleven
cannot omit the target. The sixfold and sevenfold tails at the
other large orders already give strictly smaller masses.
-/

@[expose] public section

open Filter
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

open Row21 Shared T6 A15 Certificates.A15Powers

/-- The fourth window remains bounded by one sixth of the period
at the left endpoint of the order-thirteen ramp. -/
theorem ten_side_mid_seven_fourth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideMidRamp U S P a s) (hs : s ≤ 7 / 23)
    (ha : 41 / 1000 ≤ a) {t : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ 807 / 5750)
    (hbudget : 7 * t ≤ 1 + a) : windowMass P a t ≤ a / 6 := by
  by_contra! hstrict
  have hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    D.hS.mono fun _ hn => ⟨(by decide : 420 ∣ 4620).trans hn.1, hn.2⟩
  have hmass : 3 / 55 ≤ P (7 / 23) := by
    linarith only [D.hl, D.hm, profile_monotone D.hP.toIsProfile hs]
  have hx := leastPositive_actualPeriod D.hP (by linarith only [ha])
  obtain ⟨e, T, b, Q, he, hr, hz, hmiss, haper, hT, hm, hQ⟩ :=
    exists_highSeven_profile D.hP hx hclass ht hbudget hstrict
  have htails (h : ℕ) (hh : 2 ≤ h) (r : ZMod e) (hr' : r ∈ sumFinset (fun _ : Fin h => Q)) :
      ProfileTail U S (1 : ZMod e) r (height (rightSevenSpec e 0 Q.card) h).val :=
    rightSeven_profile_tail (b := 0) he hx D.hP.le_atTop hT hm (hQ.mono fun _ hn => hn.2)
      hr (by linarith only [hstrict]) (by linarith only [hsmall]) ha (by linarith only [D.hb]) hh hr'
  have hb := hQ.mono fun _ hn => hn.1
  have hbase := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (41 / 1000) ha
  have hmore := hmass.trans (profile_monotone D.hP.toIsProfile (by norm_num : (7 : ℝ) / 23 ≤ 43 / 140))
  simp only [sevenRanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · exact order_nine_impossible (hclass.mono fun _ hn => hn.1) hb hr hz hmiss
  · obtain ⟨n, hn, hbn⟩ := (D.hS.and hb).exists
    have hb₀ : b = 0 := hbn.symm.trans ((ZMod.natCast_eq_zero_iff n 11).mpr
      ((by decide : 11 ∣ 4620).trans hn.1))
    exact hmiss ((mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hz, by simp [hb₀]⟩)
  · have h6 := layer_le_of_power_tails (u := 41 / 1000) (v := 3 / 10) (h := 6)
      (H := (height (rightSevenSpec 16 0 Q.card) 6).val) D.hP he hz haper hb
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_sixteen_six) (htails 6 (by decide))
    have hclip := profile_sub_le D.hP.toIsProfile (by norm_num : (3 / 10 : ℝ) ≤ 7 / 23)
    norm_num [hr] at h6
    linarith only [h6, hclip, hbase, hmass]
  · have h6 := layer_le_of_power_tails (u := 1 / 5) (v := 43 / 140) (h := 6)
      (H := (height (rightSevenSpec 17 0 Q.card) 6).val) D.hP he hz haper hb
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_seventeen_six) (htails 6 (by decide))
    have h7 := layer_le_of_power_tails (u := 41 / 1000) (v := 1 / 5) (h := 7)
      (H := (height (rightSevenSpec 17 0 Q.card) 7).val) D.hP he hz haper hb
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_seventeen_seven) (htails 7 (by decide))
    norm_num [hr] at h6 h7
    linarith only [h6, h7, hbase, hmore]
  · have h6 := layer_le_of_power_tails (u := 41 / 1000) (v := 43 / 140) (h := 6)
      (H := (height (rightSevenSpec 23 0 Q.card) 6).val) D.hP he hz haper hb
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_twentythree_six) (htails 6 (by decide))
    norm_num [hr] at h6
    linarith only [h6, hbase, hmore]

end Erdos361.Reciprocal
