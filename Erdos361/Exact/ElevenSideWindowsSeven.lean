module

public import Erdos361.UpperBound.Rows.Row21.Basic
import all Erdos361.UpperBound.Rows.Row21.RightSeven
import Erdos361.UpperBound.Anchors.A15.HighSevenQuotient
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T5b.SevenFourth
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The seventh-power window to the right of 7/23

The tail comparisons only need a strict excess over the benchmark
at 7/23 in the profile at 43/140. This still holds at equality
at any intermediate cutoff strictly above 7/23.
-/

@[expose] public section

open Filter
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Row21 Shared T6 A15 Certificates.A15Powers Certificates.T5bSeven

theorem eleven_side_seven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 41 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hex : 71 / 1265 < P (43 / 140)) (ht : 0 ≤ t) (hsmall : t ≤ 501 / 3500)
    (hb : 7 * t ≤ 1 + a) : windowMass P a t ≤ a / 6 := by
  by_contra! hstrict
  have ha : 0 < a := by linarith
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  obtain ⟨e, T, b, Q, he, hr, hz, hmiss, haper, hT, hm, hQ⟩ :=
    exists_highSeven_profile hP hx hclass ht hb hstrict
  have htails (h : ℕ) (hh : 2 ≤ h) (r : ZMod e) (hr' : r ∈ sumFinset (fun _ : Fin h => Q)) :
      ProfileTail U S (1 : ZMod e) r (height (rightSevenSpec e 0 Q.card) h).val :=
    rightSeven_profile_tail (b := 0) he hx hP.le_atTop hT hm (hQ.mono fun _ hn => hn.2)
      hr (by linarith only [hstrict]) hsmall ha₀ (by linarith) hh hr'
  have hb' := hQ.mono fun _ hn => hn.1
  have hbase := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (41 / 1000) ha₀
  simp only [sevenRanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · exact order_nine_impossible (hclass.mono fun _ hn => hn.1) hb' hr hz hmiss
  · have h := rightSeven_eleven_profile_le hP ha₀ hr hz hmiss hb' htails
    linarith only [h, hex]
  · have h6 := layer_le_of_power_tails (u := 41 / 1000) (v := 3 / 10) (h := 6)
      (H := (height (rightSevenSpec 16 0 Q.card) 6).val) hP he hz haper hb'
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_sixteen_six) (htails 6 (by decide))
    have hclip := profile_sub_le hP.toIsProfile (by norm_num : (3 / 10 : ℝ) ≤ 43 / 140)
    norm_num [hr] at h6
    linarith only [h6, hclip, hbase, hex]
  · have h6 := layer_le_of_power_tails (u := 1 / 5) (v := 43 / 140) (h := 6)
      (H := (height (rightSevenSpec 17 0 Q.card) 6).val) hP he hz haper hb'
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_seventeen_six) (htails 6 (by decide))
    have h7 := layer_le_of_power_tails (u := 41 / 1000) (v := 1 / 5) (h := 7)
      (H := (height (rightSevenSpec 17 0 Q.card) 7).val) hP he hz haper hb'
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_seventeen_seven) (htails 7 (by decide))
    norm_num [hr] at h6 h7
    linarith only [h6, h7, hbase, hex]
  · have h6 := layer_le_of_power_tails (u := 41 / 1000) (v := 43 / 140) (h := 6)
      (H := (height (rightSevenSpec 23 0 Q.card) 6).val) hP he hz haper hb'
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [hr] using rightSeven_twentythree_six) (htails 6 (by decide))
    norm_num [hr] at h6
    linarith only [h6, hbase, hex]

end Erdos361.Reciprocal
