module

public import Erdos361.UpperBound.Anchors.A15.HighSeven
import all Erdos361.UpperBound.Anchors.A15.HighSeven
import Erdos361.Exact.TwoBandMidSevenIntegral
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Seventh-power estimate at equality on the second high strip

At order eleven the support score already has a positive gap.
For larger orders use the strict saving in the zero residue.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

open Shared A15 Row20 T6 Certificates Certificates.A15Powers

private theorem seven_eleven_profile_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 1 / 20 ≤ a)
    {b : ZMod 11} {Q : Finset (ZMod 11)} (hQ : Q.card = 2) (hz : 0 ∈ Q)
    (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htails : ∀ h, 2 ≤ h → ∀ r ∈ sumFinset (fun _ : Fin h => Q),
      ProfileTail U S (1 : ZMod 11) r (height (sevenGate 11 0 Q.card) h).val) :
    P anchor < benchmark := by
  have hb₀ : b ≠ 0 := by
    intro hb₀
    apply hmiss
    rw [hb₀]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hz, by simp⟩
  obtain ⟨u, hu, hub⟩ := eleven_unit b hb₀
  let v : ZMod 11 := u.val
  have hu' : IsUnit v := (ZMod.isUnit_iff_coprime u.val 11).mpr hu
  obtain ⟨r, hr₀, hQr⟩ := pair_of_rank_two hQ hz
  let j := (v * r).val
  have hj₀ : 0 < j := Nat.pos_of_ne_zero fun h => hr₀ (hu'.mul_left_cancel (by
    rw [mul_zero, ← ZMod.natCast_zmod_val (v * r), ← show j = (v * r).val from rfl, h, Nat.cast_zero]))
  have hj₁ : j < 11 := ZMod.val_lt (v * r)
  have hlift (i : ℕ) (hi : i ∈ [0, j]) : ∃ y ∈ Q, v * y = (i : ZMod 11) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨0, hz, by simp⟩
    · exact ⟨r, by simp [hQr], (ZMod.natCast_zmod_val _).symm⟩
  have hword : 1 ∉ power 11 [0, j] 7 := by
    intro h
    obtain ⟨y, hy, hy'⟩ := power_list_lifts hlift 7 1 h
    have he : y = b := hu'.mul_left_cancel (hy'.trans hub.symm)
    exact hmiss (he ▸ hy)
  let g := sevenGate 11 1 2
  have hg (h : ℕ) : height (sevenGate 11 0 Q.card) h = height g h := by rw [hQ]; rfl
  have hrows (h : ℕ) (hh : 2 ≤ h) (_ : h ≤ g.tailLimit) (i : ℕ)
      (hi : i ∈ power g.order [0, j] h) : ProfileTail U S v (i : ZMod g.order) (height g h).val := by
    obtain ⟨y, hy, hy'⟩ := power_list_lifts hlift h i hi
    have htail := htails h hh y hy
    rw [hg] at htail
    exact htail.transport le_rfl fun z hz' => by rw [one_mul]; exact hu'.mul_left_cancel (hz'.trans hy'.symm)
  have hc : (g.cutoff.val : ℝ) = anchor := by norm_num [g, sevenGate, NQ.val_ofFrac, anchor]
  have hC : (0 : ℝ) ≤ g.cutoff.val := by rw [hc]; norm_num [anchor]
  have hu'' : IsUnit (u.val : ZMod g.order) := hu'
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hC (by decide : 0 < g.order) hu''
  have htarget : ∀ᶠ n : ℕ in U, (u.val : ZMod g.order) * (n : ZMod g.order) = g.target :=
    hb.mono fun n hn => by
      change (u.val : ZMod 11) * (n : ZMod 11) = 1
      rwa [hn]
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows g [0, j] w := pure_widthRows_of_tails D hP hu''
    (by simpa [g, sevenGate, NQ.val_ofFrac] using ha)
    (by norm_num [g, sevenGate, NQ.val_ofFrac]) (by decide) (by decide) htarget hrows
  have hsub : insert 0 E ⊆ Finset.range 11 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr (by decide)
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ((List.range 11).map w).sum = (11 : ℝ) * P g.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  have hbound := sevenEleven_score hj₀ hj₁ hword hw
  rw [hsum, hc] at hbound
  norm_num [sevenGate, benchmark, NQ.val_ofFrac] at hbound ⊢
  linarith only [hbound]

theorem two_band_mid_seven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1 / 20 < a) (har : a ≤ 1223 / 23100) (hm : benchmark ≤ P anchor) :
    windowMass P a (anchor - 3 * a) ≤ a / 6 := by
  by_contra! hstrict
  let x := fun n => leastPositive (S n)
  let t := anchor - 3 * a
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1 / 20).trans hal
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have ht : 0 ≤ t := by norm_num [t, anchor]; linarith only [har]
  have hsmall : t ≤ 459 / 3080 := by norm_num [t, anchor]; linarith only [hal]
  have hbudget : 7 * t ≤ 1 + a := by norm_num [t, anchor]; linarith only [hal]
  obtain ⟨e, T, b, Q, he, hr, hz, hmiss, haper, hT, hmass, hQ⟩ :=
    exists_highSeven_profile hP hx hclass ht hbudget hstrict
  have htails (h : ℕ) (hh : 2 ≤ h) (r : ZMod e) (hr' : r ∈ sumFinset (fun _ : Fin h => Q)) :
      ProfileTail U S (1 : ZMod e) r (height (sevenGate e 0 Q.card) h).val :=
    high_seven_profile_tail he hx hP.le_atTop hT hmass (hQ.mono fun _ hn => hn.2)
      hr (by linarith only [hstrict]) hsmall hal.le har hh hr'
  have hb := hQ.mono fun _ hn => hn.1
  rcases seven_rank_split hr with ⟨rfl, hrank⟩ | ⟨rfl, hrank⟩ | hlarge
  · exact order_nine_impossible (hclass.mono fun _ hn => hn.1) hb hrank hz hmiss
  · exact not_lt.mpr hm (seven_eleven_profile_lt hP hal.le hrank hz hmiss hb htails)
  · exact not_lt.mpr hm (two_band_mid_seven_integral he hP hal hz hmiss haper hlarge hb htails)

end Erdos361.Reciprocal
