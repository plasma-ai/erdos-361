module

public import Erdos361.UpperBound.Anchors.A15.HighSecond
public import Erdos361.UpperBound.Anchors.A15.HighSevenQuotient
public import Erdos361.UpperBound.Anchors.A15.HighSevenIntegral

import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The shifted seventh-window cap and the second high shell -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.A15

open Shared Row20 T6 Certificates Certificates.A15Powers

private theorem pair_of_rank_two {d : ℕ} {Q : Finset (ZMod d)} (hQ : Q.card = 2)
    (hz : 0 ∈ Q) : ∃ r : ZMod d, r ≠ 0 ∧ Q = {0, r} := by
  obtain ⟨r, s, hrs, hQeq⟩ := Finset.card_eq_two.mp hQ
  rw [hQeq] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h | h
  · subst r
    exact ⟨s, hrs.symm, hQeq⟩
  · subst s
    exact ⟨r, hrs, hQeq.trans (Finset.pair_comm _ _)⟩

private theorem copies_in_power {d : ℕ} {Q : Finset (ZMod d)} {r : ZMod d}
    (hz : 0 ∈ Q) (hr : r ∈ Q) (h j : ℕ) (hle : j ≤ h) :
    (j : ZMod d) * r ∈ sumFinset (fun _ : Fin h => Q) := by
  induction h generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [sumFinset]
  | succ h ih =>
    change (j : ZMod d) * r ∈ sumFinset (fun _ : Fin h => Q) + Q
    cases j with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact Finset.mem_add.mpr ⟨0, by simpa using ih 0 (Nat.zero_le h), 0, hz, by simp⟩
    | succ j =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact Finset.mem_add.mpr ⟨_, ih j (by omega), r, hr, rfl⟩

private theorem nine_hits : ∀ (b r : ZMod 9), b.val % 3 = 0 → r ≠ 0 →
    ∃ j : Fin 8, (j.val : ZMod 9) * r = b := by decide +kernel

private theorem order_nine_impossible {U : Ultrafilter ℕ} {b : ZMod 9} {Q : Finset (ZMod 9)}
    (hclass : ∀ᶠ n in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b)
    (hQ : Q.card = 2) (hz : 0 ∈ Q) (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q)) : False := by
  obtain ⟨r, hr₀, hQr⟩ := pair_of_rank_two hQ hz
  have hr : r ∈ Q := by simp [hQr]
  obtain ⟨n, hn, hbn⟩ := (hclass.and hb).exists
  have hbdiv : b.val % 3 = 0 := by
    rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 420).trans hn)
  obtain ⟨j, hj⟩ := nine_hits b r hbdiv hr₀
  exact hmiss (hj ▸ copies_in_power hz hr 7 j.val (by omega))

private theorem eleven_unit : ∀ b : ZMod 11, b ≠ 0 →
    ∃ u : Fin 11, u.val.Coprime 11 ∧ (u.val : ZMod 11) * b = 1 := by decide +kernel

private theorem high_seven_eleven_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 1 / 20 ≤ a)
    {b : ZMod 11} {Q : Finset (ZMod 11)} (hQ : Q.card = 2) (hz : 0 ∈ Q)
    (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htails : ∀ h, 2 ≤ h → ∀ r ∈ sumFinset (fun _ : Fin h => Q),
      ProfileTail U S (1 : ZMod 11) r (height (sevenGate 11 0 Q.card) h).val) :
    P anchor ≤ benchmark := by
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

private theorem seven_rank_split {e r : ℕ} (h : (e, r) ∈ sevenRanks) :
    (e = 9 ∧ r = 2) ∨ (e = 11 ∧ r = 2) ∨ (e, r) ∈ sevenIntegralRanks := by
  simpa only [sevenRanks, sevenIntegralRanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] using h

/-- On the second high strip the seventh power at the shifted sample has occupancy at most `a/6`. -/
theorem highSevenGate : HighSevenGate := by
  intro U S P a hP hclass hal har hex
  by_contra! hstrict
  let x := fun n => leastPositive (S n)
  let t := anchor - 3 * a
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1 / 20).trans_le hal
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have ht : 0 ≤ t := by norm_num [t, anchor]; linarith only [har]
  have hsmall : t ≤ 459 / 3080 := by norm_num [t, anchor]; linarith only [hal]
  have hbudget : 7 * t ≤ 1 + a := by norm_num [t, anchor]; linarith only [hal]
  obtain ⟨e, T, b, Q, he, hr, hz, hmiss, haper, hT, hm, hQ⟩ :=
    exists_highSeven_profile hP hx hclass ht hbudget hstrict
  have htails (h : ℕ) (hh : 2 ≤ h) (r : ZMod e) (hr' : r ∈ sumFinset (fun _ : Fin h => Q)) :
      ProfileTail U S (1 : ZMod e) r (height (sevenGate e 0 Q.card) h).val :=
    high_seven_profile_tail he hx hP.le_atTop hT hm (hQ.mono fun _ hn => hn.2)
      hr (by linarith only [hstrict]) hsmall hal har hh hr'
  have hb := hQ.mono fun _ hn => hn.1
  rcases seven_rank_split hr with ⟨rfl, hrank⟩ | ⟨rfl, hrank⟩ | hlarge
  · exact order_nine_impossible (hclass.mono fun _ hn => hn.1) hb hrank hz hmiss
  · exact hex.not_ge (high_seven_eleven_profile_le hP hal hrank hz hmiss hb htails)
  · exact hex.not_ge (high_seven_integral_profile_le he hP hal hz hmiss haper hlarge hb htails)

/-- The full second high strip follows from the doubled gate and checked seventh-power bound. -/
theorem highSecondBound_of_doubled (hdouble : DoubledGate) :
    ScaledPrefixBound 420 anchor benchmark (1 / 20) (1223 / 23100) :=
  highSecondBound hdouble highSevenGate

end Erdos361.A15
