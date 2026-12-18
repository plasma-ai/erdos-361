module

public import Erdos361.UpperBound.Rows.Row20.ShortUniform
public import Erdos361.UpperBound.Rows.Row20.ShortSixfoldIntegral
public import Erdos361.UpperBound.Rows.Row20.ShortSixfoldSmall
public import Erdos361.UpperBound.Rows.Row20.ShortSixfoldReceivers
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The strengthened sixfold gate for the short Row 20 boost window -/

@[expose] public section

open Filter
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row20

open Shared A15 T6 Certificates Certificates.A15Powers

private theorem transfer_mass_sum {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (w : ℕ → ℝ) :
    (∑ r ∈ s, if r = i then w i + w j else if r = j then 0 else w r) = ∑ r ∈ s, w r := by
  let v (r : ℕ) := if r = i then w i + w j else if r = j then 0 else w r
  have hin : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  have hv : ∑ r ∈ (s.erase j).erase i, v r = ∑ r ∈ (s.erase j).erase i, w r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr' := Finset.mem_erase.mp hr
    simp only [v, hr'.1, (Finset.mem_erase.mp hr'.2).1, ite_false]
  change ∑ r ∈ s, v r = ∑ r ∈ s, w r
  rw [← Finset.sum_erase_add _ v hj, ← Finset.sum_erase_add _ v hin,
    ← Finset.sum_erase_add _ w hj, ← Finset.sum_erase_add _ w hin, hv]
  simp only [v, ite_true, hij.symm, ite_false]
  ring

private theorem boostLiteral_ordinary {g : Gate} {core : List ℕ} {cs : List BoostBound} {w : ℕ → ℝ}
    (hc : boostLiteralOK g core cs = true) (hw : WidthRows g core w)
    (hcap : (boostReflected g cs).map (fun (r, q) => (r, q.val)) = []) :
    ((List.range g.order).map w).sum ≤ (g.total.val : ℝ) := by
  refine boostLiteral_sound hc hw (fun r q h => ?_) (fun _ _ => le_rfl)
  have hm : (r, q.val) ∈ (boostReflected g cs).map (fun (r, q) => (r, q.val)) :=
    List.mem_map.mpr ⟨(r, q), h, rfl⟩
  rw [hcap] at hm
  exact (List.not_mem_nil hm).elim

private theorem boostLiteral_repaired {g : Gate} {core : List ℕ} {cs : List BoostBound}
    {w : ℕ → ℝ} {i j : ℕ} {cap : ℚ}
    (hc : boostLiteralOK g core cs = true) (hw : WidthRows g core w)
    (hi : i < g.order) (hj : j < g.order) (hij : i ≠ j) (hw₀ : ∀ r, 0 ≤ w r)
    (hcap : ∀ r q, (r, q) ∈ (boostReflected g cs).map (fun (r, q) => (r, q.val)) ↔
      (r = i ∧ q = cap) ∨ (r = j ∧ q = 0))
    (hpaid : w i + w j ≤ (cap : ℝ)) : ((List.range g.order).map w).sum ≤ (g.total.val : ℝ) := by
  let v (r : ℕ) := if r = i then w i + w j else if r = j then 0 else w r
  have hscore : ((List.range g.order).map v).sum ≤ (g.total.val : ℝ) := by
    apply boostLiteral_sound hc hw
    · intro r q hr
      have hm : (r, q.val) ∈ (boostReflected g cs).map (fun (r, q) => (r, q.val)) :=
        List.mem_map.mpr ⟨(r, q), hr, rfl⟩
      rcases (hcap _ _).mp hm with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
      · simpa only [v, ite_true, hq] using hpaid
      · simp only [v, hij.symm, ite_false, ite_true, hq, Rat.cast_zero, le_refl]
    · intro r hr
      by_cases he : r = i
      · subst r
        have hm := (hcap i cap).mpr (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨⟨r, q⟩, hm, he⟩ := List.mem_map.mp hm
        have hri : r = i := congrArg Prod.fst he
        exact (hr q (hri ▸ hm)).elim
      · by_cases he' : r = j
        · subst r
          change (if j = i then w i + w j else if j = j then 0 else w j) ≤ w j
          rw [ite_eq_right hij.symm, ite_eq_left rfl]
          exact hw₀ j
        · simp only [v, he, he', ite_false, le_refl]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hscore ⊢
  exact (transfer_mass_sum (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hij w).symm ▸ hscore

private theorem boost_profile_with_row {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e c rank u : ℕ} {core : List ℕ}
    (hP : StandingProfile U S P a) (ha : 267 / 10000 ≤ a) (hu : IsUnit (u : ZMod e))
    (hc₀ : 0 < c) (hc' : c < e)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = c)
    (htails : ∀ h, 2 ≤ h → h ≤ e → ∀ r ∈ power e core h,
      ProfileTail U S (u : ZMod e) (r : ZMod e) (height (boostGate e c rank) h).val)
    (hrow : ∀ (E : Finset ℕ) (D : DenseMassData U S P a (boostGate e c rank).cutoff.val e u E),
      WidthRows (boostGate e c rank) core (boostMass D) →
      ((List.range e).map (boostMass D)).sum ≤ ((boostGate e c rank).total.val : ℝ)) :
    P anchor ≤ 53 / 1000 := by
  let g := boostGate e c rank
  have he : 0 < e := by omega
  have hs : (0 : ℝ) ≤ g.cutoff.val := by exact_mod_cast NQ.val_nonneg g.cutoff
  have hcut : (g.cutoff.val : ℝ) = anchor := by norm_num [g, boostGate, anchor, NQ.val_ofFrac]
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs he hu
  have hw : WidthRows g core (boostMass D) :=
    pure_widthRows_of_tails D hP hu (by simpa [g, boostGate, NQ.val_ofFrac] using ha)
      (by norm_num [g, boostGate, NQ.val_ofFrac]) hc₀ hc' hb htails
  have hscore := hrow E D hw
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_range.mpr he
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hr)).2
  have hsum : ((List.range e).map (boostMass D)).sum = (e : ℝ) * P anchor := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ r ∈ insert 0 E, boostMass D r :=
        (Finset.sum_subset hsub fun r _ hr => ite_eq_right (fun h => hr (Finset.mem_insert.mpr h))).symm
      _ = ∑ r ∈ insert 0 E, D.mass r :=
        Finset.sum_congr rfl fun r hr => ite_eq_left (Finset.mem_insert.mp hr)
      _ = _ := by rw [← D.total, hcut]
  have htotal : (g.total.val : ℝ) = (e : ℝ) * (53 / 1000) := by
    norm_num [g, boostGate, NQ.val_ofFrac]
    ring
  rw [hsum] at hscore
  change (e : ℝ) * P anchor ≤ (g.total.val : ℝ) at hscore
  rw [htotal] at hscore
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < e by exact_mod_cast he)).mp hscore

private theorem boostEleven_literal_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {u : ℕ} {xs : List ℕ}
    (hP : StandingProfile U S P a) (ha : 267 / 10000 ≤ a) (ha' : a ≤ 27 / 1000)
    (hu : IsUnit (u : ZMod 11))
    (hclass : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n))
    (hbn : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1)
    (hxs : xs ∈ sixLevels 11 1 1)
    (htail : ∀ h, 2 ≤ h → ∀ r ∈ power 11 (0 :: xs) h,
      ProfileTail U S (u : ZMod 11) (r : ZMod 11) (height (boostGate 11 1 2) h).val) :
    P anchor ≤ 53 / 1000 := by
  obtain ⟨cs, hc, hcap⟩ := boost11_lookup hxs
  refine boost_profile_with_row (rank := 2) hP ha hu (by decide : 0 < 1) (by decide : 1 < 11)
    hbn (fun h hh _ => htail h hh) ?_
  intro E D hw
  have hs : (↑(boostGate 11 1 2).cutoff.val : ℝ) = anchor := by
    norm_num [boostGate, NQ.val_ofFrac, anchor]
  by_cases hx : 0 :: xs = [0, 5]
  · rw [hx] at htail
    have hp := boostEleven_four_zero D hs hP ha ha' hu hclass hbn htail
    apply boostLiteral_repaired (i := 0) (j := 4) (cap := 209691 / 770000) hc hw
      (by decide) (by decide) (by decide) (boostMass_nonnegative D)
    · intro r q
      rw [hcap, hx]
      simp [elevenReceiverCaps]
    · norm_num [anchor] at hp ⊢
      linarith only [hp]
  by_cases hy : 0 :: xs = [0, 10]
  · rw [hy] at htail
    have hp := boostEleven_eight_ten D hs hP ha' hu hclass hbn htail
    apply boostLiteral_repaired (i := 10) (j := 8) (cap := 613 / 3080) hc hw
      (by decide) (by decide) (by decide) (boostMass_nonnegative D)
    · intro r q
      rw [hcap, hy]
      simp [elevenReceiverCaps, or_comm]
    · norm_num [anchor] at hp ⊢
      linarith only [hp]
  · have hx' : xs ≠ [5] := fun h => hx (congrArg (List.cons 0) h)
    have hy' : xs ≠ [10] := fun h => hy (congrArg (List.cons 0) h)
    exact boostLiteral_ordinary hc hw (hcap.trans (by simp [elevenReceiverCaps, hx', hy']))

private theorem boostSmall_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} (he : 0 < e) (hP : StandingProfile U S P a)
    (ha : 267 / 10000 ≤ a) (ha' : a ≤ 27 / 1000)
    {Q : Finset (ZMod e)} {b : ZMod e}
    (hsmall : (e, Q.card) ∈ boostSmallRanks) (hz : 0 ∈ Q)
    (hmiss : b ∉ sumFinset (fun _ : Fin 6 => Q)) (haper : Aperiodic (sumFinset (fun _ : Fin 6 => Q)))
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n))
    (hbn : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htails : ∀ h, 2 ≤ h → ∀ r ∈ sumFinset (fun _ : Fin h => Q),
      ProfileTail U S (1 : ZMod e) r (height (boostGate e 0 Q.card) h).val) :
    P anchor ≤ 53 / 1000 := by
  have : NeZero e := ⟨he.ne'⟩
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hmiss ((mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hz, by simp⟩)
  obtain ⟨u, c, hu, hc, huc⟩ := boost_small_unit hsmall hb₀ (hclass.mono fun _ h => h.1) hbn
  have hv := (ZMod.isUnit_iff_coprime u.val e).mpr hu
  obtain ⟨xs, hlen, hxs, hbound, hm, hlift, hfull⟩ := boost_small_list hu huc hz hmiss
  have hlevels := mem_sixLevels hxs hbound hm
  have htarget : ∀ᶠ n : ℕ in U, (u.val : ZMod e) * (n : ZMod e) = c :=
    hbn.mono fun _ h => by rwa [h]
  have hreal (h : ℕ) (hh : 2 ≤ h) (r : ℕ) (hr : r ∈ power e (0 :: xs) h) :
      ProfileTail U S (u.val : ZMod e) (r : ZMod e) (height (boostGate e c Q.card) h).val := by
    obtain ⟨p, hp, hpr⟩ := power_list_lifts hlift h r hr
    refine (htails h hh p hp).transport le_rfl (fun z hz => ?_)
    rw [one_mul]
    apply hv.mul_left_cancel
    rwa [hpr]
  simp only [boostSmallTargets, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hr : Q.card = 2 := by simpa [boostSmallRanks] using hsmall
    exact (hm (six_nine_hits (by omega) hxs hbound)).elim
  · have hr : Q.card = 2 := by simpa [boostSmallRanks] using hsmall
    rw [show xs.length = 1 by omega] at hlevels
    exact boostEleven_literal_profile hP ha ha' hv (hclass.mono fun _ h => h.2)
      (by simpa only [Nat.cast_one] using htarget) hlevels (by simpa only [hr] using hreal)
  · have hr : Q.card = 3 := by simpa [boostSmallRanks] using hsmall
    exact (hm (six_sixteen_hits_four (by omega) hxs hbound)).elim
  · have hr : Q.card = 3 := by simpa [boostSmallRanks] using hsmall
    rw [show xs.length = 2 by omega] at hlevels
    obtain ⟨cs, hcs, hcr⟩ := boost16_lookup hlevels
    exact boost_profile_with_row (rank := 3) hP ha hv (by decide : 0 < 8) (by decide : 8 < 16) htarget
      (fun h hh _ => by simpa only [hr] using hreal h hh)
      (fun _ _ hw => boostLiteral_ordinary hcs hw hcr)
  · have hr : Q.card = 3 := by simpa [boostSmallRanks] using hsmall
    rw [show xs.length = 2 by omega] at hlevels
    obtain ⟨cs, hcs, hcr⟩ := boost17_lookup hlevels
    exact boost_profile_with_row (rank := 3) hP ha hv (by decide : 0 < 1) (by decide : 1 < 17) htarget
      (fun h hh _ => by simpa only [hr] using hreal h hh)
      (fun _ _ hw => boostLiteral_ordinary hcs hw hcr)
  · have hr : Q.card = 4 := by simpa [boostSmallRanks] using hsmall
    rw [show xs.length = 3 by omega] at hlevels
    obtain ⟨cs, hcs, hcr⟩ := boost22_lookup hlevels (boost22_noEleven hu haper hlevels hlift hfull)
    exact boost_profile_with_row (rank := 4) hP ha hv (by decide : 0 < 2) (by decide : 2 < 22) htarget
      (fun h hh _ => by simpa only [hr] using hreal h hh)
      (fun _ _ hw => boostLiteral_ordinary hcs hw hcr)
  · have hr : Q.card = 5 := by simpa [boostSmallRanks] using hsmall
    exact (hm (six_twentySeven_hits (by omega) hxs hbound (Or.inl rfl))).elim
  · have hr : Q.card = 5 := by simpa [boostSmallRanks] using hsmall
    exact (hm (six_twentySeven_hits (by omega) hxs hbound (Or.inr rfl))).elim

/-- The strengthened sixfold self-pair bound in the exact short boost window. -/
theorem shortStrongSixfold : ShortStrongSixfold := by
  intro U S P a hP hclass ha ha' hex t ht ht' hbudget
  by_contra! hz
  have hz' : (7 / 40 : ℝ) * a < windowMass P a t := by linarith only [hz]
  have ha₀ : 0 < a := by linarith only [ha]
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ h => h.2) ha₀
  obtain ⟨e, T, b, Q, he, hrank, hzero, hm, hap, hT, hmass, hfixed⟩ :=
    exists_boostSixfold_profile hP hx hclass ht hbudget hz'
  have ht'' : t ≤ 333 / 2000 := by norm_num [right] at ht' ⊢; linarith only [ht']
  have htail (h : ℕ) (hh : 2 ≤ h) (r : ZMod e) (hr : r ∈ sumFinset (fun _ : Fin h => Q)) :
      ProfileTail U S (1 : ZMod e) r (height (boostGate e 0 Q.card) h).val :=
    boost_six_profile_tail he hx hP.le_atTop hT hmass (hfixed.mono fun _ hn => hn.2)
      hrank hz' ht'' ha ha' hh hr
  have hPcap : P anchor ≤ 53 / 1000 := by
    rcases boost_rank_split hrank with hs | hlarge
    · exact boostSmall_profile_le he hP ha ha' hs hzero hm hap
        (by filter_upwards [hclass, hfixed] with n hc hf; exact ⟨hc.1, hf.2.1, hf.2.2.1⟩)
        (hfixed.mono fun _ h => h.1) htail
    · exact boost_six_integral_profile_le he hP ha hzero hm hap hlarge
        (hfixed.mono fun _ h => h.1) htail
  norm_num [benchmark] at hex
  linarith only [hex, hPcap]

end Erdos361.Row20
