module

public import Erdos361.UpperBound.Rows.Row2.PureEight

import Erdos361.Certificates.A15Powers.FixedEight13
import Erdos361.Certificates.A15Powers.FixedEight27
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical tail widths in the two remaining fixed eighth powers -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row2

open A15 Shared T6 Certificates Certificates.A15Powers

private theorem fixed_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {T : ℕ → ℕ}
    {e p rank : ℕ} [NeZero e] (hd : p ∣ e) (hd₀ : p ∣ 4620)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hact : ∀ᶠ n in U, FixedEightQuotient (S n) n (leastPositive (S n)) e (T n))
    (hrank : ∀ᶠ n in U, ((rowResidues (S n) (leastPositive (S n)) (T n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)).card = rank) :
    ∃ (b : ZMod e) (Q : Finset (ZMod e)) (xs : List ℕ),
      0 < b.val ∧ b.val < e ∧ b.val % p = 0 ∧ Q.card = rank ∧
      xs.length + 1 = rank ∧ xs.Pairwise (· > ·) ∧ (∀ x ∈ xs, 0 < x ∧ x < e) ∧
      (∀ j ∈ 0 :: xs, ∃ v ∈ Q, (1 : ZMod e) * v = (j : ZMod e)) ∧
      b.val ∉ power e (0 :: xs) 8 ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
        (rowResidues (S n) (leastPositive (S n)) (T n)).image
          (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Q := by
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U fun n =>
    (rowResidues (S n) (leastPositive (S n)) (T n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
  obtain ⟨n, hbn, hQn, hqn, hcn, hrn⟩ := (hb.and (hQ.and (hact.and (hclass.and hrank)))).exists
  have hm := hqn.2.2.1
  change (n : ZMod e) ∉ sumFinset (fun _ : Fin 8 =>
    (rowResidues (S n) (leastPositive (S n)) (T n)).image (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)) at hm
  rw [hbn, hQn] at hm
  have hQ₀ : (0 : ZMod e) ∈ Q := by
    rw [← hQn]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, by simp⟩
  have hQcard : Q.card = rank := hQn ▸ hrn
  have hb₀ : 0 < b.val := Nat.pos_of_ne_zero fun h => by
    have hzero : b = 0 := (ZMod.natCast_zmod_val b).symm.trans (by rw [h, Nat.cast_zero])
    apply hm
    rw [hzero]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hQ₀, by simp⟩
  have hdiv : b.val % p = 0 := by
    rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd]
    exact Nat.mod_eq_zero_of_dvd (hd₀.trans hcn.1)
  let R := Q.image ZMod.val
  have hR₀ : 0 ∈ R := Finset.mem_image.mpr ⟨0, hQ₀, ZMod.val_zero⟩
  have hRcard : R.card = Q.card := Finset.card_image_of_injective _ (ZMod.val_injective e)
  let xs := ((R.erase 0).sort (· ≤ ·)).reverse
  have hlen : xs.length + 1 = rank := by
    rw [show xs.length = (R.erase 0).card by simp [xs], Finset.card_erase_of_mem hR₀, hRcard, hQcard]
    have h := (Finset.card_pos.mpr ⟨0, hQ₀⟩).trans_eq hQcard
    omega
  have hxs : xs.Pairwise (· > ·) := List.pairwise_reverse.mpr (Finset.sortedLT_sort _).pairwise
  have hlist : (0 :: xs).toFinset = R := by
    rw [List.toFinset_cons, show xs.toFinset = R.erase 0 by simp [xs], Finset.insert_erase hR₀]
  have hbound (j : ℕ) (hj : j ∈ xs) : 0 < j ∧ j < e := by
    have hj' : j ∈ R.erase 0 := by simpa [xs] using hj
    obtain ⟨hj₀, hjR⟩ := Finset.mem_erase.mp hj'
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hjR
    exact ⟨Nat.pos_of_ne_zero hj₀, v.val_lt⟩
  have hlabels (j : ℕ) (hj : j ∈ 0 :: xs) : ∃ v ∈ Q, (1 : ZMod e) * v = (j : ZMod e) := by
    have hj' : j ∈ R := hlist ▸ List.mem_toFinset.mpr hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj'
    exact ⟨v, hv, by rw [one_mul, ZMod.natCast_zmod_val]⟩
  have hmiss : b.val ∉ power e (0 :: xs) 8 := by
    intro h
    obtain ⟨v, hv, he⟩ := power_list_lifts hlabels 8 b.val h
    rw [one_mul, ZMod.natCast_zmod_val] at he
    exact hm (he ▸ hv)
  refine ⟨b, Q, xs, hb₀, b.val_lt, hdiv, hQcard, hlen, hxs, hbound, hlabels, hmiss, ?_⟩
  filter_upwards [hb, hclass, hact, hQ] with n hbn hcn han hQn
  exact ⟨hbn, hcn.2, han.2.1, hQn⟩

private theorem fixed_eight_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} {T : ℕ → ℕ} {e p rank : ℕ} [NeZero e] (hd : 0 < e) (hdp : p ∣ e) (hd₀ : p ∣ 4620)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hal : dualStart ≤ a) (har : a ≤ highStart) (hb : 8 * t ≤ 1 + a)
    (hex : a / 7 < windowMass P a t)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hact : ∀ᶠ n in U, FixedEightQuotient (S n) n (leastPositive (S n)) e (T n))
    (hrank : ∀ᶠ n in U, ((rowResidues (S n) (leastPositive (S n)) (T n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)).card = rank)
    (hpair : (((NQ.ofFrac 12 7).val : ℚ) : ℝ) = 2 - (2 * (rank : ℝ) - (2 / 7) * e))
    (hscore : ∀ b : ℕ, 0 < b → b < e → b % p = 0 → ∀ xs : List ℕ,
      xs.length + 1 = rank → xs.Pairwise (· > ·) → (∀ j ∈ xs, 0 < j ∧ j < e) →
      b ∉ power e (0 :: xs) 8 → ∀ w : ℕ → ℝ, WidthRows (fixedEightGate e b) (0 :: xs) w →
      ((List.range e).map w).sum ≤ ((fixedEightGate e b).total.val : ℝ)) :
    P cutoff ≤ ((fixedEightGate e 0).total.val : ℝ) / e := by
  obtain ⟨b, Q, xs, hb₀, hbl, hdiv, hcard, hlen, hxs, hlabels, hlift, hmiss, hfixed⟩ :=
    fixed_support hdp hd₀ hclass hact hrank
  let x := fun n => leastPositive (S n)
  let g := fixedEightGate e b.val
  have ha : 0 < a := (by norm_num [dualStart] : 0 < dualStart).trans_le hal
  have hx : IsActualPeriod U S x a := minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hu : IsUnit ((1 : ℕ) : ZMod e) := by simp
  have hlow : (g.scaleLo.val : ℝ) ≤ a := by norm_num [g, fixedEightGate, NQ.val_ofFrac, dualStart] at hal ⊢; linarith
  have hhigh : a ≤ (g.scaleHi.val : ℝ) := by simpa [g, fixedEightGate, NQ.val_ofFrac, highStart] using har
  have hcut : (g.cutoff.val : ℝ) = cutoff := by norm_num [g, fixedEightGate, NQ.val_ofFrac, cutoff]
  have htarget : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = g.target := by
    filter_upwards [hfixed] with n hn
    rw [Nat.cast_one, one_mul, hn.1]
    exact (ZMod.natCast_zmod_val _).symm
  have hs : (0 : ℝ) ≤ g.cutoff.val := by exact_mod_cast NQ.val_nonneg g.cutoff
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs hd hu
  have hpair' : (g.pair.val : ℝ) = 2 - (2 * (Q.card : ℝ) - (2 / 7) * e) := by
    rw [hcard]
    exact hpair
  have hrows (h : ℕ) (hh : 2 ≤ h) (_ : h ≤ g.tailLimit) (j : ℕ) (hj : j ∈ power g.order (0 :: xs) h) :
      ProfileTail U S ((1 : ℕ) : ZMod e) (j : ZMod e) (height g h).val := by
    have hu' : IsUnit (1 : ZMod e) := isUnit_one
    have htail := eight_gate_profile_tails (g := g) (Q := Q) (v := (1 : ZMod e)) (rate := 2 / 7)
      hd hu' hx hP.le_atTop hT hz (hfixed.mono fun _ hn => hn.2) hlift
      (by linarith only [hex]) hb hlow hhigh
      (by norm_num [g, fixedEightGate, NQ.val_ofFrac]) rfl rfl hpair'
      (by norm_num [g, fixedEightGate, NQ.val_ofFrac]) (by norm_num [g, fixedEightGate, NQ.val_ofFrac]) h hh j hj
    unfold ProfileTail at htail ⊢
    intro ε hε
    filter_upwards [htail ε hε] with n hn z hz hheight
    apply hn z _ hheight
    change (1 : ZMod e) * (z : ZMod e) = (j : ZMod e)
    simpa only [Nat.cast_one] using hz
  let w (r : ℕ) := if r = 0 ∨ r ∈ E then D.mass r else 0
  have hw : WidthRows g (0 :: xs) w := pure_widthRows_of_tails D hP hu hlow
    (by norm_num [g, fixedEightGate, NQ.val_ofFrac]) hb₀ hbl htarget hrows
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_range.mpr hd
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hr)).2
  have hsum : ((List.range e).map w).sum = (e : ℝ) * P g.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ r ∈ insert 0 E, w r := (Finset.sum_subset hsub fun r _ hr =>
        ite_eq_right (fun h => hr (Finset.mem_insert.mpr h))).symm
      _ = ∑ r ∈ insert 0 E, D.mass r := Finset.sum_congr rfl fun r hr => ite_eq_left (Finset.mem_insert.mp hr)
      _ = _ := D.total.symm
  have hbound := hscore b.val hb₀ hbl hdiv xs hlen hxs hlabels hmiss w hw
  rw [hsum, hcut, mul_comm] at hbound
  apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
  exact hbound

/-- The fixed order-13 and order-27 eighth powers satisfy their physical width scores. -/
theorem remainingPureEight : RemainingPureEight := by
  intro U S P a t e T hP hclass hal har hex _ hb hviol he hT hz hact
  rcases he with rfl | rfl
  · have hrank : ∀ᶠ n : ℕ in U, ((rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 13)).card = 2 := hact.mono fun _ hn => by
      obtain ⟨-, -, -, -, -, h⟩ := hn
      rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · omega
      · omega
    have h := fixed_eight_profile (p := 1) (rank := 2) (by decide : 0 < 13) (by decide) (by decide)
      hP hclass hal har hb hviol hT hz hact hrank (by norm_num [NQ.val_ofFrac]) (by
        intro b hb₀ hb₁ _ xs hlen hxs hbound hmiss w hw
        exact fixedEight13_score hb₀ hb₁ (by omega) hxs hbound hmiss hw)
    norm_num [fixedEightGate, NQ.val_ofFrac, bound] at h hex
    linarith only [h, hex]
  · have hrank : ∀ᶠ n : ℕ in U, ((rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 27)).card = 4 := hact.mono fun _ hn => by
      obtain ⟨-, -, -, -, -, h⟩ := hn
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · omega
      · exact h
    have h := fixed_eight_profile (p := 3) (rank := 4) (by decide : 0 < 27) (by decide) (by decide)
      hP hclass hal har hb hviol hT hz hact hrank (by norm_num [NQ.val_ofFrac]) (by
        intro b hb₀ hb₁ hb₃ xs hlen hxs hbound hmiss w hw
        exact fixedEight27_score hb₀ hb₁ hb₃ (by omega) hxs hbound hmiss hw)
    norm_num [fixedEightGate, NQ.val_ofFrac, bound] at h hex
    linarith only [h, hex]

/-- The fixed Row 2 eighth-word cap is supplied by the three checked actual orders. -/
theorem eighth_window {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hal : dualStart ≤ a) (har : a ≤ highStart) (hex : bound < P cutoff) (ht : 0 ≤ t)
    (hb : 8 * t ≤ 1 + a) : windowMass P a t ≤ a / 7 :=
  eighth_window_of_remaining remainingPureEight hP hclass hal har hex ht hb

end Erdos361.Row2
