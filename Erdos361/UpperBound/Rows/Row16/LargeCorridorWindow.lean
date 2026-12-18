module

public import Erdos361.UpperBound.Rows.Row16.LargeCorridorDonors
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row16.LargeSelfPair
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The last-window cap and the complete late Row 16 large-minimum bound -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row16

private theorem prefix_label_support {S : AddSubmonoid ℕ} {n x T e : ℕ} {C : Finset (ZMod e)}
    (Q : T2.PowerQuotient S n x T 3 e C) :
    ∑ r ∈ C, (labelMembers S T e r).card = semigroupPrefixCard S T := by
  classical
  let _ : NeZero e := ⟨Q.order_pos.ne'⟩
  rw [← sum_labelMembers_card (e := e)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ hr
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨_, hT, hzS, hzr⟩ := mem_labelMembers.mp hz
  apply hr
  rw [← hzr, ← Q.projection, ← ZMod.cast_natCast Q.order_dvd z]
  exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hzS hT)

private theorem prefix_label_pack {S : AddSubmonoid ℕ} {T e : ℕ} (he : 0 < e) (r : ZMod e) :
    e * (labelMembers S T e r).card ≤ T - leastPositive S + e := by
  apply card_mul_le_of_same_label he _ r
  intro z hz
  obtain ⟨hpos, hT, hzS, hzr⟩ := mem_labelMembers.mp hz
  exact ⟨Nat.sInf_le ⟨hpos, hzS⟩, hT, hzr⟩

private theorem orderEight_odd_fiber {S : AddSubmonoid ℕ} {n T : ℕ} {r : ZMod 8}
    (homit : n ∉ S) (hx : n ≤ 8 * leastPositive S) (hT : 3 * T ≤ n)
    (hb : (n : ZMod 8) = 4) (hr : 4 * r = 4) :
    64 * (labelMembers S T 8 r).card ≤ n + 52 := by
  classical
  let F := labelMembers S T 8 r
  let D := F + F
  let E := D.image (n - ·)
  have hD (z : ℕ) (hz : z ∈ D) :
      z ∈ S ∧ 2 * leastPositive S ≤ z ∧ z ≤ 2 * T ∧ (z : ZMod 8) = r + r := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨hu₀, huT, huS, hur⟩ := mem_labelMembers.mp hu
    obtain ⟨hv₀, hvT, hvS, hvr⟩ := mem_labelMembers.mp hv
    have hu₁ : leastPositive S ≤ u := Nat.sInf_le ⟨hu₀, huS⟩
    have hv₁ : leastPositive S ≤ v := Nat.sInf_le ⟨hv₀, hvS⟩
    exact ⟨S.add_mem huS hvS, by omega, by omega, by simp [hur, hvr]⟩
  have hDcard : 2 * F.card ≤ D.card + 1 := by
    rcases F.eq_empty_or_nonempty with h | h
    · rw [h]; simp
    · have hg := Shared.sumsetGrowth 2 (fun _ => F) (by decide) (fun _ => h)
      rw [T2.constant_sumFinset, two_nsmul] at hg
      simpa [D, two_mul] using hg
  have hEcard : E.card = D.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv huv
    change n - u = n - v at huv
    have h₁ := (hD u hu).2.2.1
    have h₂ := (hD v hv).2.2.1
    omega
  have hsep : Disjoint D E := by
    refine Finset.disjoint_left.mpr fun z hz hE => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hE
    have hwb : w ≤ n := by have := (hD w hw).2.2.1; omega
    apply homit
    simpa only [Nat.sub_add_cancel hwb] using S.add_mem (hD _ hz).1 (hD _ hw).1
  have hcap := card_mul_le_of_same_label (e := 8) (lo := n / 4) (hi := n - n / 4)
    (by decide) (D ∪ E) (r + r) (fun z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨_, hlo, hhi, hrz⟩ := hD z hz
        exact ⟨by omega, by omega, hrz⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨_, hlo, hhi, hrw⟩ := hD w hw
        have hwb : w ≤ n := by omega
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.cast_sub hwb, hb, hrw, ← hr]
        ring)
  rw [Finset.card_union_of_disjoint hsep, hEcard] at hcap
  change 64 * F.card ≤ n + 52
  omega

private theorem orderEight_prefix_count {S : AddSubmonoid ℕ} {n T e : ℕ} {C : Finset (ZMod e)}
    (he : e = 8) (Q : T2.PowerQuotient S n (leastPositive S) T 3 e C) (hC : 3 * C.card = e + 1)
    (h60 : 60 ∣ n) (homit : n ∉ S) (hx : n ≤ 8 * leastPositive S) (hT : 3 * T ≤ n)
    (hxT : leastPositive S ≤ T) :
    (semigroupPrefixCard S T : ℝ) ≤ (11 / 192 : ℝ) * n + 3 := by
  classical
  subst e
  have h₄ : 4 ∣ n := (by decide : 4 ∣ 60).trans h60
  have h₈ := Q.omits_order
  have hm : n % 8 = 4 := by omega
  have hb : (n : ZMod 8) = 4 := by
    rw [← ZMod.natCast_zmod_val (n : ZMod 8), ZMod.val_natCast, hm]
    norm_num
  have hmiss := Q.omits
  rw [hb, show (3 : ℕ) • C = C + C + C by rw [show 3 = 2 + 1 by decide, succ_nsmul, two_nsmul]] at hmiss
  have hodd (r : ZMod 8) (hr : r ∈ C.erase 0) : 4 * r = 4 := by
    obtain ⟨hr₀, hrC⟩ := Finset.mem_erase.mp hr
    fin_cases r <;> try decide
    · contradiction
    · exfalso
      exact hmiss (Finset.add_mem_add (Finset.add_mem_add hrC hrC) Q.zero)
    · exfalso
      exact hmiss (Finset.add_mem_add (Finset.add_mem_add hrC Q.zero) Q.zero)
    · exfalso
      exact hmiss (Finset.add_mem_add (Finset.add_mem_add hrC hrC) Q.zero)
  have hsum (r : ZMod 8) (hr : r ∈ C.erase 0) :
      ((labelMembers S T 8 r).card : ℝ) ≤ (n + 52) / 64 := by
    have h := orderEight_odd_fiber homit hx hT hb (hodd r hr)
    have h' : (64 : ℝ) * (labelMembers S T 8 r).card ≤ n + 52 := by exact_mod_cast h
    linarith
  have hcard : (C.erase 0).card = 2 := by rw [Finset.card_erase_of_mem Q.zero]; omega
  have htwo := Finset.sum_le_sum hsum
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at htwo
  have hzero := prefix_label_pack (S := S) (T := T) (e := 8) (by decide) 0
  have hzero' : (8 : ℝ) * (labelMembers S T 8 0).card ≤ (T : ℝ) - leastPositive S + 8 := by
    rw [← Nat.cast_sub hxT]
    exact_mod_cast hzero
  have htotal := prefix_label_support Q
  rw [← Finset.sum_erase_add _ _ Q.zero] at htotal
  have htotal' : (∑ r ∈ C.erase 0, ((labelMembers S T 8 r).card : ℝ)) +
      (labelMembers S T 8 0).card = semigroupPrefixCard S T := by exact_mod_cast htotal
  have hx' : (n : ℝ) ≤ 8 * leastPositive S := by exact_mod_cast hx
  have hT' : (3 : ℝ) * T ≤ n := by exact_mod_cast hT
  norm_num at htwo
  linarith

private theorem window_cap_on_triangle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hs₀ : 5 / 16 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : (6 - 16 * s) / 7 ≤ a) (ha₁ : a ≤ 1 / 7)
    (hex : (2 * s - 1 / 6) / 7 < P s) : windowMass P a s ≤ a / 3 := by
  classical
  by_contra! hW
  let x n := leastPositive (S n)
  let T (n : ℕ) := ⌊s * n⌋₊
  let R n := rowResidues (S n) (x n) (T n)
  let δ := (windowMass P a s - a / 3) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have ha' : 2 / 15 ≤ a := by linarith only [hs₁, ha₀]
  have ha : 0 < a := by linarith
  have hs : 0 ≤ s := by linarith
  have hT := Shared.tendsto_div_of_abs_sub_le hP.le_atTop
    (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hR : Tendsto (fun n : ℕ => ((R n).card : ℝ) / n) U (𝓝 (windowMass P a s)) :=
    Shared.projectedPrefixLimit U S P x a hP.toIsProfile (leastPositive_actualPeriod hP ha) T s hT
  have hx := (leastPositive_actualPeriod hP ha).tendsto
  have hlarge : ∀ᶠ n in U, (x n : ℝ) / 3 + δ * n < (R n).card := by
    have hlim := (hx.div_const (3 : ℝ)).add (tendsto_const_nhds (x := δ))
    filter_upwards [hlim.eventually_lt hR (by dsimp [δ]; linarith),
      hP.le_atTop (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    change ((x n : ℝ) / n) / 3 + δ < (R n).card / (n : ℝ) at h
    have ht := mul_lt_mul_of_pos_right h hn'
    have heq : (((x n : ℝ) / n) / 3) * n = (x n : ℝ) / 3 := by field_simp
    rw [add_mul, heq, div_mul_cancel₀ _ hn'.ne'] at ht
    exact ht
  have hns : ∀ᶠ n in U, 3 * T n + 1 ≤ n := by
    filter_upwards [hP.le_atTop (eventually_ge_atTop 20)] with n hn
    have hNR : (20 : ℝ) ≤ n := by exact_mod_cast hn
    have hfloor : (T n : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))
    have hbound := mul_le_mul_of_nonneg_right hs₁ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    exact_mod_cast (show (3 : ℝ) * T n + 1 ≤ n by linarith)
  have hx₀ : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hx.eventually (lt_mem_nhds ha)] with n hn
    change 0 < (x n : ℝ) / n at hn
    by_contra! hn'
    have hzero : x n = 0 := by omega
    simp [hzero] at hn
  have hxT : ∀ᶠ n in U, x n ≤ T n := by
    filter_upwards [hx.eventually (gt_mem_nhds (show a < s by linarith)),
      hP.le_atTop (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact Nat.le_floor ((div_lt_iff₀ hn').mp h).le
  obtain ⟨E, hE⟩ := exists_nat_gt ((a + 1) / (3 * δ))
  have hraw : ∀ᶠ n in U, ∃ (e : {e : ℕ // e < E}) (C : Finset (ZMod e.val)),
      T2.PowerQuotient (S n) n (x n) (T n) 3 e.val C ∧ 3 * C.card = e.val + 1 := by
    filter_upwards [hP.omits, hlarge, hns, hx₀, hx.eventually (gt_mem_nhds (show a < a + 1 by linarith)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hEx hbud hxn hxb hn₀
    obtain ⟨e, C, Q⟩ := T2.exists_powerQuotient (Row2.leastPositive_mem hxn) hxn hn (by decide : 0 < 3)
      (show 3 * T n + 1 ≤ n + x n by omega)
    have heR : (0 : ℝ) < e := Nat.cast_pos.mpr Q.order_pos
    have hxR : (0 : ℝ) < x n := Nat.cast_pos.mpr hxn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hcapacity : ((R n).card : ℝ) * e ≤ C.card * (x n : ℝ) := by exact_mod_cast Q.capacity
    have hprod := (mul_lt_mul_of_pos_right hEx heR).trans_le hcapacity
    have hcap : (e : ℝ) / 3 < C.card := by
      apply lt_of_mul_lt_mul_right _ hxR.le
      nlinarith only [hprod, mul_pos (mul_pos hδ hnR) heR]
    have hcard : 3 * C.card = e + 1 := by
      have hrank := Q.rank

      have hh : e < 3 * C.card := by exact_mod_cast (show (e : ℝ) < 3 * C.card by linarith)
      omega
    have hcard' : 3 * (C.card : ℝ) = e + 1 := by exact_mod_cast hcard
    have hxe : δ * n * e < (x n : ℝ) / 3 := by
      have heq := congrArg (· * (x n : ℝ)) hcard'
      nlinarith only [hprod, heq]
    have hab : δ * (e : ℝ) < (a + 1) / 3 := by
      apply lt_of_mul_lt_mul_right _ hnR.le
      have hxx := (div_lt_iff₀ hnR).mp hxb
      nlinarith only [hxe, hxx]
    have heE : e < E := by
      have he' : (e : ℝ) < (a + 1) / (3 * δ) := by
        apply (lt_div_iff₀ (show 0 < 3 * δ by positivity)).mpr
        nlinarith only [hab]
      exact_mod_cast he'.trans hE
    exact ⟨⟨e, heE⟩, C, Q, hcard⟩
  obtain ⟨e, he⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hraw
  have he₀ : 0 < e.val := by obtain ⟨n, C, Q, _⟩ := he.exists; exact Q.order_pos
  let _ : NeZero e.val := ⟨he₀.ne'⟩
  obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp he
  obtain ⟨n, ⟨Q, hcard⟩, hn⟩ := (hC.and h60).exists
  have hnot : ¬ e.val ∣ 60 := fun h => Q.omits_order (h.trans hn)
  let e' := e.val
  have horders : e' = 8 ∨ 11 ≤ e' := by
    change ¬ e' ∣ 60 at hnot
    change 3 * C.card = e' + 1 at hcard
    by_contra! h
    have heq : e' = 2 ∨ e' = 5 := by omega
    rcases heq with h | h <;> rw [h] at hnot <;> exact hnot (by decide)
  rcases horders with he₈ | he₁₁
  · have hx₈ := hx.eventually (lt_mem_nhds (show (1 : ℝ) / 8 < a by linarith))
    have hex' : ∀ᶠ n in U, (semigroupPrefixCard (S n) (T n) : ℝ) ≤ (11 / 192 : ℝ) * n + 3 := by
      filter_upwards [hC, h60, hP.omits, hx₈, hns, hxT, hP.le_atTop (eventually_gt_atTop 0)] with n hQ h60n hn hxn hTn hxTn hn₀
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
      have hxR := (lt_div_iff₀ hnR).mp hxn
      have h₈ : n ≤ 8 * x n := by exact_mod_cast (show (n : ℝ) ≤ 8 * x n by linarith)
      exact orderEight_prefix_count he₈ hQ.1 hQ.2 h60n hn h₈ (by omega) hxTn
    have hlim := Shared.profileAlongCutoffs U S P hP.toIsProfile T s hT
    have hright : Tendsto (fun n : ℕ => 11 / 192 + 3 / (n : ℝ)) U (𝓝 (11 / 192 : ℝ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (11 / 192 : ℝ))).add
        ((tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).mono_left hP.le_atTop)
    have hmass : P s ≤ 11 / 192 := le_of_tendsto_of_tendsto hlim hright (by
      filter_upwards [hex', hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
      apply (div_le_iff₀ hnR).mpr
      have hh : (3 / (n : ℝ)) * n = 3 := div_mul_cancel₀ _ hnR.ne'
      rw [add_mul, hh]
      exact hn)
    linarith only [hmass, hs₀, hex]
  · have heR : (0 : ℝ) < e' := by exact_mod_cast he₀
    have hsize : (C.card : ℝ) / e' ≤ 4 / 11 := by
      have hh : (11 : ℝ) ≤ e' := by exact_mod_cast he₁₁
      have hc : 3 * (C.card : ℝ) = (e' : ℝ) + 1 := by exact_mod_cast hcard
      apply (div_le_iff₀ heR).mpr
      linarith
    have hw := hT.sub hx
    have hright : Tendsto (fun n : ℕ => (C.card : ℝ) / e' * ((T n : ℝ) / n - (x n : ℝ) / n) +
        (C.card : ℝ) / n) U (𝓝 ((C.card : ℝ) / e' * (s - a))) := by
      simpa only [add_zero] using (hw.const_mul ((C.card : ℝ) / e')).add
        ((tendsto_const_div_atTop_nhds_zero_nat (C.card : ℝ)).mono_left hP.le_atTop)
    have hlim := Shared.profileAlongCutoffs U S P hP.toIsProfile T s hT
    have hmass := le_of_tendsto_of_tendsto hlim hright (by
      filter_upwards [hC, hxT, hP.le_atTop (eventually_gt_atTop 0)] with n hQ hle hn
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsum := Finset.sum_le_sum (s := C) (fun r _ => prefix_label_pack (S := S n) (T := T n) he₀ r)
      rw [← Finset.mul_sum, prefix_label_support hQ.1, Finset.sum_const, nsmul_eq_mul] at hsum
      have hsum' : (e' : ℝ) * semigroupPrefixCard (S n) (T n) ≤
          C.card * ((T n : ℝ) - x n + e') := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast hsum
      have hc : (C.card : ℝ) / e' * e' = C.card := div_mul_cancel₀ _ heR.ne'
      have hdiv : (semigroupPrefixCard (S n) (T n) : ℝ) ≤
          (C.card : ℝ) / e' * ((T n : ℝ) - x n) + C.card := by
        apply le_of_mul_le_mul_right _ heR
        calc
          _ ≤ _ := by simpa only [mul_comm (e' : ℝ)] using hsum'
          _ = _ := by linear_combination (x n - (T n : ℝ)) * hc
      change (semigroupPrefixCard (S n) (T n) : ℝ) / n ≤
        (C.card : ℝ) / e' * ((T n : ℝ) / n - (x n : ℝ) / n) + (C.card : ℝ) / n
      rw [← sub_div, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hdiv hnR.le)
    have h := mul_le_mul_of_nonneg_right hsize (show 0 ≤ s - a by linarith)
    linarith only [hmass, h, ha₀, hs₁, hex]

/-- The late cutoff branch above twice the Row 16 ramp, including the narrow
translated-donor corridor and the large-minimum self-pair range. -/
theorem large_corridor_scaled {s : ℝ} (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) (2 * ((2 * s - 1 / 6) / 7)) s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha has hex
  have h60 := hS.mono fun _ hn => hn.1
  by_cases ha₁ : 1 / 7 ≤ a
  · exact hex.not_ge (large_self_pair_profile hP h60 hs₀ hs₁ ha₁ has)
  have ha₁' : a ≤ 1 / 7 := le_of_not_ge ha₁
  obtain ⟨hs, htriangle⟩ := large_corridor_triangle hP hS hs₀ hs₁ ha ha₁' hex
  have hW := window_cap_on_triangle hP h60 hs hs₁ htriangle ha₁' hex
  exact hex.not_ge (large_corridor_finish hP h60 hs hs₁ (by linarith) ha₁' hW)

end Erdos361.Row16
