module

public import Erdos361.Certificates.T5bSeven.Bounds
public import Erdos361.UpperBound.Anchors.A15.HighSevenQuotient
public import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.Certificates.A15Powers.Sound
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The fourth-slot sevenfold gate on the 420 class

On multiples of `420` with `a ≥ 41/1000`, a window through `t ≤ 7/23 - 4 · 41/1000` with
`7 t ≤ 1 + a` carries at most `a/6`; rows 21 and 26 use it at `t = s - 4a`. A strict violation
has one of the ranks of `A15Powers.sevenRanks`: order 9 cannot omit a multiple of 3, order 11
is closed by per-label caps, and the three larger orders by the nested sixfold and sevenfold
tails, each with `P(7/23) ≤ 3/55`. The proof is that of `A15.highSevenGate` with the gate
`Certificates.T5bSeven.seven420` in place of `A15Powers.sevenGate`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.T5b

open Shared T6 A15 Certificates Certificates.A15Powers Certificates.T5bSeven

/-- The sample `7/23 - 4 · 41/1000` supplies the ordinary and shortened tail heights. -/
theorem sevenFourth_profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z : ℝ} {e b : ℕ} {Q : Finset (ZMod e)}
    (he : 0 < e) (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q)
    (hrank : (e, Q.card) ∈ sevenRanks) (hviol : (1 / 6 : ℝ) * a < z)
    (ht : t ≤ 807 / 5750) (ha₀ : 41 / 1000 ≤ a) (ha₁ : a ≤ 807 / 5750)
    {h : ℕ} (hh : 2 ≤ h) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin h => Q)) :
    ProfileTail U S (1 : ZMod e) r (height (seven420 e b Q.card) h).val := by
  let g := seven420 e b Q.card
  let k := Nat.div h 2
  let p : ℝ := g.pair.val
  let cap : ℝ := 807 / 5750
  have hp := pair_eq (b := b) hrank
  have hp₁ : 1 ≤ p := by
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hp.2.1
  have hp₂ : p ≤ 2 := by
    simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hp.2.2
  have hpair := congrArg (Rat.cast : ℚ → ℝ) hp.1
  push_cast at hpair
  change p = 2 - (2 * (Q.card : ℝ) - (1 / 3 : ℝ) * e) at hpair
  have hrank' : 2 * (Q.card : ℝ) - 1 ≤ (1 / 3 : ℝ) * e := by linarith only [hpair, hp₁]
  have hviol' : (1 / 3 : ℝ) * a < z + z := by linarith only [hviol]
  have hbase : 0 ≤ 2 * cap - p * a := by
    have hm := mul_le_mul_of_nonneg_right hp₂ hx.pos.le
    dsimp [cap]
    linarith only [hm, ha₁]
  let test := NQ.le (NQ.ofNat 1) (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2)))
  by_cases htest : test = true
  · have htest' := (NQ.le_iff _ _).mp htest
    have hnum : 1 ≤ (k : ℝ) * max (2 * p - 2) 0 := by
      simpa [p, NQ.val_ofNat, NQ.val_nsmul, NQ.val_tsub, Rat.cast_max] using
        (show ((NQ.ofNat 1).val : ℝ) ≤
          (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))).val from by exact_mod_cast htest')
    rw [max_eq_left (by linarith only [hp₁])] at hnum
    have hfit : 1 ≤ 2 * (k : ℝ) * (1 - (2 * (Q.card : ℝ) - (1 / 3 : ℝ) * e)) := by
      nlinarith only [hnum, congrArg (fun u : ℝ => 2 * (k : ℝ) * u) hpair]
    have htail := pure_profile_tail he hh hx hl hT hz hQ hrank' hviol' ht hbase
      (Or.inr ⟨hpair, hfit⟩) hr
    apply htail.transport _ (fun _ hw => hw)
    change (h : ℝ) * cap - (k : ℝ) * p * a ≤ (height g h).val
    change NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))) = true at htest
    have hheight : (height g h).val =
        max ((h : ℝ) * cap - (k : ℝ) * (p * (41 / 1000))) 0 := by
      unfold height
      rw [ite_eq_left htest]
      change ((NQ.tsub (NQ.nsmul h (NQ.ofFrac 807 5750))
        (NQ.nsmul k (NQ.mul g.pair (NQ.ofFrac 41 1000)))).val : ℝ) = _
      norm_num [cap, p, NQ.val_tsub, NQ.val_nsmul, NQ.val_mul, NQ.val_ofNat,
        NQ.val_ofFrac, Rat.cast_max]
    rw [hheight]
    apply le_max_of_le_left
    have hnonneg : 0 ≤ (k : ℝ) * p :=
      mul_nonneg (Nat.cast_nonneg k) (by linarith only [hp₁])
    nlinarith only [mul_le_mul_of_nonneg_left ha₀ hnonneg]
  · have hbase' : 0 ≤ 2 * cap - (0 : ℝ) * a := by norm_num [cap]
    have htail := pure_profile_tail he hh hx hl hT hz hQ hrank' hviol' ht hbase' (Or.inl rfl) hr
    apply htail.transport _ (fun _ hw => hw)
    change (h : ℝ) * cap - ((h / 2 : ℕ) : ℝ) * 0 * a ≤ (height g h).val
    change ¬ NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))) = true at htest
    unfold height
    rw [ite_eq_right htest]
    norm_num [g, seven420, cap, NQ.val_nsmul, NQ.val_ofFrac]

private theorem power_step {e : ℕ} {Q : Finset (ZMod e)} (hz : 0 ∈ Q) (h : ℕ) :
    sumFinset (fun _ : Fin h => Q) ⊆ sumFinset (fun _ : Fin (h + 1) => Q) := by
  intro r hr
  exact Finset.mem_add.mpr ⟨r, hr, 0, hz, add_zero r⟩

private theorem indicator_sum {e : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.range e) (c : ℝ) :
    (∑ i ∈ Finset.range e, if i ∈ B then c else 0) = (B.card : ℝ) * c := by
  rw [← Finset.sum_filter]
  have h : (Finset.range e).filter (· ∈ B) = B := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hr => ⟨hB hr, hr⟩⟩
  rw [h]
  simp

/-- The physical tails at lengths six and seven bound `P(7/23)` by `3/55` in each larger
order. -/
theorem sevenFourth_integral_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} (he : 0 < e) (hP : StandingProfile U S P a)
    (ha : 41 / 1000 ≤ a) {b : ZMod e} {Q : Finset (ZMod e)} (hzero : 0 ∈ Q)
    (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (haper : Aperiodic (sumFinset (fun _ : Fin 7 => Q)))
    (hrank : (e, Q.card) ∈ sevenIntegralRanks) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htails : ∀ h, 2 ≤ h → ∀ r ∈ sumFinset (fun _ : Fin h => Q),
      ProfileTail U S (1 : ZMod e) r (height (seven420 e 0 Q.card) h).val) :
    P (7 / 23) ≤ 3 / 55 := by
  have : NeZero e := ⟨he.ne'⟩
  let g := seven420 e 0 Q.card
  let A : ℝ := 41 / 1000
  let C : ℝ := 7 / 23
  let f (h : ℕ) : ℝ := 1 - (height g h).val
  let W (h : ℕ) := sumFinset (fun _ : Fin h => Q)
  let B (h : ℕ) := (W h).image (fun r => (b - r).val)
  let c₆ := C - f 7
  let c₇ := f 7 - A
  have hC : 0 ≤ C := by norm_num [C]
  have hAC : A ≤ C := by norm_num [A, C]
  have hAcast : (g.scaleLo.val : ℝ) = A := by
    norm_num [g, seven420, A, Certificates.NQ.val_ofFrac]
  have hCcast : (g.cutoff.val : ℝ) = C := by
    norm_num [g, seven420, C, Certificates.NQ.val_ofFrac]
  have hfn (h : ℕ) : ((1 - (height g h).val : ℚ) : ℝ) = f h := by simp [f]
  have hn := integral_bound hrank
  change g.cutoff.val ≤ 1 - (height g 6).val ∧ (1 - (height g 7).val) ≤ g.cutoff.val ∧
    g.scaleLo.val ≤ (1 - (height g 7).val) ∧ _ at hn
  have h6 : C ≤ f 6 := by
    rw [← hCcast, ← hfn]
    exact_mod_cast hn.1
  have h7 : f 7 ≤ C := by
    rw [← hCcast, ← hfn]
    exact_mod_cast hn.2.1
  have hA7 : A ≤ f 7 := by
    rw [← hAcast, ← hfn]
    exact_mod_cast hn.2.2.1
  have h₆₀ : 0 ≤ c₆ := sub_nonneg.mpr h7
  have h₇₀ : 0 ≤ c₇ := sub_nonneg.mpr hA7
  have hnum : (e : ℝ) * (C - A) - (6 * ((Q.card : ℝ) - 1) + 1) * c₆ -
      (7 * ((Q.card : ℝ) - 1) + 1) * c₇ ≤ (3 / 55 : ℝ) * e := by
    have hr := (Rat.cast_le (K := ℝ)).mpr hn.2.2.2
    push_cast at hr
    rw [hCcast, hAcast] at hr
    exact hr
  have hBsub (h : ℕ) : B h ⊆ Finset.range e := by
    intro r hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  have hBcard (h : ℕ) : (B h).card = (W h).card := by
    apply Finset.card_image_of_injective
    intro v u h
    apply sub_right_injective
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod e) h
  have hBzero {h : ℕ} (hh : W h ⊆ W 7) : 0 ∉ B h := by
    intro hm
    obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp hm
    have heq : b - v = 0 := by
      simpa only [ZMod.natCast_zmod_val, Nat.cast_zero] using
        congrArg (Nat.cast : ℕ → ZMod e) hval
    exact hmiss ((sub_eq_zero.mp heq).symm ▸ hh hv)
  have hW67 : W 6 ⊆ W 7 := power_step hzero 6
  have hBcount (h : ℕ) (hl : 1 ≤ h) (hu : h ≤ 7) :
      (h : ℝ) * ((Q.card : ℝ) - 1) + 1 ≤ (B h).card := by
    have hA : Aperiodic (W h) := (aperiodic_initial (fun _ : Fin 7 => Q) haper h hu)
    have hc := sum_card_le_of_aperiodic hl (fun _ : Fin h => Q) (fun _ => ⟨0, hzero⟩) hA
    have hc' : h * Q.card ≤ (W h).card + (h - 1) := by
      simpa [Finset.sum_const, mul_comm] using hc
    have hcR := (show (h : ℝ) * Q.card ≤ ((W h).card : ℝ) + ((h - 1 : ℕ) : ℝ) from by
      exact_mod_cast hc')
    rw [Nat.cast_sub hl, Nat.cast_one, ← hBcard] at hcR
    linarith only [hcR]
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData (u := 1) hP hC he
    (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod e)))
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hbase (i : ℕ) : w i ≤ C - A := by
    by_cases hi : i = 0
    · subst i
      simpa [w, A] using D.zero_mass.trans (sub_le_sub_left (le_min ha hAC) C)
    · by_cases hi' : i ∈ E
      · simp only [w, ite_eq_left (Or.inr hi')]
        exact (D.packing i hi').trans
          (sub_le_sub_left (ha.trans (first_height_ge_minimum D hP hi')) C)
      · simp only [w, ite_eq_right (not_or_intro hi hi')]
        exact sub_nonneg.mpr hAC
  have htailWidth (h : ℕ) (hh : 2 ≤ h) (hsub : W h ⊆ W 7) {i : ℕ} (hi : i ∈ B h) :
      w i ≤ max (C - f h) 0 := by
    have hi₀ : i ≠ 0 := fun h => hBzero hsub (h ▸ hi)
    by_cases hi' : i ∈ E
    · obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp hi
      have heq : (i : ZMod e) = b - v := by
        simpa only [ZMod.natCast_zmod_val] using (congrArg (Nat.cast : ℕ → ZMod e) hval).symm
      have hres : (∑ _ : Fin 1, (i : ZMod e)) + v = b := by simp [heq]
      have hH : (0 : ℝ) ≤ (height g h).val := by exact_mod_cast Certificates.NQ.val_nonneg _
      have htail' : ProfileTail U S ((1 : ℕ) : ZMod e) v (height g h).val := by
        simpa only [Nat.cast_one] using htails h hh v hv
      have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = b := by
        simpa only [Nat.cast_one, one_mul] using hb
      have hcost := word_width_le_of_tail D hP
        (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod e)))
        hH htail' hb' (fun _ : Fin 1 => i) (fun _ => hi') hres
      simp only [w, ite_eq_left (Or.inr hi')]
      apply le_max_of_le_left
      simp only [Fin.sum_univ_one, Nat.cast_one, one_mul] at hcost
      dsimp [f]
      linarith only [hcost]
    · simp only [w, ite_eq_right (not_or_intro hi₀ hi')]
      exact le_max_right _ _
  have hcredit (i : ℕ) (h : ℕ) (c : ℝ) (hc : 0 ≤ c) : (if i ∈ B h then c else 0) ≤ c := by
    split
    · rfl
    · exact hc
  have hrow (i : ℕ) :
      w i ≤ C - A - (if i ∈ B 6 then c₆ else 0) - (if i ∈ B 7 then c₇ else 0) := by
    by_cases hi₆ : i ∈ B 6
    · rw [ite_eq_left hi₆]
      have hi := htailWidth 6 (by decide) hW67 hi₆
      rw [max_eq_right (sub_nonpos.mpr h6)] at hi
      have h₇ := hcredit i 7 c₇ h₇₀
      dsimp [c₆, c₇] at *
      linarith only [hi, h₇]
    rw [ite_eq_right hi₆]
    by_cases hi₇ : i ∈ B 7
    · rw [ite_eq_left hi₇]
      have hi := htailWidth 7 (by decide) le_rfl hi₇
      rw [max_eq_left (sub_nonneg.mpr h7)] at hi
      dsimp [c₇]
      linarith only [hi]
    rw [ite_eq_right hi₇, sub_zero, sub_zero]
    exact hbase i
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr he
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ∑ i ∈ Finset.range e, w i = (e : ℝ) * P C := by
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  have hc := Finset.sum_le_sum (s := Finset.range e) (fun i _ => hrow i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    hsum] at hc
  rw [indicator_sum (hBsub 6), indicator_sum (hBsub 7)] at hc
  have hsix := mul_le_mul_of_nonneg_right (hBcount 6 (by decide) (by decide)) h₆₀
  have hseven := mul_le_mul_of_nonneg_right (hBcount 7 (by decide) (by decide)) h₇₀
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  apply (mul_le_mul_iff_right₀ heR).mp
  change (e : ℝ) * P C ≤ (e : ℝ) * (3 / 55)
  rw [← mul_sub] at hc
  have hcharges := sub_le_sub (sub_le_sub (le_refl ((e : ℝ) * (C - A))) hsix) hseven
  exact hc.trans (hcharges.trans (hnum.trans_eq (mul_comm _ _)))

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

/-- Order 11 at rank two bounds `P(7/23)` by `5078/94875`. -/
theorem sevenFourth_eleven_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 41 / 1000 ≤ a)
    {b : ZMod 11} {Q : Finset (ZMod 11)} (hQ : Q.card = 2) (hz : 0 ∈ Q)
    (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htails : ∀ h, 2 ≤ h → ∀ r ∈ sumFinset (fun _ : Fin h => Q),
      ProfileTail U S (1 : ZMod 11) r (height (seven420 11 0 Q.card) h).val) :
    P (7 / 23) ≤ 5078 / 94875 := by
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
    rw [mul_zero, ← ZMod.natCast_zmod_val (v * r), ← show j = (v * r).val from rfl, h,
      Nat.cast_zero]))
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
  let g := seven420 11 1 2
  have hg (h : ℕ) : height (seven420 11 0 Q.card) h = height g h := by rw [hQ]; rfl
  have hrows (h : ℕ) (hh : 2 ≤ h) (_ : h ≤ g.tailLimit) (i : ℕ)
      (hi : i ∈ power g.order [0, j] h) :
      ProfileTail U S v (i : ZMod g.order) (height g h).val := by
    obtain ⟨y, hy, hy'⟩ := power_list_lifts hlift h i hi
    have htail := htails h hh y hy
    rw [hg] at htail
    exact htail.transport le_rfl fun z hz' => by
      rw [one_mul]
      exact hu'.mul_left_cancel (hz'.trans hy'.symm)
  have hc : (g.cutoff.val : ℝ) = 7 / 23 := by norm_num [g, seven420, NQ.val_ofFrac]
  have hC : (0 : ℝ) ≤ g.cutoff.val := by rw [hc]; norm_num
  have hu'' : IsUnit (u.val : ZMod g.order) := hu'
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hC (by decide : 0 < g.order) hu''
  have htarget : ∀ᶠ n : ℕ in U, (u.val : ZMod g.order) * (n : ZMod g.order) = g.target :=
    hb.mono fun n hn => by
      change (u.val : ZMod 11) * (n : ZMod 11) = 1
      rwa [hn]
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows g [0, j] w := pure_widthRows_of_tails D hP hu''
    (by simpa [g, seven420, NQ.val_ofFrac] using ha)
    (by norm_num [g, seven420, NQ.val_ofFrac]) (by decide) (by decide) htarget hrows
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
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  have hbound := eleven_score hj₀ hj₁ hword hw
  rw [hsum, hc] at hbound
  norm_num [seven420, NQ.val_ofFrac] at hbound ⊢
  linarith only [hbound]

private theorem seven_rank_split {e r : ℕ} (h : (e, r) ∈ sevenRanks) :
    (e = 9 ∧ r = 2) ∨ (e = 11 ∧ r = 2) ∨ (e, r) ∈ sevenIntegralRanks := by
  simpa only [sevenRanks, sevenIntegralRanks, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] using h

/-- **The fourth-slot sevenfold gate on the 420 class.** On multiples of `420`, at scales
`41/1000 ≤ a ≤ 807/5750`, if `P(7/23) > 3/55`, every window through `t` with
`0 ≤ t ≤ 7/23 - 4 · 41/1000` and `7 t ≤ 1 + a` has mass at most `a/6`. -/
theorem sevenFourthGate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 41 / 1000 ≤ a) (ha₁ : a ≤ 807 / 5750) (hex : 3 / 55 < P (7 / 23)) {t : ℝ}
    (ht : 0 ≤ t) (hsmall : t ≤ 807 / 5750) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ a / 6 := by
  by_contra! hstrict
  let x := fun n => leastPositive (S n)
  have ha : 0 < a := by linarith only [ha₀]
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  obtain ⟨e, T, b, Q, he, hr, hz, hmiss, haper, hT, hm, hQ⟩ :=
    exists_highSeven_profile hP hx hclass ht hbudget hstrict
  have htails (h : ℕ) (hh : 2 ≤ h) (r : ZMod e) (hr' : r ∈ sumFinset (fun _ : Fin h => Q)) :
      ProfileTail U S (1 : ZMod e) r (height (seven420 e 0 Q.card) h).val :=
    sevenFourth_profile_tail he hx hP.le_atTop hT hm (hQ.mono fun _ hn => hn.2)
      hr (by linarith only [hstrict]) hsmall ha₀ ha₁ hh hr'
  have hb := hQ.mono fun _ hn => hn.1
  rcases seven_rank_split hr with ⟨rfl, hrank⟩ | ⟨rfl, hrank⟩ | hlarge
  · exact order_nine_impossible (hclass.mono fun _ hn => hn.1) hb hrank hz hmiss
  · have h := sevenFourth_eleven_profile_le hP ha₀ hrank hz hmiss hb htails
    linarith only [h, hex]
  · exact hex.not_ge (sevenFourth_integral_profile_le he hP ha₀ hz hmiss haper hlarge hb htails)

end Erdos361.T5b
