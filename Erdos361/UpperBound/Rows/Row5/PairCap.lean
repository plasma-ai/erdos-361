module

public import Erdos361.UpperBound.Rows.Row5.Assembly
public import Erdos361.UpperBound.General.OriginalRankReceiver
public import Erdos361.UpperBound.General.TruncatedPairs
import Erdos361.Certificates.Row5PairCaps.Data
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.OrderNineReceiver
import Erdos361.UpperBound.General.SaturatedPrimeReceiver
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.Rows.Row5.PairCapBounded
import Erdos361.UpperBound.Rows.Row5.PairCapLarge
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Pair cap on the two Row 5 classes

The analytic reduction dispatches orders 9, 11 and 13 to the small receivers, orders
17 through 199 to bounded rank calculations, and orders from 201 to the integral.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Pointwise BigOperators

namespace Erdos361.Row5

open Shared

/-- A receiver ceiling for the indicated orders, with both physical slots of the actual pair. -/
def PairCeilingOn (d : ℕ) (lo : ℝ) (orders : ℕ → Prop) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y x z : ℝ}
      {y X Z : ℕ → ℕ} {e : ℕ} {b : ZMod e} {A B : Finset (ZMod e)},
    StandingProfile U S P a → (∀ᶠ n in U, d ∣ n) → lo ≤ a → a ≤ 59 / 140 →
    IsActualPeriod U S y Y → a ≤ Y → Y < 1 / 2 → a < x → x ≤ z →
    2 * (x + z) ≤ 1 + Y →
    orders e → b ≠ 0 →
    0 ∈ A → A ⊆ B → b ∉ (A + B) + (A + B) → 2 * (A + B).card + 1 = e →
    Tendsto (fun n => (X n : ℝ) / n) U (𝓝 x) → Tendsto (fun n => (Z n : ℝ) / n) U (𝓝 z) →
    (∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ SaturatedWindowPair (S n) n (y n) (X n) (Z n) e A B) →
    (∀ c ∈ A + B, LabelTail U S e c (1 / 2 - Y)) → P (59 / 140) ≤ 1 / 10

/-- The small receivers for the two target classes. Order eleven is absent on multiples of 4620. -/
abbrev SmallPairCeiling (d : ℕ) (lo : ℝ) : Prop :=
  PairCeilingOn d lo (fun e => e = 9 ∨ (e = 11 ∧ ¬ 11 ∣ d) ∨ e = 13)

/-- The order-nine bound at `11/26` also bounds the smaller cutoff `59/140`. -/
theorem pairCeiling_nine {d : ℕ} {lo : ℝ} (hd : 3 ∣ d) (hlo : 0 ≤ lo) :
    PairCeilingOn d lo (· = 9) := by
  intro U S P a Y x z y X Z e b A B hP hclass ha _ hy _ hY hx _ hbudget he hb₀ hA hAB hmiss hcard
    hX hZ hsat htail
  subst e
  have h₃ : ∀ᶠ n in U, 3 ∣ n := hclass.mono fun _ hn => hd.trans hn
  have h := profile_le_of_orderNineSaturatedPair (C := 1 / 2 - Y) Shared.sumsetGrowth hP hy hX hZ
    (by linarith only [hlo, ha, hY, hx, hbudget]) h₃ (hsat.mono fun _ hn => hn.1)
    hb₀ hA hAB hcard hmiss (hsat.mono fun _ hn => hn.2) hbudget
    (by linarith only [hy.pos]) htail
  exact (profile_monotone hP.toIsProfile (by norm_num : (59 / 140 : ℝ) ≤ 11 / 26)).trans
    (h.trans (by norm_num))

private theorem smallPairCeiling_of_prime {d : ℕ} {lo : ℝ} (hd : 3 ∣ d) (hlo : 0 ≤ lo)
    (hprime : PairCeilingOn d lo (fun e => (e = 11 ∧ ¬ 11 ∣ d) ∨ e = 13)) :
    SmallPairCeiling d lo := by
  intro U S P a Y x z y X Z e b A B hP hclass ha ha' hy haY hY hx hxz hbudget horders hb₀ hA hAB
    hmiss hcard hX hZ hsat htail
  rcases horders with h₉ | hp
  · exact pairCeiling_nine hd hlo hP hclass ha ha' hy haY hY hx hxz hbudget h₉ hb₀ hA hAB
      hmiss hcard hX hZ hsat htail
  · exact hprime hP hclass ha ha' hy haY hY hx hxz hbudget hp hb₀ hA hAB hmiss hcard hX hZ hsat htail

open Certificates Certificates.Cert6C Certificates.Row5PairCaps in
private theorem primePairCeiling {d : ℕ} {lo : ℝ}
    (hfloor : ∀ e : ℕ, (e = 11 ∧ ¬ 11 ∣ d) ∨ e = 13 → ((scaleFloor e).val : ℝ) ≤ lo) :
    PairCeilingOn d lo (fun e => (e = 11 ∧ ¬ 11 ∣ d) ∨ e = 13) := by
  intro U S P a Y x z y X Z e b A B hP _ ha has _ haY _ _ _ _ horders hb₀ hA hAB hmiss hcard
    _ _ hsat htail
  have he : e = 11 ∨ e = 13 := horders.imp And.left id
  let _ : Fact e.Prime := ⟨by rcases he with rfl | rfl <;> decide⟩
  have he₀ : 0 < e := (Fact.out : e.Prime).pos
  have hf := (hfloor e horders).trans ha
  have hf₀ : (0 : ℝ) ≤ (scaleFloor e).val := by exact_mod_cast NQ.val_nonneg (scaleFloor e)
  have hs : (prefixCutoff.val : ℝ) = 59 / 140 := by norm_num [prefixCutoff, NQ.val, NQ.den]
  have hs₀ : (0 : ℝ) < prefixCutoff.val := by rw [hs]; norm_num
  have hCeq : ((tailCeiling e).val : ℝ) = 1 / 2 - (scaleFloor e).val := by
    rcases he with rfl | rfl <;> norm_num [tailCeiling, scaleFloor, NQ.val, NQ.den]
  have hC : (0 : ℝ) ≤ (tailCeiling e).val := by exact_mod_cast NQ.val_nonneg (tailCeiling e)
  have htail' (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c (tailCeiling e).val := by
    intro ε hε
    filter_upwards [htail c hc ε hε] with n hn w hw hcut
    apply hn w hw
    exact (mul_le_mul_of_nonneg_right (by linarith only [hCeq, hf, haY]) (Nat.cast_nonneg n)).trans hcut
  have hzero : (0 : ZMod e) ∈ A + B := by simpa only [add_zero] using Finset.add_mem_add hA (hAB hA)
  obtain ⟨T, Q, m, hT, hQ, hrows, hsum⟩ := exists_primeReceiverRows
    (s := prefixCutoff.val) (lo := (scaleFloor e).val) (C := (tailCeiling e).val)
    (zeroBound := (zeroCeiling e).val) hP hs₀ (by rw [hs]; norm_num) hf (by rwa [hs]) hC
    (by linarith only [hs, hCeq, hf₀]) hb₀ (hsat.mono fun _ hn => hn.1) hzero hcard hmiss htail' (by
      intro μ lam hL
      have hwidth := labelMass_le_width he₀ hP hs₀.le hL (0 : ZMod e)
      simp only [zeroCeiling, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
      rw [max_comm]
      exact hwidth.trans (max_le_max_left 0 (sub_le_sub_left hf _)))
  have hbound : ∑ r ∈ insert 0 Q, m r ≤ (e : ℝ) * targetBound.val := by
    rcases he with rfl | rfl
    · exact bound_of_table (by decide) (by decide) table11_ok hT hQ hrows
    · exact bound_of_table (by decide) (by decide) table13_ok hT hQ hrows
  have hz : 0 ∉ Q := fun h => (Finset.mem_filter.mp (hQ h)).2.1 rfl
  rw [Finset.sum_insert hz, hsum, hs] at hbound
  have he' : (0 : ℝ) < e := by exact_mod_cast he₀
  exact (le_of_mul_le_mul_left hbound he').trans (by norm_num [targetBound, NQ.val, NQ.den])

/-- Small receivers and bounded-rank data for the pair cap. -/
structure PairCapCeilings (d : ℕ) (lo : ℝ) : Prop where
  small : SmallPairCeiling d lo
  bounded : ∀ e : ℕ, 17 ≤ e → e ≤ 199 → Odd e → ¬ e ∣ d →
    ∃ (Q : ℕ) (arity : ℕ → ℕ), (e - 1) / 2 + 1 ≤ Q ∧
      (∀ j ∈ Finset.Icc 1 ((e - 1) / 2), 0 < arity j → ClassRepeatRankOK d e j (arity j)) ∧
      ClassPairedRanksOK d e ((e - 1) / 2) Q ∧
      ∀ ν ≤ (e - 1) / 2, boundedRankReceiverEnvelope (59 / 140) lo (1 / 2 - lo) e ν Q arity ≤ 1 / 10
/-- A half-budget pair cap implies the full surcharge bound by trimming one or both cutoffs. -/
theorem pairCap_of_halfBudget {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {Y : ℝ} (hP : IsProfile U S P) (hY : 0 ≤ Y) (hcap : WindowPairCap P Y)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 + max 0 (u + v - (1 + Y) / 2) := by
  have hsite {w z : ℝ} (hw : w ≤ z) : windowMass P Y z ≤ windowMass P Y w + (z - w) := by
    have hdiff := profile_sub_le hP hw
    have hmono := profile_monotone hP (show w - Y ≤ z - Y by linarith)
    unfold windowMass
    linarith
  rcases le_or_gt (u + v) ((1 + Y) / 2) with h | h
  · rw [max_eq_left (by linarith)]
    simpa using hcap u v hu hv (by linarith)
  rw [max_eq_right (by linarith)]
  rcases le_or_gt u ((1 + Y) / 2) with h' | h'
  · have hcap' := hcap u ((1 + Y) / 2 - u) hu (by linarith) (by linarith)
    have hsite' := hsite (show (1 + Y) / 2 - u ≤ v by linarith)
    linarith
  · have hcap' := hcap ((1 + Y) / 2) 0 (by linarith) le_rfl (by linarith)
    have hsite₁ := hsite h'.le
    have hsite₂ := hsite hv
    linarith

/-- Saturated-window ceilings imply the full pair cap for either of the Row 5 classes. -/
theorem fullCap_of_ceilings {d : ℕ} {lo : ℝ} (hEven : 2 ∣ d) (h105 : 105 ∣ d)
    (hl₀ : 1 / 24 ≤ lo) (hl₁ : lo ≤ 3 / 70) (H : PairCapCeilings d lo) : FullCap d lo := by
  intro U S P a Y y hP hclass ha hexcess hy
  refine pairCap_of_halfBudget hP.toIsProfile hy.pos.le ?_
  have haY : a ≤ Y := by
    refine Shared.le_of_eventually_le_div hP.scale hy.tendsto ?_
    filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hyS hyn
    have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    exact_mod_cast (Nat.sInf_le ⟨hy₀, hyS⟩ : leastPositive (S n) ≤ y n)
  have ha₁ : a ≤ 59 / 140 := by
    by_contra! h
    have := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h.le
    linarith
  have heven : ∀ᶠ n : ℕ in U, Even n := hclass.mono fun _ hn => even_iff_two_dvd.mpr (hEven.trans hn)
  have htailMono {e : ℕ} {c : ZMod e} {C C' : ℝ} (hm : LabelTail U S e c C) (hCC : C ≤ C') :
      LabelTail U S e c C' := by
    intro ε hε
    filter_upwards [hm ε hε] with n hn z hz hcut
    apply hn z hz
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hcut
  have hpair {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hb : 2 * (u + v) ≤ 1 + Y) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    apply truncatedPairCap_of_saturatedWindowCeilings (C := 1 / 2 - Y) hP heven hy
      (by linarith) hexcess _ hu huv (by linarith)
    intro x z e b A B X Z hmin hxz hxzC he ho hb₀ hA hAB hmiss hrank hX hZ hsat htail
    have hb := hsat.mono fun _ hn => hn.1
    have hdiv := not_dvd_of_label hb₀ hb hclass
    have hT₀ : 0 ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hA (hAB hA)
    let _ : NeZero e := ⟨he.ne'⟩
    have hY : Y < 1 / 2 := by
      by_contra! h
      have htail₀ := htailMono (htail 0 hT₀) (show 1 / 2 - Y ≤ 0 by linarith)
      obtain ⟨μ, lam, hmass⟩ := exists_labelProfile (S := S) U (s := a / 2) (by linarith) e
      have hl := labelTail_lowerWidth hP.le_atTop hmass he (le_rfl : (0 : ℝ) ≤ 0) htail₀
      have hu := labelMass_le_width he hP (by linarith) hmass 0
      rw [max_eq_left (by linarith)] at hu
      linarith [le_max_right (0 : ℝ) (a / 2 - 0)]
    by_cases he₁₇ : 17 ≤ e
    · have htail' (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c (1 / 2 - lo) :=
        htailMono (htail c hc) (by linarith)
      by_cases he₁₉₉ : e ≤ 199
      · obtain ⟨Q, arity, hQ, hre, hpair, hnum⟩ := H.bounded e he₁₇ he₁₉₉ ho hdiv
        exact profile_le_of_halfSupport_boundedRankCaps hP (by norm_num) (by norm_num) ha
          (by linarith) (by linarith) (by linarith) hb hclass (A + B) hT₀ hrank htail' arity
          hQ hre hpair hnum
      · have he₂₀₁ : 201 ≤ e := by obtain ⟨k, hk⟩ := ho; omega
        exact profile_le_of_halfSupport_largeRankCap hP (by norm_num) (by norm_num) ha
          (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) he₂₀₁
          (by norm_num) ho hb (hclass.mono fun _ hn => h105.trans hn) (A + B) hT₀ hrank htail'
          fun _ hz => pairCapLargeEnvelope hl₀ hz
    · have heClass : e = 9 ∨ (e = 11 ∧ ¬ 11 ∣ d) ∨ e = 13 := by
        have hmiss105 : ¬ e ∣ 105 := fun hd => hdiv (hd.trans h105)
        have heLt : e < 17 := by omega
        have hsmall : ∀ j : Fin 17, j.val % 2 = 1 → ¬j.val ∣ 105 →
            j.val = 9 ∨ j.val = 11 ∨ j.val = 13 := by
          decide +kernel
        rcases hsmall ⟨e, heLt⟩ (Nat.odd_iff.mp ho) hmiss105 with h₉ | h₁₁ | h₁₃
        · exact Or.inl h₉
        · exact Or.inr (Or.inl ⟨h₁₁, h₁₁ ▸ hdiv⟩)
        · exact Or.inr (Or.inr h₁₃)
      exact H.small hP hclass ha ha₁ hy haY hY hmin hxz (by linarith) heClass hb₀
        hA hAB hmiss hrank hX hZ hsat htail
  intro u v hu hv hb
  rcases le_total u v with h | h
  · exact hpair hu h hb
  · rw [add_comm]
    exact hpair hv h (by linarith)

/-- On multiples of 420 the full cap only needs the order 9, 11 and 13 receivers. -/
theorem fullCap420_of_small (H : SmallPairCeiling 420 (3 / 70)) : FullCap 420 (3 / 70) :=
  fullCap_of_ceilings (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨H, fun _ => pairCapBounded420⟩

/-- On multiples of 4620 the full cap only needs the order 9 and 13 receivers. -/
theorem fullCap4620_of_small (H : SmallPairCeiling 4620 (1 / 24)) : FullCap 4620 (1 / 24) :=
  fullCap_of_ceilings (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨H, fun _ => pairCapBounded4620⟩

open Certificates Certificates.Row5PairCaps in
/-- The full pair cap on multiples of 420. -/
theorem fullCap420 : FullCap 420 (3 / 70) := by
  apply fullCap420_of_small
  apply smallPairCeiling_of_prime (by decide) (by norm_num)
  apply primePairCeiling
  rintro e (⟨rfl, _⟩ | rfl) <;> norm_num [scaleFloor, NQ.val, NQ.den]

open Certificates Certificates.Row5PairCaps in
/-- The full pair cap on multiples of 4620. -/
theorem fullCap4620 : FullCap 4620 (1 / 24) := by
  apply fullCap4620_of_small
  apply smallPairCeiling_of_prime (by decide) (by norm_num)
  apply primePairCeiling
  rintro e (⟨rfl, h⟩ | rfl)
  · exact (h (by decide)).elim
  · norm_num [scaleFloor, NQ.val, NQ.den]

/-- Under excess, a half-budget pair at the least period costs at most `7a/13`
on multiples of 4620, at every positive scale. -/
theorem leastPair4620_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a u v : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha : 0 < a)
    (hex : 1 / 10 < P (59 / 140)) (hu : 0 ≤ u) (hv : 0 ≤ v) (hbudget : 2 * (u + v) ≤ 1 + a) :
    windowMass P a u + windowMass P a v ≤ 7 * a / 13 := by
  have hy := leastPositive_actualPeriod hP ha
  by_cases hlarge : 1 / 24 ≤ a
  · have h := fullCap4620 hP hclass hlarge hex hy u v hu hv
    rw [max_eq_left (by linarith only [hbudget]), add_zero] at h
    linarith only [h, ha]
  have hsorted (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + a) :
      windowMass P a u + windowMass P a v ≤ 7 * a / 13 := by
    by_contra! h
    let δ := windowMass P a u + windowMass P a v - a / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith only [h, ha]
    have hexcess : a / 13 < 2 * δ := by dsimp [δ]; linarith only [h]
    have hEven := hclass.mono fun n hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hn)
    obtain ⟨e, b, A, B, X, Z, θ, hx, he, ho, horder, hb₀, hA, hAB, hmiss, _, hcard, hX, hZ, hθ, hsat⟩ :=
      saturatedWindowPair_profile hP hEven hy hu huv hbudget (δ := δ) (by dsimp [δ]; ring) hδ
    have hb := hsat.mono fun _ hn => hn.1
    have hdiv := not_dvd_of_label hb₀ hb hclass
    have he₁₃ : e < 13 := by
      by_contra! hlargeOrder
      have he' : (13 : ℝ) ≤ e := by exact_mod_cast hlargeOrder
      have hmul := (le_div_iff₀ (by linarith only [hδ] : 0 < 2 * δ)).mp horder
      have hmul' := mul_le_mul_of_nonneg_right he' (by linarith only [hδ] : 0 ≤ 2 * δ)
      linarith only [hmul, hmul', hexcess]
    have he₉ : e = 9 := by
      interval_cases e <;> first | rfl | exact (hdiv (by decide)).elim | norm_num [Nat.odd_iff] at ho
    have has : a ≤ 59 / 140 := by linarith only [hlarge]
    have htail (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c (1 / 2 - a) := by
      apply labelTail_of_error hP.le_atTop hθ
      filter_upwards [hsat] with n hn w hw hcut
      have ht := mul_le_mul_of_nonneg_right (show u + v - 3 * a / 2 ≤ 1 / 2 - a by
        linarith only [hbudget]) (Nat.cast_nonneg n)
      exact hn.2.2 w (by rwa [hw]) (by linarith only [ht, hcut])
    have hsat' : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧
        SaturatedWindowPair (S n) n (leastPositive (S n)) (X n) (Z n) e A B :=
      hsat.mono fun _ hn => ⟨hn.1, hn.2.1⟩
    apply hex.not_ge
    exact pairCeiling_nine (by decide : 3 ∣ 4620) (lo := 0) le_rfl hP hclass ha.le has hy le_rfl
      (by linarith only [hlarge]) hx huv hbudget he₉ hb₀ hA hAB hmiss hcard hX hZ hsat' htail
  rcases le_total u v with h | h
  · exact hsorted u v hu h hbudget
  · rw [add_comm]
    exact hsorted v u hv h (by linarith only [hbudget])

/-- The signed-phase and small-scale bounds suffice for Row 5. -/
theorem holds_of_window_bounds (hmid : MiddleBounds) (hsmall : SmallBound) :
    (⟨4620, 59 / 140, 59 / 140, 0, 1 / 10⟩ : MiddleRow).Holds :=
  holds_of_bounds fullCap420 fullCap4620 hmid hsmall

end Erdos361.Row5
