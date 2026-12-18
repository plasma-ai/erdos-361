module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Rows.Row6.O2MiddleRows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2K3Growth
import Erdos361.UpperBound.Rows.Row6.O2K3Words
import Erdos361.UpperBound.Rows.Row6.O2K4Rank
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Parameter-four rows at the equality benchmark -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal.FinalDonor14

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem trimmed (hP : StandingProfile U S P a) (ha : 0 < a)
    (hcap : WindowPairCap P a) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2) := by
  have hx := leastPositive_actualPeriod hP (by linarith)
  obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile hx
  -- Trim the cutoffs down to the budget, at unit cost per unit of length.
  rcases le_or_gt (u + v) ((1 + a) / 2) with h | h
  · rw [max_eq_left (by linarith)]
    linarith [hcap u v hu hv (by linarith)]
  · set τ := u + v - (1 + a) / 2 with hτ
    have hmin0 : 0 ≤ min u τ := le_min hu (by linarith)
    have h₁ := hLip (u - min u τ) u (by linarith)
    have h₂ := hLip (v - (τ - min u τ)) v (by linarith [min_le_left u τ, min_le_right u τ])
    have h₃ := hcap (u - min u τ) (v - (τ - min u τ)) (by linarith [min_le_left u τ])
      (by rcases min_choice u τ with hm | hm <;> rw [hm] <;> linarith) (by linarith)
    rw [max_eq_right (by linarith)]
    linarith

private theorem interval (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (ha₁ : 1 / 25 ≤ a) (D : O2Donor U S P a) (hd : D.d = 1)
    (hp : 0 < P (37 / 84 - 3 * a)) (hw : 2 * P (37 / 84 - 3 * a) ≤ D.b - a)
    (hcap : WindowPairCap P a) : O2IntervalRows P a (P (37 / 84 - 3 * a)) (D.b - a) := by
  have ha : 0 < a := by linarith only [ha₁]
  have hx := leastPositive_actualPeriod hP ha
  have h420 := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  refine ⟨profile_monotone hP.toIsProfile, fun _ _ h => profile_sub_le hP.toIsProfile h,
    profile_sub_le_max hP.toIsProfile, ?_, ?_, ?_, ?_, trimmed hP ha hcap, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale t ht
  · intro t hlo hhi
    have hbt : D.b ≤ t := by linarith only [hlo]
    exact le_antisymm (profile_monotone hP.toIsProfile hhi)
      (D.mass_eq.trans_le (profile_monotone hP.toIsProfile hbt))
  · intro t ht
    have hbt : t ≤ D.b := by linarith only [ht]
    have hlip := profile_sub_le hP.toIsProfile hbt
    linarith only [hlip, D.mass_eq]
  · have hg := o2_step_one_double_growth hP D hd hp hw
    rw [show 2 * D.b = 2 * a + 2 * (D.b - a) by ring] at hg
    linarith only [hg]
  · intro L k hD t ht hsum hr
    exact T7.denseWord_le hP h420 hx (Or.inl ⟨rfl, rfl⟩) hD t ht hsum hr
  · intro L k hD t ht hsum hr
    exact T7.denseWord_le hP h420 hx (Or.inr ⟨rfl, rfl⟩) hD t ht hsum hr
  · intro u v z hu hv hz hbudget
    have hb : a < D.b := by linarith only [hw, hp]
    have h := o2_trimmed_triple_at_donor hP h420 ha hb
      (by linarith only [ha, D.b_le]) (D.smallStep hP (by rw [hd]; norm_num)) hx hu hv hz
    have hheight : u + v + z - 1 - a ≤ u + v + z - 1 - 2 * a + D.b := by
      linarith only [hb]
    have hclip : u + v + z - 1 - 2 * a + D.b ≤ 0 := by linarith only [hbudget]
    rwa [max_eq_right hheight, max_eq_left hclip, add_zero] at h
  · intro j u v W hj hu hu' hv hsum hsum' hW
    exact o2_repeatedSlotTriple hP h420 hx hj hu hu' hv hsum hsum' hW

private theorem rank_three (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha : 0 < a)
    (D : O2Donor U S P a) (hd : D.d = 1)
    (hp : 0 < P (37 / 84 - 3 * a)) (hw : D.b - a < 5 * P (37 / 84 - 3 * a))
    (r : Fin 3 → ℕ) (hr : r = ![1, 3, 3] ∨ r = ![2, 2, 3])
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (hReach : ∀ i, r i * D.b < t i) (hB : ∑ i, t i ≤ 1 + a) :
    ∑ i, windowMass P a (t i) ≤ a := by
  by_contra! h
  obtain ⟨e, n, he, C, -, hn, hn₀, h0, hgen, hden, hrank, hmiss⟩ :=
    o2_word_donor_labels hP hclass ha D hd (by norm_num : 2 ≤ 3) r t ht hReach hB h
  let _ : NeZero e := he
  have hspanHi := hw.le
  have hc : e ≤ 5 * C.card := by
    have h' : (e : ℝ) ≤ 5 * C.card := by
      apply le_of_mul_le_mul_right ?_ hp
      have hspan := mul_le_mul_of_nonneg_left hspanHi (Nat.cast_nonneg (α := ℝ) C.card)
      linarith only [hden, hspan]
    exact_mod_cast h'
  have hmiss₇ : (n : ZMod e) ∉ (7 : ℕ) • C := by
    rcases hr with hr' | hr' <;> simpa [hr', Fin.sum_univ_three] using hmiss
  have hrank₇ : C.card + 2 * ((3 : ℕ) • C).card ≤ e + 1 ∨
      2 * ((2 : ℕ) • C).card + ((3 : ℕ) • C).card ≤ e + 1 := by
    rcases hr with hr' | hr'
    · left
      norm_num [hr', Fin.sum_univ_three] at hrank
      omega
    · right
      norm_num [hr', Fin.sum_univ_three] at hrank
      omega
  have hrank_eq := k4_three_slot_rank C h0 hgen hn hn₀ hc hmiss₇ hrank₇
  have heC : (e : ℝ) = 5 * C.card := by exact_mod_cast hrank_eq
  have hc₀ : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have hrigid : 5 * P D.b ≤ D.b - a := by
    rw [← D.mass_eq]
    apply le_of_mul_le_mul_left ?_ hc₀
    rw [heC] at hden
    linarith only [hden]
  linarith only [hrigid, hw, D.mass_eq]

theorem rows (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha : 1 / 25 ≤ a)
    (D : O2Donor U S P a) (hd : D.d = 1)
    (hk : D.k = 4 ∨ D.k = 3 ∧ D.b - a = 4 * P (37 / 84 - 3 * a))
    (hp : 0 < P (37 / 84 - 3 * a)) (hspan' : D.b - a < 5 * P (37 / 84 - 3 * a))
    (hcap : WindowPairCap P a) (hfloor : P (37 / 84) ≤ P (37 / 84 - 3 * a) + a) :
    O2MiddleRows P a (P (37 / 84 - 3 * a)) (D.b - a) := by
  have ha₀ : 0 < a := by linarith
  have hspan : 4 * P (37 / 84 - 3 * a) ≤ D.b - a := by
    rcases hk with hk | ⟨-, hw⟩
    · simpa [hd, hk] using D.span
    · exact hw.ge
  have hw : 0 ≤ D.b - a := sub_nonneg.mpr D.b_ge
  have hx := leastPositive_actualPeriod hP ha₀
  refine ⟨interval hP hclass ha D hd hp
    (by linarith only [hspan, hp]) hcap, ?_, ?_, by linarith only [hfloor], ?_⟩
  · rcases hk with hk | ⟨hk, -⟩
    swap
    · have hg := o2_k3_growth hP D ha₀ hd hk hp (h := 3) (m := 3) (by decide) (by decide) le_rfl
      norm_num at hg
      linarith only [hg]
    have hg := o2_k4_growth hP D ha₀ hd hk hp (h := 3) (m := 3) le_rfl (by norm_num) le_rfl
    norm_num at hg
    linarith only [hg]
  · intro h u v hh hu hlo hhi
    rcases le_or_gt u v with huv | huv
    swap
    · linarith only [profile_monotone hP.toIsProfile huv.le, hspan, hp]
    have hh₀ : 4 ≤ h := by omega
    have hreflect := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 0
      (bot := 6 * a) (top := 6 * a + h * (D.b - a)) (b := u) (t := v) (by positivity)
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg h) hw)) hu huv
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hreflect
    rw [max_eq_left (by linarith only [hlo] : 1 - (6 * a + h * (D.b - a)) - u ≤ 0),
      max_eq_left (by linarith only [hhi] : v - 1 + 6 * a ≤ 0)] at hreflect
    rcases hk with hk | ⟨hk, hw'⟩
    swap
    · have hg := o2_k3_growth hP D ha₀ hd hk hp (m := 6) (by omega : 2 ≤ h) (by omega) (by omega)
      rw [ite_eq_right (by omega : h ≠ 2)] at hg
      push_cast [Nat.cast_sub (show 3 ≤ h by omega)] at hg
      linarith only [hg, hreflect, hw']
    have hg := o2_k4_growth hP D ha₀ hd hk hp (m := 6) (by omega : 3 ≤ h) (by omega) (by omega)
    rw [ite_eq_right (by omega : h ≠ 3)] at hg
    push_cast [Nat.cast_sub hh₀] at hg
    linarith only [hg, hreflect]
  · intro r hr t ht hreach hbudget
    rw [show a + (D.b - a) = D.b by ring] at hreach
    exact rank_three hP hclass ha₀ D hd hp hspan' r hr t ht hreach hbudget

set_option maxHeartbeats 1000000 in
theorem upper (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 8 / 81 < a) (ha₂ : a ≤ 16 / 161)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 4)
    (hf : 3 / 28 - a ≤ P (37 / 84 - 3 * a)) (hcap : WindowPairCap P a)
    (h₉ : 1 ≤ 9 * a + 8 * (D.b - a) - 20 * P (37 / 84 - 3 * a))
    (hwidth : D.b - a ≤ 19 / 28 - 13 * a / 2) (hm : 3 / 28 ≤ P (37 / 84)) : False := by
  let s : ℝ := 37 / 84
  let b := D.b
  let p := P (s - 3 * a)
  have hs : s = 37 / 84 := rfl
  have ha : 0 < a := by linarith only [ha₁]
  have hbp : b ≤ s - 3 * a := D.b_le
  have hp : 3 / 28 - a ≤ p := hf
  have hp₀ : 0 < p := by linarith only [hp, ha₂]
  have hspan := D.span
  norm_num [hd, hk] at hspan
  change 4 * p ≤ b - a at hspan
  have hb : a < b := by linarith only [hp₀, hspan]
  change 1 ≤ 9 * a + 8 * (b - a) - 20 * p at h₉
  have h420 := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hy := D.actualPeriod ha
  have hx := leastPositive_actualPeriod hP ha
  have hstep := D.smallStep hP (by rw [hd]; norm_num)
  have r0 : P a ≤ 0 :=
    (profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl).le
  have r1 : -P b ≤ -p := neg_le_neg D.mass_eq.le
  have r2 : P (s - 3 * a) ≤ p := le_rfl
  have r3 := profile_sub_le hP.toIsProfile (show 3 * a + b ≤ s by linarith only [hbp])
  have hu : 0 ≤ s - 2 * a - b := by linarith only [hbp, ha]
  have huv : s - 2 * a - b ≤ b := by
    rw [hs]
    linarith only [hspan, hp, ha₂]
  have r4 := growthLimit hP.toIsProfile hx (h := 1) le_rfl 1 hu huv
  have r5 := growthLimit hP.toIsProfile hx (h := 1) le_rfl 1
    (bot := s - a - b) (top := 2 * b) (by linarith only [hu, ha]) (by linarith only [huv, hb])
  have r6 := growthLimit hP.toIsProfile hy (h := 1) le_rfl 1 ha.le (by linarith only [hbp] :
    a ≤ s - 2 * a - b)
  have r7 := growthLimit hP.toIsProfile hx (h := 1) le_rfl 2 hu huv
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at r4 r5 r6 r7
  rw [show s - 2 * a - b + a = s - a - b by ring, show b + a = a + b by ring] at r4
  rw [show s - a - b + a = s - b by ring, show 2 * b + a = a + 2 * b by ring] at r5
  rw [show s - 2 * a - b + b = s - 2 * a by ring] at r6
  change P (s - 2 * a - b) - P a ≤ P (s - 2 * a) - P (a + b) at r6
  rw [show s - 2 * a - b + 2 * a = s - b by ring, show b + 2 * a = 2 * a + b by ring] at r7
  have r8 := neg_le_neg (o2_step_one_double_growth hP D hd hp₀ (by linarith only [hspan, hp₀]))
  change -(P (2 * b) - P (2 * a)) ≤ -(3 * p) at r8
  have hcut : 0 ≤ s - 2 * a := by
    rw [hs]
    linarith only [ha₂]
  have r9 := hcap (3 * a) (s - 2 * a) (by linarith only [ha]) hcut
    (by rw [hs]; linarith only [ha₂])
  have r10 := trimmed hP ha hcap (s - b) (s - 2 * a)
    (by linarith only [hbp, ha]) hcut
  simp only [windowMass] at r9 r10
  rw [show 3 * a - a = 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring] at r9
  rw [show s - b - a = s - a - b by ring, show s - 2 * a - a = s - 3 * a by ring,
    show s - b + (s - 2 * a) - (1 + a) / 2 = 2 * s - b - 5 * a / 2 - 1 / 2 by ring] at r10
  have hb₁ : b < 1 := by
    have hbp' : b ≤ 37 / 84 - 3 * a := hbp
    linarith only [hbp', ha]
  let htriple {u v w : ℝ} :=
    o2_trimmed_triple_above_donor hP h420 ha hb hb₁ hstep hy le_rfl (u := u) (v := v) (w := w)
  have r11 := htriple (u := 2 * b) (v := 3 * a + b) (w := s)
    (by linarith only [ha, hb]) (by linarith only [ha, hb]) (by rw [hs]; norm_num)
  have r12 := htriple (u := 2 * a + b) (v := a + 2 * b) (w := s)
    (by linarith only [ha, hb]) (by linarith only [ha, hb]) (by rw [hs]; norm_num)
  simp only [windowMass] at r11 r12
  rw [show 2 * b + (3 * a + b) + s - 1 - b = 3 * a + 2 * b + s - 1 by ring,
    show 2 * b - b = b by ring, show 3 * a + b - b = 3 * a by ring] at r11
  rw [show 2 * a + b + (a + 2 * b) + s - 1 - b = 3 * a + 2 * b + s - 1 by ring,
    show 2 * a + b - b = 2 * a by ring, show a + 2 * b - b = a + b by ring] at r12
  have hpos : 0 ≤ 3 * a + 2 * b + s - 1 := by
    rw [hs]
    linarith only [h₉, hp, ha₂]
  rw [max_eq_right hpos] at r11 r12
  have hbound : P s ≤ 23 * a / 10 + s - 7 * p / 5 + 7 * (b - a) / 5 - 3 / 5 +
      max 0 (2 * s - b - 5 * a / 2 - 1 / 2) / 5 := by
    linear_combination (3 / 5 : ℝ) * r0 + (1 / 5 : ℝ) * r1 + (3 / 5 : ℝ) * r2 +
      (2 / 5 : ℝ) * r3 + (2 / 5 : ℝ) * r4 + (1 / 5 : ℝ) * r5 + (3 / 5 : ℝ) * r6 +
      (1 / 5 : ℝ) * r7 + (3 / 5 : ℝ) * r8 + (2 / 5 : ℝ) * r9 + (1 / 5 : ℝ) * r10 +
      (2 / 5 : ℝ) * r11 + (1 / 5 : ℝ) * r12
  rw [hs] at hbound
  simp only [max_def] at hbound
  split_ifs at hbound <;> linarith only [hbound, hwidth, hp, ha₁, hm]

end Erdos361.Reciprocal.FinalDonor14
