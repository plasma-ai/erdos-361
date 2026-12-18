module

public import Erdos361.UpperBound.General.Windows

import all Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import all Erdos361.UpperBound.Rows.Row6.O2LeftTypes
public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.UpperBound.Rows.Row24.Triple
import Erdos361.UpperBound.Rows.Row6.O2LeftUnsaturated
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2K3Growth
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Left O2 donor types and the nonpositive surplus case -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The shortened order-thirteen bound retains a strict margin at equality. -/
theorem final_left_trimmed (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    (hexcess : 3 / 28 ≤ P (37 / 84)) : P (37 / 84) ≤ P (1 / 4 - a) - a + 4 / 21 := by
  let s : ℝ := 1 / 4 + 2 * a
  have ha : 0 < a := by linarith
  have hs : s ≤ 37 / 84 := by dsimp [s]; linarith
  have hsite := Shared.profile_sub_le hP.toIsProfile hs
  have hPs : a + (a / 2 + (s - 4 * a)) / 13 < P s := by
    dsimp [s] at hsite
    linarith
  have h420 : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hcap : a + (max 0 (4 * s - 1 - 7 * a) / 2 + (s - 4 * a)) / 13 ≤
      a + (a / 2 + (s - 4 * a)) / 13 := by
    rw [show 4 * s - 1 - 7 * a = a by dsimp [s]; ring, max_eq_right ha.le]
  have hthree := Row24.consecutiveTriple_W26_of_order_bound hP h420 ha (s := s)
    (B := a + (a / 2 + (s - 4 * a)) / 13) (by dsimp [s]; linarith) (by dsimp [s]; linarith)
    (by dsimp [s]; linarith) (by dsimp [s]; linarith) (m := 13) (by norm_num)
    (o2_order_bound hP hclass ha (by dsimp [s]; linarith) (by dsimp [s]; linarith)) hcap hPs
  simp only [leastWindow, leastWindowTop, windowMass, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, one_mul, sub_zero] at hthree
  rw [show s - a - a = s - 2 * a by ring,
    show s - 2 * a - a = 1 / 4 - a by dsimp [s]; ring] at hthree
  dsimp [s] at hthree hsite
  linarith

set_option maxHeartbeats 1000000 in
/-- The third parameter can survive only at the right endpoint. -/
theorem final_left_types (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21) (D : A10.PrefixDonor U S P a (37 / 84 - 3 * a))
    (hspan_hi : D.b - a ≤ (D.d : ℝ) * (D.k + 1) * P (37 / 84 - 3 * a))
    (hstep : ∀ c : ℝ, D.b < c → O1SmallStep U S c) (hexcess : 3 / 28 ≤ P (37 / 84)) :
    D.d = 1 ∧ 4 * P (37 / 84 - 3 * a) ≤ D.b - a ∧
      ((D.k = 3 ∧ a = 2 / 21) ∨ D.k = 4 ∨ D.k = 5 ∧ 1 ≤ D.left 10) := by
  have hfloor := hexcess.trans (o2_profile_le_soft_donor hP hclass ha₁ ha₂ D.b_ge D.b_le hstep)
  have hc : 0 ≤ (4 * (37 / 84) - 8 * a - 1) / 8 := by linarith
  have hpenalty : max 0 ((D.b - a - (1 + 4 * a - 3 * (37 / 84))) / 8) ≤
      (4 * (37 / 84) - 8 * a - 1) / 8 := max_le hc (by linarith [D.b_le])
  have hp : 1 / 84 ≤ P (37 / 84 - 3 * a) := by linarith
  have hspan := D.span
  have hdk : D.d * D.k ≤ 5 := by
    by_contra! h
    have hd' : (6 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast h
    have h := (mul_le_mul_of_nonneg_right hd' (show 0 ≤ P (37 / 84 - 3 * a) by linarith)).trans
        hspan
    linarith [D.b_le]
  have hd₅ : D.d ≤ 5 := by nlinarith [D.k_pos]
  have hdclass : ∀ᶠ n : ℕ in U, D.d ∣ n := hclass.mono fun _ hn => (left_smallStep_dvd D.d_pos
      hd₅).trans hn
  have hblock {h : ℕ} (hh : 2 * D.k ≤ h) (hdh : D.d ∣ h) : D.right h ≤ 1 ∨ 1 ≤ D.left h := by
    by_contra! h
    exact D.no_straddle_of_dvd hP hh hdh hdclass ⟨h.2, h.1⟩
  have hcase := smallProduct_cases D.d_pos D.k_pos hdk
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcase
  rcases hcase with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ |
    ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  all_goals
    rw [hd, hk] at hspan hspan_hi
    norm_num at hspan hspan_hi
  · exfalso
    have h₈ := hblock (h := 8) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    have h₁₀ := hblock (h := 10) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₈ h₁₀
    have hR := h₈.resolve_right (by linarith [D.b_le])
    have hL := h₁₀.resolve_left (by linarith)
    linarith
  · exfalso
    have h₉ := hblock (h := 9) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    have h₁₀ := hblock (h := 10) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₉ h₁₀
    have hR := h₉.resolve_right (by linarith [D.b_le])
    have hL := h₁₀.resolve_left (by linarith)
    linarith
  · have h₈ := hblock (h := 8) (by norm_num [hk]) (by norm_num [hd])
    have h₉ := hblock (h := 9) (by norm_num [hk]) (by norm_num [hd])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₈ h₉
    have hR := h₈.resolve_right (by linarith [D.b_le])
    have hL := h₉.resolve_left (by linarith)
    refine ⟨hd, ?_, Or.inl ⟨hk, ?_⟩⟩
    all_goals
      rcases max_choice 0 ((D.b - a - (1 + 4 * a - 3 * (37 / 84))) / 8) with hw | hw <;>
        rw [hw] at hfloor <;> linarith
  · exact ⟨hd, hspan, Or.inr (Or.inl hk)⟩
  · have h₁₀ := hblock (h := 10) (by norm_num [hk]) (by norm_num [hd])
    have hR : ¬ D.right 10 ≤ 1 := by
      norm_num [A10.PrefixDonor.right, hd, hk]
      linarith
    exact ⟨hd, by linarith, Or.inr (Or.inr ⟨hk, h₁₀.resolve_left hR⟩)⟩
  · exfalso
    have h₈ := hblock (h := 8) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    have h₁₀ := hblock (h := 10) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₈ h₁₀
    have hR := h₈.resolve_right (by linarith [D.b_le])
    have hL := h₁₀.resolve_left (by linarith)
    linarith
  · exfalso
    have h := hblock (h := 8) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h
    rcases h with h | h <;> linarith [D.b_le]
  · exfalso
    have h := hblock (h := 9) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h
    rcases h with h | h <;> linarith [D.b_le]
  · exfalso
    have h := hblock (h := 8) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h
    rcases h with h | h <;> linarith [D.b_le]
  · exfalso
    have h := hblock (h := 10) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h
    rcases h with h | h <;> linarith [D.b_le]

/-- The fourteen KR4 rows use only the lower span, without the eighth block. -/
theorem final_left_kr4 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    (D : O2Donor U S P a) (hd : D.d = 1) (hcap : WindowPairCap P a)
    {s : ℝ} (hs : 37 / 84 = s) (hp : 3 / 28 - a ≤ P (37 / 84 - 3 * a))
    (hspan : 4 * P (37 / 84 - 3 * a) ≤ D.b - a) :
    P s ≤ -(28 / 15) * a + (7 / 10) * s +
      P (s - 3 * a) / 10 - 13 * (D.b - a) / 30 := by
  let b := D.b
  let p := P (s - 3 * a)
  have ha : 0 < a := by linarith only [ha₁]
  have hbp : b ≤ s - 3 * a := by simpa only [b, ← hs] using D.b_le
  rw [hs] at hp
  have hspan : 4 * p ≤ b - a := by simpa only [p, b, ← hs] using hspan
  change 3 / 28 - a ≤ p at hp
  have hp₀ : 0 < p := by linarith only [hp, ha₂]
  have hb : a < b := by linarith only [hspan, hp₀]
  have h420 := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hy := D.actualPeriod ha
  have hy₂ : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    simpa using Certificates.Cert8A.actualPeriod_mul hP ha (show 1 ≤ (2 : ℕ) by norm_num)
  have hstep := D.smallStep hP (by rw [hd]; norm_num)
  have r0 : P a ≤ 0 :=
    (profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl).le
  have r1 : P b ≤ p := by simpa only [b, p, ← hs] using D.mass_eq.symm.le
  have r2 : P (s - 3 * a) ≤ p := le_rfl
  have r3 := profile_sub_le hP.toIsProfile (show a + b ≤ s - 2 * a by linarith only [hbp])
  have r4 := profile_sub_le hP.toIsProfile (show 3 * a + b ≤ s by linarith only [hbp])
  have r5 := growthLimit hP.toIsProfile hy (h := 1) le_rfl 1 (bot := a) (top := s - 2 * a - b)
    ha.le (by linarith only [hbp])
  have r6 := growthLimit hP.toIsProfile hy (h := 1) le_rfl 1 (bot := b) (top := s - a - b)
    (by linarith only [ha, hb]) (by linarith only [hbp, ha₁, hs])
  simp only [Nat.cast_one, one_mul] at r5 r6
  rw [show s - 2 * a - b + b = s - 2 * a by ring] at r5
  rw [show s - a - b + b = s - a by ring, show b + b = 2 * b by ring] at r6
  have r7 : -(P (2 * b) - P (2 * a)) ≤ -(3 * p) := by
    have hw : 2 * p ≤ b - a := by linarith only [hp₀, hspan]
    simpa only [b, p, ← hs] using neg_le_neg (o2_step_one_double_growth hP D hd
      (by simpa only [p, ← hs] using hp₀) (by simpa only [b, p, ← hs] using hw))
  have r8 := hcap (3 * a) (s - 2 * a) (by linarith only [ha])
    (by linarith only [ha₂, hs]) (by linarith only [ha₂, hs])
  have r9 := hcap (s - b) (s - 2 * a) (by linarith only [ha, hbp])
    (by linarith only [ha₂, hs]) (by linarith only [hp, hspan, ha₂, hs])
  have r10 := hcap (s - a) (2 * a) (by linarith only [ha₂, hs])
    (by linarith only [ha]) (by linarith only [ha₂, hs])
  simp only [windowMass] at r8 r9 r10
  rw [show 3 * a - a = 2 * a by ring,
    show s - 2 * a - a = s - 3 * a by ring] at r8
  rw [show s - b - a = s - a - b by ring,
    show s - 2 * a - a = s - 3 * a by ring] at r9
  rw [show s - a - a = s - 2 * a by ring, show 2 * a - a = a by ring] at r10
  have hb₁ : b < 1 := by linarith only [ha, hbp, hs]
  have r11 := o2_trimmed_triple_above_donor hP h420 ha (b := b) hb hb₁ hstep (Y := b) hy le_rfl
    (u := a + b) (v := 3 * a + b) (w := 3 * a + b)
    (by linarith only [ha, hb]) (by linarith only [ha, hb]) (by linarith only [ha, hb])
  have r12 := o2_trimmed_triple_above_donor hP h420 ha (b := b) hb hb₁ hstep (Y := b) hy le_rfl
    (u := a + b) (v := s) (w := s)
    (by linarith only [ha, hb]) (by linarith only [hs]) (by linarith only [hs])
  have r13 := o2_trimmed_triple_above_donor hP h420 ha (b := b) hb hb₁ hstep hy₂
    (by linarith only [ha₁, hbp, hs]) (u := s - b) (v := 3 * a + b) (w := 3 * a + b)
    (by linarith only [ha, hbp]) (by linarith only [ha, hb]) (by linarith only [ha, hb])
  rw [max_eq_left (by linarith only [hbp, ha₂, hs]), add_zero] at r11
  rw [max_eq_left (by linarith only [ha₂, hs]), add_zero] at r12
  rw [max_eq_left (by linarith only [hbp, ha₂, hs]), add_zero] at r13
  simp only [windowMass] at r11 r12 r13
  rw [show a + b - b = a by ring, show 3 * a + b - b = 3 * a by ring] at r11
  rw [show a + b - b = a by ring] at r12
  rw [show s - b - 2 * a = s - 2 * a - b by ring, show 3 * a + b - 2 * a = a + b by ring] at r13
  have hbound : P s ≤ -(28 / 15) * a + (7 / 10) * s + p / 10 - 13 * (b - a) / 30 := by
    linear_combination (3 / 5 : ℝ) * r0 + (1 / 10 : ℝ) * r1 + (3 / 10 : ℝ) * r2 +
      (1 / 30 : ℝ) * r3 + (2 / 3 : ℝ) * r4 + (7 / 30 : ℝ) * r5 + (1 / 10 : ℝ) * r6 +
      (1 / 10 : ℝ) * r7 + (1 / 5 : ℝ) * r8 + (1 / 10 : ℝ) * r9 + (1 / 10 : ℝ) * r10 +
      (1 / 10 : ℝ) * r11 + (1 / 6 : ℝ) * r12 + (7 / 30 : ℝ) * r13
  exact hbound

end Erdos361.Reciprocal
