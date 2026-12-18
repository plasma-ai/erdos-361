module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row17.ZeroClass
import Erdos361.UpperBound.Rows.Row6.Assembly
import Erdos361.UpperBound.Rows.Row24.UpperPackingAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Profile transfer at the last two switches

The row bounds give a plateau up to each switch and a slope-one bound after
the second switch. Fourfold sums and reflection restrict the equality cases
that can extend to an interior point of each range.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

/-- The affine order-eleven bound includes the first switch. -/
theorem final_eleven_bound (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n : ℕ in U, 420 ∣ n) (hs : 61 / 140 ≤ s) (hs' : s ≤ 4 / 9) :
    P s ≤ (5 * s - 1) / 11 := by
  have h := Row24.holds s (by norm_num; exact hs) (by norm_num; exact hs')
  norm_num at h
  have hu := profileLeOfThreshold U S P 420 s _ hP.toIsProfile (by linarith)
    (hd.and hP.omits) h
  linarith

/-- The second switch is the order-thirteen point bound. -/
theorem final_thirteen_bound (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n) : P (37 / 84) ≤ 3 / 28 := by
  have h := Row6.holds (37 / 84) (by norm_num) (by norm_num)
  norm_num at h
  exact profileLeOfThreshold U S P 4620 _ _ hP.toIsProfile (by norm_num) (hd.and hP.omits) h

private theorem period_of_full_interval (hP : StandingProfile U S P a)
    (hs : 0 < s) (hst : s < t) (h : P t - P s = t - s) :
    ∃ y Y, IsActualPeriod U S y Y := by
  obtain ⟨y, Y, hy, hY, hlo, _⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop hs.le)
    (tendsto_floor_mul_div hP.le_atTop (hs.trans hst).le)
    hst (fun _ => (0 : ZMod 1)) (by norm_num; linarith)
  exact ⟨y, Y, hy.mono fun _ hn => hn.1, hY, hs.trans_le hlo⟩

/-- Four sums of the first band of order nine fill the fourth band. -/
theorem final_nine_growth (hP : StandingProfile U S P a)
    (hfull : P (1 / 9) - P (1 / 10) = 1 / 90) :
    P (4 / 9) - P (2 / 5) = 2 / 45 := by
  obtain ⟨_, _, hy⟩ := period_of_full_interval hP (s := 1 / 10) (t := 1 / 9)
    (by norm_num) (by norm_num) (by linarith)
  have hg := growthLimit hP.toIsProfile hy (by decide : 1 ≤ 4) 0
    (bot := 1 / 10) (top := 1 / 9) (by norm_num) (by norm_num)
  norm_num at hg
  linarith [profile_sub_le hP.toIsProfile (by norm_num : (2 : ℝ) / 5 ≤ 4 / 9)]

/-- The reflected fourfold sums of the first band of order seven leave a gap. -/
theorem final_seven_reflection (hP : StandingProfile U S P a)
    (hfull : P (1 / 7) - P (1 / 8) = 1 / 56) :
    P (1 / 2) = P (3 / 7) := by
  obtain ⟨_, _, hy⟩ := period_of_full_interval hP (s := 1 / 8) (t := 1 / 7)
    (by norm_num) (by norm_num) (by linarith)
  have hr := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 4) 0
    (bot := 1 / 8) (top := 1 / 7) (b := 3 / 7) (t := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hr
  linarith [profile_monotone hP.toIsProfile (by norm_num : (3 : ℝ) / 7 ≤ 1 / 2)]

/-- A full label at the upper cutoff gives strictly positive mass in every
nonempty terminal interval. -/
theorem final_strict_of_full_label (hP : StandingProfile U S P a)
    {e : ℕ} [NeZero e] {μ lam : ZMod e → ℝ} {r : ZMod e}
    (hL : LabelProfile U S t e μ lam) (hr : μ r = t)
    (hs : 0 ≤ s) (hst : s < t) : P s < P t := by
  obtain ⟨ν, _, hK⟩ := exists_labelProfile (S := S) U hs e
  have hle (i : ZMod e) : ν i ≤ μ i := by
    apply le_of_tendsto_of_tendsto' (hK.mass i) (hL.mass i)
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg e)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro z hz
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_labelMembers.mp hz
    exact mem_labelMembers.mpr ⟨h₁, h₂.trans (Nat.floor_mono
      (mul_le_mul_of_nonneg_right hst.le (Nat.cast_nonneg n))), h₃, h₄⟩
  have he := Nat.pos_of_ne_zero (NeZero.ne e)
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hlt : ν r < μ r := (labelMass_le_width he hP hs hK r).trans_lt
    (max_lt (by linarith) (by linarith))
  have hsum : ∑ i, ν i < ∑ i, μ i := Finset.sum_lt_sum (fun i _ => hle i)
    ⟨r, Finset.mem_univ _, hlt⟩
  rw [sum_labelMass hP.toIsProfile hK, sum_labelMass hP.toIsProfile hL] at hsum
  exact lt_of_mul_lt_mul_left hsum (Nat.cast_nonneg e)

/-- A full interval just above a cutoff greater than one third rules out a
full zero label below it. Reflect a shell member of the target residue. -/
theorem final_no_full_zero (hP : StandingProfile U S P a)
    {e : ℕ} [NeZero e] {μ lam : ZMod e → ℝ}
    (hL : LabelProfile U S t e μ lam) (ht : 1 / 3 < t)
    (hts : t < s) (hs : s < 1) (hfull : P s - P t = s - t) : μ 0 ≠ t := by
  have he := Nat.pos_of_ne_zero (NeZero.ne e)
  have ht₀ : 0 ≤ t := by linarith
  obtain ⟨y, Y, hy, hY, hlo, hhi⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop ht₀)
    (tendsto_floor_mul_div hP.le_atTop (ht₀.trans hts.le))
    hts (fun n => (n : ZMod e)) (by
      rw [show s - t - P s + P t = 0 by linarith]
      exact div_pos (by linarith) (Nat.cast_pos.mpr he))
  let v : ℕ → ℤ := fun n => (n : ℤ) - y n
  have ho : ∀ᶠ n in U, ¬ MemInt (S n) (v n) ∧ (e : ℤ) ∣ v n := by
    filter_upwards [hy, hP.omits] with n hyn hn
    refine ⟨not_memInt_sub hn hyn.1, ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [v, hyn.2]
  have hv : Tendsto (fun n => (v n : ℝ) / n) U (𝓝 (1 - Y)) := by
    refine (tendsto_const_nhds.sub hY).congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [v, sub_div, div_self hn']
  have h := Row17.zeroClass_reflection hP.le_atTop he ht₀ hL ho hv
  exact (h.trans_lt (max_lt (by linarith) (by linarith))).ne

/-- The two alternatives at the first switch, including the small-minimum case. -/
def FinalElevenCases (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) : Prop :=
  P (1 / 7) - P (1 / 8) = 1 / 56 ∨
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S (61 / 140) 11 μ lam ∧ μ 0 = 61 / 140

/-- The four alternatives at the second switch. With total mass three
twenty-eighths, vanishing at one third means the terminal interval is full. -/
def FinalThirteenCases (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) : Prop :=
  P (1 / 7) - P (1 / 8) = 1 / 56 ∨ P (1 / 9) - P (1 / 10) = 1 / 90 ∨
    P (1 / 3) = 0 ∨
    ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S (37 / 84) 13 μ lam ∧ μ 0 = 37 / 84

/-- Reaching the constant construction forces equality on the whole plateau. -/
theorem final_plateau (hP : StandingProfile U S P a) (hub : P t ≤ 3 / 28)
    (hst : s ≤ t) (hm : 3 / 28 ≤ P s) :
    P s = 3 / 28 ∧ P t = 3 / 28 ∧ ∀ u, s ≤ u → u ≤ t → P u = 3 / 28 := by
  have hmono := profile_monotone hP.toIsProfile
  exact ⟨le_antisymm ((hmono hst).trans hub) hm, le_antisymm hub (hm.trans (hmono hst)),
    fun _ h₁ h₂ => le_antisymm ((hmono h₂).trans hub) (hm.trans (hmono h₁))⟩

/-- Reaching the interval construction forces equality throughout the
slope-one segment starting at the second switch. -/
theorem final_slope_one (hP : StandingProfile U S P a) (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hs : 37 / 84 ≤ s) (hm : s - 1 / 3 ≤ P s) :
    P s = s - 1 / 3 ∧ P (37 / 84) = 3 / 28 ∧
      ∀ u, 37 / 84 ≤ u → u ≤ s → P u = u - 1 / 3 := by
  have hb := final_thirteen_bound hP hd
  have hh := profile_sub_le hP.toIsProfile hs
  refine ⟨by linarith, by linarith, fun u h₁ h₂ => ?_⟩
  linarith [profile_sub_le hP.toIsProfile h₁, profile_sub_le hP.toIsProfile h₂]

/-- Strictly left of the first switch, a plateau excludes the multiples
of eleven from the endpoint classification. -/
theorem final_eleven_left (hP : StandingProfile U S P a) (hd : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hcases : P (61 / 140) = 3 / 28 → FinalElevenCases U S P)
    (hs : 3 / 7 < s) (hs' : s < 61 / 140) (hm : 3 / 28 ≤ P s) :
    P s = 3 / 28 ∧ P (1 / 7) - P (1 / 8) = 1 / 56 := by
  have hb : P (61 / 140) ≤ 3 / 28 := by
    linarith [final_eleven_bound hP hd le_rfl (by norm_num)]
  obtain ⟨hx, ht, _⟩ := final_plateau hP hb hs'.le hm
  refine ⟨hx, ?_⟩
  rcases hcases ht with h | ⟨μ, lam, hL, hzero⟩
  · exact h
  · exact False.elim ((final_strict_of_full_label hP hL hzero (by linarith) hs').ne
      (hx.trans ht.symm))

/-- Right of the first switch the competitive affine mass exceeds the
constant construction, ruling out the reflected gap of order seven. -/
theorem final_eleven_right (hP : StandingProfile U S P a) (hd : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hs : 61 / 140 < s) (hs' : s ≤ 4 / 9) (hm : (5 * s - 1) / 11 ≤ P s) :
    P s = (5 * s - 1) / 11 ∧ P (1 / 7) - P (1 / 8) ≠ 1 / 56 := by
  refine ⟨le_antisymm (final_eleven_bound hP hd hs.le hs') hm, fun h => ?_⟩
  have h₁ := profile_monotone hP.toIsProfile (show s ≤ 1 / 2 by linarith)
  have h₂ := profile_monotone hP.toIsProfile (by norm_num : (3 : ℝ) / 7 ≤ 61 / 140)
  linarith [final_seven_reflection hP h, final_eleven_bound hP hd le_rfl (by norm_num)]

/-- Strictly left of the second switch, every alternative except order
seven puts positive mass in the gap. -/
theorem final_thirteen_left (hP : StandingProfile U S P a) (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hcases : P (37 / 84) = 3 / 28 → FinalThirteenCases U S P)
    (hs : 3 / 7 < s) (hs' : s < 37 / 84) (hm : 3 / 28 ≤ P s) :
    P s = 3 / 28 ∧ P (1 / 7) - P (1 / 8) = 1 / 56 := by
  obtain ⟨hx, ht, _⟩ := final_plateau hP (final_thirteen_bound hP hd) hs'.le hm
  refine ⟨hx, ?_⟩
  rcases hcases ht with h | h | h | ⟨μ, lam, hL, hzero⟩
  · exact h
  · have h₁ := profile_sub_le hP.toIsProfile (show 2 / 5 ≤ s by linarith)
    have h₂ := profile_sub_le hP.toIsProfile (by norm_num : (37 : ℝ) / 84 ≤ 4 / 9)
    linarith [final_nine_growth hP h]
  · linarith [profile_sub_le hP.toIsProfile (show 1 / 3 ≤ s by linarith)]
  · exact False.elim ((final_strict_of_full_label hP hL hzero (by linarith) hs').ne
      (hx.trans ht.symm))

/-- Strictly right of the second switch, only order nine and the terminal
interval are compatible with the full shell above the switch. -/
theorem final_thirteen_right (hP : StandingProfile U S P a) (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hcases : P (37 / 84) = 3 / 28 → FinalThirteenCases U S P)
    (hs : 37 / 84 < s) (hs' : s ≤ 4 / 9) (hm : s - 1 / 3 ≤ P s) :
    P s = s - 1 / 3 ∧ (P (1 / 9) - P (1 / 10) = 1 / 90 ∨ P (1 / 3) = 0) := by
  obtain ⟨hx, ht, _⟩ := final_slope_one hP hd hs.le hm
  refine ⟨hx, ?_⟩
  rcases hcases ht with h | h | h | ⟨μ, lam, hL, hzero⟩
  · have h₁ := profile_monotone hP.toIsProfile (show s ≤ 1 / 2 by linarith)
    have h₂ := profile_monotone hP.toIsProfile (by norm_num : (3 : ℝ) / 7 ≤ 37 / 84)
    linarith [final_seven_reflection hP h]
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (final_no_full_zero hP hL (by norm_num) hs (by linarith)
      (by linarith) hzero)

end Erdos361.Reciprocal
