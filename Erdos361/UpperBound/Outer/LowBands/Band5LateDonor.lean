module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The late two-row donor intervals of band five

The recorded donor floor in each interval exceeds half of the terminal width. The
difference step and Lev parameter are therefore both one. A finite list of intervals
excluded by the donor leaves less than the baseline available through the join.
-/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

private structure DonorExclusion where
  lo : ℚ
  hi : ℚ
  copies : ℕ
  multiplicity : ℕ

private def DonorExclusion.check (lo hi p : ℚ) (e : DonorExclusion) : Bool :=
  decide (2 ≤ e.copies ∧ 0 < e.multiplicity ∧ e.lo ≤ e.hi ∧
    1 - e.copies * (lo + p) ≤ e.multiplicity * e.lo ∧
    e.multiplicity * e.hi ≤ 1 - ((e.copies : ℚ) - 4) * lo - 2 * (4 / 21) + 2 * p ∧
    e.multiplicity * e.hi ≤ 1 - ((e.copies : ℚ) - 4) * hi - 2 * (4 / 21) + 2 * p)

private def donorGaps (hi : ℚ) : ℚ → List DonorExclusion → ℚ
  | lo, [] => hi - lo
  | lo, e :: es => e.lo - lo + donorGaps hi e.hi es

private def donorChain (hi : ℚ) : ℚ → List DonorExclusion → Bool
  | lo, [] => decide (lo ≤ hi)
  | lo, e :: es => decide (lo ≤ e.lo) && donorChain hi e.hi es

private theorem profile_donorGaps_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile U S P) {hi : ℚ} :
    ∀ {lo : ℚ} {es : List DonorExclusion}, donorChain hi lo es = true →
      (∀ e ∈ es, P e.lo = P e.hi) → P hi - P lo ≤ (donorGaps hi lo es : ℝ) := by
  intro lo es
  induction es generalizing lo with
  | nil =>
    intro hchain _
    have hle : lo ≤ hi := of_decide_eq_true hchain
    have hleR : (lo : ℝ) ≤ hi := by exact_mod_cast hle
    simpa only [donorGaps, Rat.cast_sub] using profile_sub_le hP hleR
  | cons e es ih =>
    intro hchain hflat
    simp only [donorChain, Bool.and_eq_true, decide_eq_true_eq] at hchain
    have hgap := profile_sub_le hP (show (lo : ℝ) ≤ e.lo by exact_mod_cast hchain.1)
    have hfirst := hflat e List.mem_cons_self
    have hrest := ih hchain.2 fun b hb => hflat b (List.mem_cons_of_mem _ hb)
    simp only [donorGaps, Rat.cast_add, Rat.cast_sub]
    linarith only [hgap, hfirst, hrest]

private theorem profile_flat_of_checked_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a w p : ℝ} (hP : StandingProfile U S P a)
    (hblock : ∀ h : ℕ, 2 ≤ h → ∃ A Z : ℕ → ℝ,
      Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * w - 2 * p)) ∧
      Tendsto (fun n => Z n / n) U (𝓝 (h * a + (h - 2) * w + 2 * p)) ∧
      ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    {lo hi v : ℚ} (ha₀ : 0 < a) (ha : (lo : ℝ) ≤ a) (ha' : a ≤ hi)
    (hw : w ≤ 4 / 21 - 2 * a) (hpw : p ≤ w) (hv : (v : ℝ) ≤ p)
    {e : DonorExclusion} (he : e.check lo hi v = true) : P e.lo = P e.hi := by
  simp only [DonorExclusion.check, decide_eq_true_eq] at he
  obtain ⟨hh, hm, hends, hright, hleft₁, hleft₂⟩ := he
  let h := e.copies
  let m := e.multiplicity
  let α : ℝ := h * a + 2 * w - 2 * p
  let ζ : ℝ := h * a + (h - 2) * w + 2 * p
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hleft₁R : (m : ℝ) * e.hi ≤ 1 - ((h : ℝ) - 4) * lo - 2 * (4 / 21) + 2 * (v : ℝ) := by
    simpa [h, m] using (Rat.cast_le (K := ℝ)).mpr hleft₁
  have hleft₂R : (m : ℝ) * e.hi ≤ 1 - ((h : ℝ) - 4) * hi - 2 * (4 / 21) + 2 * (v : ℝ) := by
    simpa [h, m] using (Rat.cast_le (K := ℝ)).mpr hleft₂
  have hrightR : (1 : ℝ) - h * ((lo : ℝ) + v) ≤ m * e.lo := by exact_mod_cast hright
  have hleft : α + m * (e.hi : ℝ) ≤ 1 := by
    rcases le_or_gt (4 : ℝ) h with hc | hc
    · dsimp [α, h, m] at *
      nlinarith only [mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hc), hleft₂R, hw, hv]
    · dsimp [α, h, m] at *
      nlinarith only [mul_le_mul_of_nonpos_left ha (sub_nonpos.mpr hc.le), hleft₁R, hw, hv]
  have hright' : (1 : ℝ) ≤ ζ + m * (e.lo : ℝ) := by
    dsimp [ζ]
    nlinarith only [hrightR, mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ h by positivity),
      mul_le_mul_of_nonneg_left hpw (sub_nonneg.mpr hhR),
      mul_le_mul_of_nonneg_left hv (show (0 : ℝ) ≤ h by positivity)]
  have hα : 0 < α := by
    dsimp [α]
    linarith only [mul_pos (show (0 : ℝ) < h by linarith only [hhR]) ha₀, hpw]
  obtain ⟨A, Z, hA, hZ, hmem⟩ := hblock h hh
  have hendsR : (e.lo : ℝ) ≤ e.hi := by exact_mod_cast hends
  rcases hendsR.eq_or_lt with hend | hend
  · rw [hend]
  refine hP.toIsProfile.eq_of_const hend
    (exclusion U S P _ _ hP.toIsProfile hP.omits ?_).2
    ⟨le_rfl, hend.le⟩ ⟨hend.le, le_rfl⟩
  intro y β hlo hhi hy hβ
  have hscale : Tendsto (fun n : ℕ => (m : ℝ) * y n / n) U (𝓝 ((m : ℝ) * β)) :=
    (hβ.const_mul (m : ℝ)).congr fun n => (mul_div_assoc _ _ _).symm
  refine strictStraddle U S 1 (fun n => A n + (m : ℝ) * y n) (fun n => Z n + (m : ℝ) * y n)
    (α + m * β) (ζ + m * β) hP.le_atTop ?_ ?_ ?_ ?_ ?_
  · simpa only [add_div] using hA.add hscale
  · simpa only [add_div] using hZ.add hscale
  · linarith only [hleft, mul_lt_mul_of_pos_left hhi hmR]
  · linarith only [hright', mul_lt_mul_of_pos_left hlo hmR]
  · filter_upwards [hmem, hy, hA.eventually (lt_mem_nhds hα),
      hP.le_atTop (eventually_gt_atTop 0)] with n hb hyn hAn hn z hzA hzZ _
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hAn' := (div_pos_iff_of_pos_right hnR).mp hAn
    have hle : m * y n ≤ z := by
      exact_mod_cast (show (m : ℝ) * y n ≤ z by linarith)
    have hsubR : ((z - m * y n : ℕ) : ℝ) = z - (m : ℝ) * y n := by
      rw [Nat.cast_sub hle, Nat.cast_mul]
    have hsub : z - m * y n ∈ S n := hb _ (by rw [hsubR]; linarith) (by rw [hsubR]; linarith)
    have hsum := (S n).add_mem ((S n).nsmul_mem hyn m) hsub
    rwa [smul_eq_mul, Nat.add_sub_of_le hle] at hsum

private theorem band5_lateDonor_le_of_chain {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {lo hi v : ℚ} {es : List DonorExclusion}
    (ha₀ : 0 < a) (ha : (lo : ℝ) ≤ a) (ha' : a ≤ hi) (ht : (0 : ℝ) ≤ 4 / 21 - a)
    (hv₀ : (0 : ℝ) < v) (hv : (v : ℝ) ≤ P (4 / 21 - a)) (hdense : 4 / 21 - 2 * a < 2 * (v : ℝ))
    (hchain : donorChain (4 / 21) lo es = true)
    (hchecks : es.all (DonorExclusion.check lo hi v) = true)
    (hgoal : donorGaps (4 / 21) lo es ≤ 1 / 42) : P (4 / 21) ≤ 1 / 42 := by
  let p := P (4 / 21 - a)
  have hp₀ : 0 < p := hv₀.trans_le hv
  obtain ⟨w, d, j, ρ, -, hwt, hd, hj, hdj, -, -, hblock⟩ := shortDonor_levBlock hP ht hp₀
  have hdj₂ : (d : ℝ) * j < 2 := by
    by_contra! hb
    have h := (mul_le_mul_of_nonneg_right hb hp₀.le).trans hdj
    change (v : ℝ) ≤ p at hv
    linarith only [hwt, h, hdense, hv]
  have hdj₁ : d * j = 1 := by
    have h : d * j < 2 := by exact_mod_cast hdj₂
    have hpos := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < j)
    omega
  obtain rfl := Nat.eq_one_of_mul_eq_one_right hdj₁
  obtain rfl := Nat.eq_one_of_mul_eq_one_left hdj₁
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  simp only [Nat.cast_one, one_mul] at hdj
  have hflat (e : DonorExclusion) (he : e ∈ es) : P e.lo = P e.hi := by
    refine profile_flat_of_checked_donor hP ?_ ha₀ ha ha' (by linarith only [hwt]) hdj hv
      (List.all_eq_true.mp hchecks e he)
    intro h hh
    obtain ⟨A, Z, hA, hZ, hmem⟩ := hblock h (by omega)
    refine ⟨A, Z, ?_, ?_, hmem.mono fun n hn z hl hu => hn z (Subsingleton.elim _ _) hl hu⟩
    · simpa [p, show (1 : ℝ) + 1 = 2 by norm_num] using hA
    · simpa [p, show (1 : ℝ) + 1 = 2 by norm_num] using hZ
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale lo ha
  have h := profile_donorGaps_le hP.toIsProfile hchain hflat
  rw [hz, sub_zero] at h
  have hgoalR : (donorGaps (4 / 21) lo es : ℝ) ≤ 1 / 42 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hgoal
  simpa using h.trans hgoalR

private def lateDonorFirst : List DonorExclusion :=
  [⟨5 / 56, 319 / 3528, 4, 7⟩,
   ⟨407 / 4032, 409 / 4032, 2, 8⟩,
   ⟨239 / 2352, 13 / 126, 3, 7⟩,
   ⟨13 / 126, 319 / 3024, 4, 6⟩,
   ⟨319 / 3024, 13 / 120, 5, 5⟩,
   ⟨13 / 120, 227 / 2016, 6, 4⟩,
   ⟨227 / 2016, 181 / 1512, 7, 3⟩,
   ⟨181 / 1512, 15 / 112, 8, 2⟩,
   ⟨15 / 112, 13 / 96, 5, 4⟩,
   ⟨13 / 96, 89 / 504, 9, 1⟩,
   ⟨89 / 504, 181 / 1008, 7, 2⟩,
   ⟨181 / 1008, 13 / 72, 5, 3⟩]

private def lateDonorSecond : List DonorExclusion :=
  [⟨29 / 288, 205 / 2016, 2, 8⟩,
   ⟨205 / 2016, 13 / 126, 3, 7⟩,
   ⟨13 / 126, 53 / 504, 4, 6⟩,
   ⟨53 / 504, 3 / 28, 5, 5⟩,
   ⟨3 / 28, 37 / 336, 6, 4⟩,
   ⟨37 / 336, 29 / 252, 7, 3⟩,
   ⟨29 / 252, 1 / 8, 8, 2⟩,
   ⟨1 / 8, 53 / 420, 4, 5⟩,
   ⟨53 / 420, 13 / 84, 9, 1⟩,
   ⟨13 / 84, 53 / 336, 4, 4⟩,
   ⟨23 / 144, 29 / 168, 7, 2⟩,
   ⟨29 / 168, 5 / 28, 5, 3⟩,
   ⟨5 / 28, 13 / 72, 3, 4⟩]

/-- The first late donor cell closes once its donor prefix supplies the recorded floor. -/
theorem band5_lateDonor_first_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (ha : 5 / 56 ≤ a) (ha' : a ≤ 23 / 252) (hv : 1 / 144 ≤ P (4 / 21 - a)) :
    P (4 / 21) ≤ 1 / 42 := by
  apply band5_lateDonor_le_of_chain (lo := 5 / 56) (hi := 23 / 252) (v := 1 / 144)
    (es := lateDonorFirst) hP (by linarith only [ha]) (by simpa using ha)
    (by simpa using ha') (by linarith only [ha']) (by norm_num) (by simpa using hv)
  · norm_num
    linarith only [ha]
  all_goals decide +kernel

/-- The last late donor cell closes once its donor prefix supplies the recorded floor. -/
theorem band5_lateDonor_second_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (ha : 23 / 252 ≤ a) (ha' : a ≤ 2 / 21) (hv : 1 / 168 ≤ P (4 / 21 - a)) :
    P (4 / 21) ≤ 1 / 42 := by
  apply band5_lateDonor_le_of_chain (lo := 23 / 252) (hi := 2 / 21) (v := 1 / 168)
    (es := lateDonorSecond) hP (by linarith only [ha]) (by simpa using ha)
    (by simpa using ha') (by linarith only [ha']) (by norm_num) (by simpa using hv)
  · norm_num
    linarith only [ha]
  all_goals decide +kernel

end Erdos361
