module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The donor window of band six

An excess at the join `9/56` forces the short donor below `9/56 - a` to occupy more than half
its available width, either by the top cap of `2a/11` when `a ≥ 1/13` or by the terminal
word of five top and three donor copies when `a ≥ 33/448`. The donor has difference step
and Lev parameter 1. A member added `m` times to a member of a block of `h` copies would hit
the target for scales in the exclusion interval. The intervals for
`(h, m) = (8, 4), (10, 2), (11, 1), (9, 2), (7, 3)` overlap, so the donor mass
and the two gaps at the ends bound the profile at the join by `1/56`. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- A filled block with endpoints of scale `α` and `ζ` makes the profile constant from
`(1 - ζ)/m` to `(1 - α)/m`. -/
private theorem profile_eq_of_donor_block {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a α ζ : ℝ} (hP : StandingProfile U S P a) {m : ℕ} (hm : 0 < m)
    (hα : 0 < α) (hαζ : α < ζ) {A Z : ℕ → ℝ}
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hblock : ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
    P ((1 - ζ) / m) = P ((1 - α) / m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hends : (1 - ζ) / (m : ℝ) < (1 - α) / m :=
    div_lt_div_of_pos_right (by linarith) hmR
  refine hP.toIsProfile.eq_of_const hends
    (exclusion U S P _ _ hP.toIsProfile hP.omits ?_).2
    ⟨le_rfl, hends.le⟩ ⟨hends.le, le_rfl⟩
  intro y β hlo hhi hy hβ
  rw [div_lt_iff₀ hmR] at hlo
  rw [lt_div_iff₀ hmR] at hhi
  have hscale : Tendsto (fun n : ℕ => (m : ℝ) * y n / n) U (𝓝 ((m : ℝ) * β)) :=
    (hβ.const_mul (m : ℝ)).congr fun n => (mul_div_assoc _ _ _).symm
  refine strictStraddle U S 1 (fun n => A n + (m : ℝ) * y n) (fun n => Z n + (m : ℝ) * y n)
    (α + m * β) (ζ + m * β) hP.le_atTop ?_ ?_ (by linarith) (by linarith) ?_
  · simpa only [add_div] using hA.add hscale
  · simpa only [add_div] using hZ.add hscale
  · filter_upwards [hblock, hy, hA.eventually (lt_mem_nhds hα),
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

/-- The same five blocks close the two regions of the donor mass allowed by the top cap
and the mixed word. -/
private theorem band6_donor_le_of_floor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha' : a ≤ 9 / 112)
    (hfloor : 1 / 56 < P (9 / 56) →
      (1 / 13 ≤ a ∧ 1 / 56 - 2 * a / 11 < P (9 / 56 - a)) ∨
      (33 / 448 ≤ a ∧ (5 / 56 - a) / 2 < P (9 / 56 - a))) : P (9 / 56) ≤ 1 / 56 := by
  by_contra! hlt
  set p := P (9 / 56 - a) with hpdef
  have hp := hfloor hlt
  have ha0 : 0 < a := by rcases hp with ⟨ha, -⟩ | ⟨ha, -⟩ <;> linarith only [ha]
  have hp0 : 0 < p := by rcases hp with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith only [h, ha']
  obtain ⟨w, d, j, ρ, hw0, hwt, hd1, hj1, hdj, -, -, hblock⟩ :=
    shortDonor_levBlock hP (t := 9 / 56 - a) (by linarith) hp0
  -- Over half the available width is occupied, so the difference step and Lev parameter are 1.
  have hdj2 : (d : ℝ) * j < 2 := by
    by_contra! h2
    have : 2 * p ≤ w := (mul_le_mul_of_nonneg_right h2 hp0.le).trans hdj
    rcases hp with ⟨ha, h⟩ | ⟨ha, h⟩ <;> linarith only [this, ha, h, hwt]
  have hdj1 : d * j = 1 := by
    have h2 : d * j < 2 := by exact_mod_cast hdj2
    have h0 := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < j)
    omega
  obtain rfl := Nat.eq_one_of_mul_eq_one_right hdj1
  obtain rfl := Nat.eq_one_of_mul_eq_one_left hdj1
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  simp only [Nat.cast_one, one_mul] at hdj
  change p ≤ w at hdj
  let L (h m : ℝ) := (1 - (h * a + (h - 2) * w + 2 * p)) / m
  let R (h m : ℝ) := (1 - (h * a + 2 * w - 2 * p)) / m
  have hflat (h m : ℕ) (hh : 4 ≤ h) (hm : 0 < m) : P (L h m) = P (R h m) := by
    obtain ⟨A, Z, hA, hZ, hmem⟩ := hblock h (by omega)
    have hA' : Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * w - 2 * p)) := by
      convert hA using 2
      simp only [Nat.cast_one, hpdef]
      ring
    have hZ' : Tendsto (fun n => Z n / n) U (𝓝 (h * a + (h - 2) * w + 2 * p)) := by
      convert hZ using 2
      simp only [Nat.cast_one, hpdef]
      ring
    have hhR : (4 : ℝ) ≤ h := by exact_mod_cast hh
    have hprod : 0 < (h : ℝ) * a := mul_pos (by linarith) ha0
    have hspan := mul_nonneg (sub_nonneg.mpr hhR) hw0
    have hα : 0 < (h : ℝ) * a + 2 * w - 2 * p := by linarith only [hprod, hdj]
    have hαζ : (h : ℝ) * a + 2 * w - 2 * p < h * a + (h - 2) * w + 2 * p := by
      linarith only [hspan, hp0]
    exact profile_eq_of_donor_block hP hm hα hαζ hA' hZ'
      (hmem.mono fun n hn z hzA hzZ => hn z (Subsingleton.elim _ _) hzA hzZ)
  have hG₈ := hflat 8 4 (by norm_num) (by norm_num)
  have hG₁₀ := hflat 10 2 (by norm_num) (by norm_num)
  have hG₁₁ := hflat 11 1 (by norm_num) (by norm_num)
  have hG₉ := hflat 9 2 (by norm_num) (by norm_num)
  have hG₇ := hflat 7 3 (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hG₈ hG₁₀ hG₁₁ hG₉ hG₇
  -- Consecutive intervals overlap, so the profile can only increase in the two end gaps.
  have hmono := profile_monotone hP.toIsProfile
  have hO : L 10 2 ≤ R 8 4 ∧ L 11 1 ≤ R 10 2 ∧ L 9 2 ≤ R 11 1 ∧ L 7 3 ≤ R 9 2 := by
    dsimp only [L, R]
    rcases hp with ⟨ha, h⟩ | ⟨ha, h⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [ha, h, hdj, hwt]
  obtain ⟨hO₈, hO₁₀, hO₁₁, hO₉⟩ := hO
  have hleft := hP.toIsProfile.sub_le_max (9 / 56 - a) (L 8 4)
  have hright := hP.toIsProfile.sub_le_max (R 7 3) (9 / 56)
  have hbound : p + max 0 (L 8 4 - (9 / 56 - a)) + max 0 (9 / 56 - R 7 3) ≤ 1 / 56 := by
    rcases max_choice 0 (L 8 4 - (9 / 56 - a)) with h₁ | h₁ <;>
    rcases max_choice 0 (9 / 56 - R 7 3) with h₂ | h₂ <;>
    rw [h₁, h₂] <;> (try dsimp only [L, R]) <;>
    rcases hp with ⟨ha, h⟩ | ⟨ha, h⟩ <;> linarith only [ha, h, hdj, hwt]
  linarith only [hlt, hpdef, hG₈, hG₁₀, hG₁₁, hG₉, hG₇, hmono hO₈, hmono hO₁₀, hmono hO₁₁,
    hmono hO₉, hleft, hright, hbound]

/-- **Band-six donor window, top cap.** With normalized minimum `1/13 ≤ a ≤ 9/112` and a cap
of `2a/11` for the last stretch, the profile at the join is at most the baseline `1/56`. -/
theorem band6_donor_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 1 / 13 ≤ a) (ha' : a ≤ 9 / 112)
    (htop : P (9 / 56) ≤ 2 * a / 11 + P (9 / 56 - a)) : P (9 / 56) ≤ 1 / 56 :=
  band6_donor_le_of_floor hP ha' fun hlt => Or.inl ⟨ha, by linarith⟩

/-- **Band-six donor window, terminal word.** With normalized minimum `33/448 ≤ a ≤ 9/112`,
the diverging rank bound for five top copies and three donor copies bounds the profile
at the join by the baseline `1/56`. -/
theorem band6_donor_le_of_mixed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 33 / 448 ≤ a) (ha' : a ≤ 9 / 112)
    (hmixed : 5 * P (9 / 56) ≤ a + 2 * P (9 / 56 - a)) : P (9 / 56) ≤ 1 / 56 :=
  band6_donor_le_of_floor hP ha' fun hlt => Or.inr ⟨ha, by linarith⟩

end Erdos361
