module

public import Erdos361.Certificates.Row0SmallCells.Rows
public import Erdos361.UpperBound.Rows.Row0Ranges.Assembly
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0.PureWindow
import Erdos361.UpperBound.Rows.Row0Ranges.Conductors
import Erdos361.UpperBound.Rows.Row0Ranges.TopCaps
import Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorG38
import Erdos361.UpperBound.Rows.Row25.High
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The top and sixfold short window at the upper FixedMiddle scales -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0Ranges

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem sixfold_clipped_ranks {e r : ℕ} (hdiv : ¬ e ∣ 60060) (hr : 1 ≤ r)
    (h6 : 6 * (r - 1) + 2 + (2 - e % 2) ≤ e) :
    45 * r ≤ 8 * e ∨ (e = 9 ∧ r ≤ 2) ∨ (e = 16 ∧ r ≤ 3) ∨ (e = 27 ∧ r ≤ 5) := by
  by_cases he : 45 ≤ e
  · left
    have hmod := Nat.mod_lt e (by decide : 0 < 2)
    omega
  · interval_cases e <;> norm_num at * <;> omega

/-- Put a strictly earlier zero tail under the table ceiling with zero sublinear error. -/
private theorem no_tail_before_conductor (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hex : 1 / 30 < P (7 / 30)) {e : ℕ} {c : ℚ} {C : ℝ}
    (hlookup : Certificates.SmallScale.conductor e = some c) (hC : C < c) :
    ¬ LabelTail U S e 0 C := by
  intro htail
  apply hex.not_ge
  apply conductor_le hP hdiv hlookup (le_refl (c : ℝ)) (θ := fun _ => 0)
  · simp
  · filter_upwards [htail ((c : ℝ) - C) (sub_pos.mpr hC)] with n hn z hz hsite
    apply hn z ((ZMod.natCast_eq_zero_iff _ _).mpr hz)
    rw [show C + ((c : ℝ) - C) = c by ring]
    simpa using hsite

/-- Above the three-window boundary, six copies pack in the clipped host. At the only
three ranks exceeding 8/45 of that host the conductor excludes a half-full zero fiber. -/
theorem fixedMiddle_sixfold_le (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hex : 1 / 30 < P (7 / 30))
    (hlo : 7 / 90 < a) (hhi : a ≤ 19 / 240) :
    windowMass P a (7 / 30 - a) ≤ max (a / 6) (8 * (7 / 30 - 2 * a) / 45) := by
  let z := windowMass P a (7 / 30 - a)
  rcases le_or_gt z (a / 6) with h | h
  · exact le_max_of_le_left h
  have hn {e : ℕ} (h : e = 9 ∨ e = 16 ∨ e = 27) : ¬ LabelTail U S e 0 (2 * (7 / 30 - a) - a) := by
    rcases h with rfl | rfl | rfl
    · apply no_tail_before_conductor hP hdiv hex (c := 7 / 25) (by decide +kernel)
      norm_num
      linarith
    · apply no_tail_before_conductor hP hdiv hex (c := 7 / 30) (by decide +kernel)
      norm_num
      linarith
    · apply no_tail_before_conductor hP hdiv hex (c := 7 / 30) (by decide +kernel)
      norm_num
      linarith
  obtain ⟨e, r, H⟩ := Row0.exists_pure_window_bounds (h := 6) (t := 7 / 30 - a)
    (ray := fun e => e = 9 ∨ e = 16 ∨ e = 27) hP hdiv (by linarith) (by linarith)
    (by decide) (by norm_num; linarith) (by simpa [z] using h) (fun _ he _ => hn he)
  have h6 := H.rank_even (by decide)
  rcases sixfold_clipped_ranks H.order_omits H.rank_pos h6 with
    hsmall | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · apply le_max_of_le_right
    have hpack := H.packing.trans (mul_le_mul_of_nonneg_left
      (min_le_right a (7 / 30 - a - a)) (Nat.cast_nonneg r))
    have hsmallR : (45 : ℝ) * r ≤ 8 * e := by exact_mod_cast hsmall
    have he : (0 : ℝ) < e := Nat.cast_pos.mpr H.order_pos
    have hbound : (e : ℝ) * (45 * z) ≤ e * (8 * (7 / 30 - 2 * a)) := by
      dsimp [z]
      nlinarith only [hpack, mul_le_mul_of_nonneg_right hsmallR
        (show (0 : ℝ) ≤ 7 / 30 - 2 * a by linarith)]
    linarith only [le_of_mul_le_mul_left hbound he]
  all_goals
    apply le_max_of_le_left
    have hhalf := H.half_zero (by simp)
    norm_num at hhalf
    have ha : 0 ≤ a := by linarith
    first
    | have hR : (r : ℝ) ≤ 2 := by exact_mod_cast hr
      nlinarith only [hhalf, mul_le_mul_of_nonneg_right hR ha]
    | have hR : (r : ℝ) ≤ 3 := by exact_mod_cast hr
      nlinarith only [hhalf, mul_le_mul_of_nonneg_right hR ha, ha]
    | have hR : (r : ℝ) ≤ 5 := by exact_mod_cast hr
      nlinarith only [hhalf, mul_le_mul_of_nonneg_right hR ha]

/-- Once the sixfold window exceeds one sixth of the period, only five ranks can
fail the extra-slot test. -/
theorem sixfold_extra_ranks {e r : ℕ} (hd : ¬ e ∣ 60060) (hr : 1 ≤ r)
    (h6 : 6 * (r - 1) + 2 + (2 - e % 2) ≤ e) (hz : e < 6 * r)
    (hroom : ¬ e < r + 6 * (r - 1)) :
    (e = 9 ∧ r = 2) ∨ (e = 16 ∧ r = 3) ∨ (e = 17 ∧ r = 3) ∨
      (e = 23 ∧ r = 4) ∨ (e = 29 ∧ r = 5) := by
  have hbound : e ≤ 29 := by omega
  interval_cases e <;> norm_num at * <;> omega

/-- The paired-hole cost of the seventh slot handles every large order. The eight-slot
cost at order 16 is the only term above one sixth of the minimum. -/
theorem fixedMiddle_physical_six (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (_hex : 1 / 30 < P (7 / 30))
    (hlo : 19 / 330 ≤ a) (hhi : a ≤ 19 / 240) :
    windowMass P a (7 / 30 - a) ≤ max (a / 6) ((7 / 30 + a - 1 / 8) / 16) := by
  let z := windowMass P a (7 / 30 - a)
  by_contra hn
  have hbad := lt_of_not_ge hn
  have h₆ : a / 6 < z := (le_max_left _ _).trans_lt hbad
  have h₁₆ : (7 / 30 + a - 1 / 8) / 16 < z := (le_max_right _ _).trans_lt hbad
  have ha : 0 < a := by linarith
  obtain ⟨e, r, H⟩ := Row0.exists_pure_window_bounds hP hdiv ha (h := 6) (t := 7 / 30 - a)
    (ray := fun _ => False) (by linarith) (by decide) (by norm_num; linarith)
    (by simpa [z] using h₆) (fun _ he _ => he.elim)
  have hE : (0 : ℝ) < e := Nat.cast_pos.mpr H.order_pos
  have hz : (e : ℝ) * a < e * (6 * z) :=
    mul_lt_mul_of_pos_left (by linarith only [h₆]) hE
  have hpack : (e : ℝ) * z ≤ r * a :=
    H.packing.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
  have hsur : e < 6 * r := by
    by_contra! hn
    have hmul := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hn : (6 : ℝ) * r ≤ e) ha.le
    nlinarith only [hmul, hz, hpack]
  have heven := H.rank_even (by decide)
  have hmod := Nat.mod_lt e (by decide : 0 < 2)
  have hr := H.rank_pos
  have hCoeff : 6 * r ≤ e + 3 := by omega
  have hD : 6 * ((r : ℝ) * a - e * z) < 3 * a := by
    have hmul := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hCoeff : (6 : ℝ) * r ≤ e + 3) ha.le
    nlinarith only [hmul, hz]
  have hplain : 2 * ((r : ℝ) * a - e * z) < a := by linarith only [hD]
  by_cases hroom : e < r + 6 * (r - 1)
  · have hcost := H.paired hroom (by change (r : ℝ) * a - e * z < a; linarith only [hD, ha])
    change 1 ≤ (6 + 1 : ℝ) * (7 / 30 - a - a) + 6 * ((r : ℝ) * a - e * z) at hcost
    linarith only [hcost, hD, hlo]
  rcases sixfold_extra_ranks H.order_omits hr heven hsur hroom with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := H.rank_nine rfl (by decide)
    omega
  · have hcost := H.forced 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) hplain
    change 1 ≤ (8 : ℝ) * (7 / 30 - a - a + ((3 : ℝ) * a - 16 * z)) at hcost
    linarith only [hcost, h₁₆]
  · have hcost := H.forced 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) hplain
    change 1 ≤ (8 : ℝ) * (7 / 30 - a - a + ((3 : ℝ) * a - 17 * z)) at hcost
    linarith only [hcost, h₁₆, hhi, hlo, h₆]
  · have hcost := H.forced 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) hplain
    change 1 ≤ (8 : ℝ) * (7 / 30 - a - a + ((4 : ℝ) * a - 23 * z)) at hcost
    linarith only [hcost, h₁₆, hhi, hlo, h₆]
  · have hcost := H.forced 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) hplain
    change 1 ≤ (7 : ℝ) * (7 / 30 - a - a + ((5 : ℝ) * a - 29 * z)) at hcost
    linarith only [hcost, h₁₆, hhi, hlo, h₆]

/-- The ordinary sixfold row and its clipped version overlap at 7/90. -/
theorem fixedMiddle_upper_scaled : Range (36 / 463) (19 / 240) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hlo hhi hex
  have hdiv := hS.mono fun _ hn => hn.1
  have htop := topCap_quarter hP hS (by linarith) (by linarith) hex
  apply hex.not_ge
  rcases le_or_gt a (7 / 90) with ha | ha
  · have hcap : Certificates.Row0SmallCells.wordCap 8 false (7 / 30 - 36 / 463) 0
        (36 / 463) 6 0 0 ≤ 16 / 15 := by decide +kernel
    have hcast := (Rat.cast_le (K := ℝ)).mpr hcap
    push_cast at hcast
    have hshort := exterior_trimmed_pure hP hdiv hex (by linarith) (p := 1) (h := 6)
      (by decide) (by decide) (t := 7 / 30 - a) (δ := 0) le_rfl (by linarith)
      (by norm_num; linarith) (u := 7 / 30 - 36 / 463) (l := 36 / 463)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, mul_zero, add_zero] at hshort
    have hmass : 6 * windowMass P a (7 / 30 - a) ≤ a * (16 / 15) :=
      hshort.trans (mul_le_mul_of_nonneg_left hcast (by linarith))
    have hsite := (Row25.high_block_le_host hP (by linarith) (t := 7 / 30 - 2 * a)
      (by linarith) 1).trans (min_le_right _ _)
    simp only [Nat.cast_one, one_mul] at hsite
    have hsum := windowTelescoping hP (7 / 30) 3 (by norm_num; linarith)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    norm_num at hsum
    linarith
  · have hshort := fixedMiddle_sixfold_le hP hdiv hex ha hhi
    have hsum := windowTelescoping hP (7 / 30) 2 (by norm_num; linarith)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
    norm_num at hsum
    rcases le_total (a / 6) (8 * (7 / 30 - 2 * a) / 45) with h | h
    · rw [max_eq_right h] at hshort
      linarith
    · rw [max_eq_left h] at hshort
      linarith

/-- The sixfold middle-window cap from a rational lower bound on the minimum. -/
theorem fixedMiddle_middle_cap (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hex : 1 / 30 < P (7 / 30)) (hlo : 1 / 16 ≤ a) (hhi : a ≤ 36 / 463)
    {l c : ℚ} (hl : 0 < l) (hla : (l : ℝ) ≤ a)
    (hc : Certificates.Row0SmallCells.wordCap 8 false (7 / 30 - l) 0 l 6 0 0 ≤ c) :
    6 * windowMass P a (7 / 30 - a) ≤ a * (c : ℝ) := by
  have hcap := (Rat.cast_le (K := ℝ)).mpr hc
  have hshort := exterior_trimmed_pure hP hdiv hex (by linarith) (p := 1) (h := 6)
    (by decide) (by decide) (t := 7 / 30 - a) (δ := 0) le_rfl (by linarith)
    (by norm_num; linarith) (u := 7 / 30 - l) (l := l)
    (by push_cast; linarith) hl (by simpa using hla)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, mul_zero, add_zero] at hshort
  exact hshort.trans (mul_le_mul_of_nonneg_left hcap (by linarith))

/-- A short donor below one eighth of its host is covered throughout the remaining
FixedMiddle scales by a sixfold middle window and the quarter cap on the top window. -/
theorem fixedMiddle_small_le (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 1 / 16 ≤ a) (hhi : a ≤ 36 / 463)
    (hsmall : P (7 / 30 - 2 * a) ≤ max 0 (7 / 30 - 3 * a) / 8) : P (7 / 30) ≤ 1 / 30 := by
  by_contra! hex
  rw [max_eq_right (by linarith)] at hsmall
  have htop := topCap_quarter hP hS (by linarith) (by linarith) hex
  have hdiv := hS.mono fun _ hn => hn.1
  have hsum : P (7 / 30) = windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) +
      P (7 / 30 - 2 * a) := by
    unfold windowMass
    rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring]
    ring
  rcases le_or_gt a (19 / 270) with ha | ha
  · have h := fixedMiddle_middle_cap hP hdiv hex hlo hhi (l := 1 / 16) (c := 146 / 135) (by norm_num) (by norm_num; linarith) (by decide +kernel)
    norm_num at h
    linarith
  · have h := fixedMiddle_middle_cap hP hdiv hex hlo hhi (l := 19 / 270) (c := 16 / 15) (by norm_num) (by norm_num; linarith) (by decide +kernel)
    norm_num at h
    linarith

end Erdos361.Row0Ranges
