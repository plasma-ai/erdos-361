module

public import Erdos361.UpperBound.Outer.LowBands.Band9
public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! # Band nine at the join

At the join `u = 6/55`, on targets divisible by `27720`, a half-full fiber at a label `r` modulo
a missing order `d < 30` dividing the least positive member makes the sums of seven labels of
the row miss the target less `2r`, since `9u ≤ 1`. Their aperiodic quotient has order `e ∣ d`.
If `e = d`, the kernel caps of the shifted supports give `P u ≤ 1/110` (`band9_shifted_le`). A
proper `e ≤ 9` divides the target, so `e - 2 ≤ 7` copies of `r` would hit it. The remaining
case is 13 inside 26: Kneser leaves at most two labels modulo 13, so the profile is at most
`u/13` when 13 divides the target or no fiber modulo 13 is half full, and otherwise 13 has a
half-full fiber (`band9_shifted_branch`).

With `band9_cases`, the profile at the join is at most `1/110`, or a missing order 13 or 17 has
a half-full fiber, or the top quotient has order at least 40 and no missing order below 30
dividing the least positive member has a half-full fiber (`band9_join_cases`). -/

@[expose] public section

namespace Erdos361

open Filter Certificates.LowBandsDense

/-- The divisors met by the shifted branch of band nine: an order below 30 missing `27720`,
other than 13 and 17, has besides itself only divisors at most 9 dividing `27720`, and 13
inside 26. -/
theorem band9_shifted_divisors {d e : ℕ} (hd : d < 30) (hd0 : 0 < d) (hd27720 : ¬ d ∣ 27720)
    (hd13 : d ≠ 13) (hd17 : d ≠ 17) (hed : e ∣ d) :
    d = e ∨ (e ≤ 9 ∧ e ∣ 27720) ∨ (e = 13 ∧ d = 26) := by
  have he : e ≤ d := Nat.le_of_dvd hd0 hed
  interval_cases d <;> interval_cases e <;> omega

/-- **Band-nine shifted branch.** At the join `6/55`, on targets divisible by `27720`, a
half-full fiber at a label modulo a missing order `d < 30` dividing the least positive member
gives `P u ≤ 1/110`, or a half-full fiber at a missing order 13 or 17. -/
theorem band9_shifted_branch {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 6 / 55) (hn : ∀ᶠ n : ℕ in U, 27720 ∣ n)
    {d : ℕ} (hd : d < 30) {r : ZMod d}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(6 / 55 : ℝ) * n⌋₊ r).card) :
    P (6 / 55) ≤ 1 / 110 ∨
      ∃ p, (p = 13 ∨ p = 17) ∧ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
          2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(6 / 55 : ℝ) * n⌋₊ r).card := by
  by_cases hex : d = 13 ∨ d = 17
  · exact Or.inr ⟨d, hex, r, hfib⟩
  push Not at hex
  obtain ⟨n₀, h₀, hx₀, hdx₀, hdn₀, -⟩ := (hn.and hfib).exists
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdx₀ hx₀
  have hd27720 : ¬ d ∣ 27720 := fun h => hdn₀ (h.trans h₀)
  have : NeZero d := ⟨hd0.ne'⟩
  have ht : (0 : ℝ) ≤ 6 / 55 := by norm_num
  have hfib' : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(6 / 55 : ℝ) * n⌋₊ r).card :=
    hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hmiss := eventually_not_wordSum_of_halfFull hP ht hd0 (k := 7) (by norm_num) hfib'
  have hr : ∀ᶠ n : ℕ in U, r ∈ rowResidues (S n) d ⌊(6 / 55 : ℝ) * n⌋₊ :=
    hfib'.mono fun n h => mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
      have := (Nat.zero_le _).trans_lt h.2.2
      omega)
  -- The aperiodic quotient of the shifted sums has one order along the ultrafilter.
  have hquot (n : ℕ) : ∃ e, ¬ WordSum (rowResidues (S n) d ⌊(6 / 55 : ℝ) * n⌋₊) 7
      ((n : ZMod d) - (r + r)) → e ∣ d ∧ 0 < e ∧
        Support e 7 ((rowResidues (S n) d ⌊(6 / 55 : ℝ) * n⌋₊).image
          (ZMod.cast : ZMod d → ZMod e)) ∧
        ¬ WordSum ((rowResidues (S n) d ⌊(6 / 55 : ℝ) * n⌋₊).image
          (ZMod.cast : ZMod d → ZMod e)) 7 (ZMod.cast ((n : ZMod d) - (r + r))) := by
    by_cases h : WordSum (rowResidues (S n) d ⌊(6 / 55 : ℝ) * n⌋₊) 7 ((n : ZMod d) - (r + r))
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨e, he⟩ := exists_supportQuotient (by norm_num) (zero_mem_rowResidues _ _ _) h
      exact ⟨e, fun _ => he⟩
  choose E hE using hquot
  obtain ⟨e, -, hEe⟩ := Shared.boundedEventuallyConst U E d
    (hmiss.mono fun n h => Nat.le_of_dvd hd0 (hE n h).1)
  have hq : ∀ᶠ n : ℕ in U, e ∣ d ∧ 0 < e ∧
      Support e 7 (rowResidues (S n) e ⌊(6 / 55 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) e ⌊(6 / 55 : ℝ) * n⌋₊) 7
        ((n : ZMod e) - (ZMod.cast r + ZMod.cast r)) := by
    filter_upwards [hmiss, hEe] with n hmn hEn
    obtain ⟨hed, he0, hS, hW⟩ := hE n hmn
    rw [hEn] at hed he0 hS hW
    rw [image_cast_rowResidues hed] at hS hW
    rw [ZMod.cast_sub hed, ZMod.cast_add hed, ZMod.cast_natCast hed] at hW
    exact ⟨hed, he0, hS, hW⟩
  obtain ⟨n₁, hn₁, hr₁, hed, he0, hS₁, hW₁⟩ := (hn.and (hr.and hq)).exists
  have he2 : 2 ≤ e := by
    have := hS₁.card
    omega
  rcases band9_shifted_divisors hd hd0 hd27720 hex.1 hex.2 hed with
    rfl | ⟨he9, he27720⟩ | ⟨rfl, rfl⟩
  · -- An aperiodic quotient of order `d` itself: the kernel caps of the shifted supports.
    refine Or.inl (band9_shifted_le hP ha hn hd hex.1 hex.2 (r := r) ?_)
    filter_upwards [hfib, hr, hq] with n ⟨hx, hdx, hdn, hcard⟩ hrn ⟨_, _, hS, hW⟩
    rw [ZMod.cast_id] at hW
    exact ⟨hx, hdx, hcard, hdn, hS, hrn, hW⟩
  · -- A small quotient divides the target, so the shifted sums would hit it.
    exfalso
    have : NeZero e := ⟨he0.ne'⟩
    have hr' : (ZMod.cast r : ZMod e) ∈ rowResidues (S n₁) e ⌊(6 / 55 : ℝ) * n₁⌋₊ := by
      rw [← image_cast_rowResidues hed]
      exact Finset.mem_image_of_mem _ hr₁
    exact hW₁ (wordSum_sub_two_of_dvd he2 (by omega) hr' (he27720.trans hn₁))
  · -- The quotient 13 inside 26 leaves at most two labels modulo 13.
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have h13x : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 13 ∣ leastPositive (S n) ∧
        (rowResidues (S n) 13 ⌊(6 / 55 : ℝ) * n⌋₊).card ≤ 2 :=
      (hfib.and hq).mono fun n h => ⟨h.1.1, (by norm_num : 13 ∣ 26).trans h.1.2.1, by
        have := h.2.2.2.1.card
        omega⟩
    rcases U.em fun n => 13 ∣ n with h13 | h13
    · have hle := profile_le_twoClass_of_dvd hP ha ht (by norm_num) (p := 13) (by norm_num)
        ((h13x.and h13).mono fun n h => ⟨h.1.2.1, h.2, h.1.2.2⟩)
      left
      norm_num at hle ⊢
      linarith
    · rcases sparse_or_exists_halfFull U S (6 / 55) 13 with hsparse | ⟨r', hr'⟩
      · have hle := profile_le_of_sparse hP.toIsProfile (s := 6 / 55) (by norm_num) (m := 2)
          (by norm_num : 0 < 13) ((h13x.and hsparse).mono fun n h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
        left
        norm_num at hle ⊢
        linarith
      · exact Or.inr ⟨13, Or.inl rfl, r', (h13x.and (h13.and hr')).mono fun n h =>
          ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩⟩

/-- **Band-nine join.** At the join `6/55`, on targets divisible by `27720`, the profile is at
most `1/110`, or a missing order 13 or 17 dividing the least positive member has a half-full
fiber, or Kneser's quotient of the row of `9` copies has order at least 40 and no missing order
below 30 dividing the least positive member has a half-full fiber. -/
theorem band9_join_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 6 / 55) (hn : ∀ᶠ n : ℕ in U, 27720 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    P (6 / 55) ≤ 1 / 110 ∨
      (∃ p, (p = 13 ∨ p = 17) ∧ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
          2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(6 / 55 : ℝ) * n⌋₊ r).card) ∨
      ((∀ᶠ n : ℕ in U, ∃ d, 40 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
          Support d 9 (rowResidues (S n) d ⌊(6 / 55 : ℝ) * n⌋₊) ∧
          ¬ WordSum (rowResidues (S n) d ⌊(6 / 55 : ℝ) * n⌋₊) 9 (n : ZMod d)) ∧
        ∀ d, 0 < d → d < 30 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
          ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
            ⌊(6 / 55 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) := by
  rcases band9_cases hP ha hn hx with h | h | htop
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  by_cases hhalf : ∃ d < 30, ∃ r : ZMod d, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(6 / 55 : ℝ) * n⌋₊ r).card
  · obtain ⟨d, hd, r, hfib⟩ := hhalf
    rcases band9_shifted_branch hP ha hn hd hfib with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ⟨htop, fun d hd0 hd => ?_⟩)
  have : NeZero d := ⟨hd0.ne'⟩
  rcases U.em fun n => d ∣ leastPositive (S n) ∧ ¬ d ∣ n with hdiv | hdiv
  · rcases sparse_or_exists_halfFull U S (6 / 55) d with hsparse | ⟨r, hr⟩
    · exact hsparse.mono fun n h _ _ => h
    · exact absurd ⟨d, hd, r, (hx.and (hdiv.and hr)).mono fun n h =>
        ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩⟩ hhalf
  · exact hdiv.mono fun n h hdx hdn => absurd ⟨hdx, hdn⟩ h

end Erdos361
