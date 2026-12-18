module

public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.Certificates.LowBandsDense.Band7
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Outer.Bands.CandidateRamps
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Exceptional fibers of band seven

At band seven the exceptional orders are 9, 11 and 13, and the arity of the shifted sums is
five, since `7t ≤ 1` for `t ≤ 1/7`. At a cutoff `t ≤ 1/7` a half-full fiber leaves at most two
labels at 11 and three at 13. Three labels at 13 are capped by `1/78` through the kernel check
of that level at the cutoff `1/7`, which bounds every smaller cutoff (`band7_exceptional`). Both
are below the ramp of the prime on the band (`band7_exceptional_le`).

At 9 the targets are divisible by 3. The aperiodic quotient of the shifted sums has order 3 or
9, and 3 divides the target, so it is 9 and the row has at most two labels
(`band7_nine_card_le`). With labels `0, c` and a target 3 or 6, the label `c` is sparse and a
dense zero label meets the target in `m = 1, 2, 3` or `6` copies of `c`, so the masses are at
most `t` when `t ≤ 1/6` (`sum_le_twoLabels_nine`), and the profile is at most `s/9` on the band
(`band7_nine_le`). -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates.LowBandsDense

section Profile

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- **Band-seven exceptional fiber at 11 or 13.** At a cutoff `t ≤ 1/7` above the scale, a
half-full fiber at a label modulo `p = 11` or `13`, where `p` divides the least positive members
and misses the targets, leaves at most two labels in the row modulo `p` through `t n`, unless
the profile at `t` is at most `1/78`. -/
theorem band7_exceptional (hP : StandingProfile U S P a) (hat : a ≤ t) (ht : 0 ≤ t)
    (ht' : t ≤ 1 / 7) {p : ℕ} (hp : p = 11 ∨ p = 13) {r : ZMod p}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p < 2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card) :
    P t ≤ 1 / 78 ∨ ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊t * n⌋₊).card ≤ 2 := by
  classical
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hfib' : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p < 2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card :=
    hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hkt : ((5 : ℕ) + 2 : ℝ) * t ≤ 1 := by
    push_cast
    linarith
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) p ⌊t * n⌋₊
  by_cases htwo : A.card ≤ 2
  · exact Or.inr (hA.mono fun n hn => hn ▸ htwo)
  left
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht p
  obtain ⟨n, ⟨-, -, hpn, hcard⟩, hmiss, hcardA, hAn, hbn⟩ :=
    (hfib.and ((eventually_not_wordSum_of_halfFull hP ht hp0 hkt hfib').and
      ((eventually_card_le_of_halfFull hP ht (by norm_num) hkt hfib').and (hA.and hb)))).exists
  rw [hAn] at hmiss hcardA
  -- Three labels occur only at order 13.
  obtain rfl : p = 13 := by
    rcases hp with rfl | rfl
    · omega
    · rfl
  have h0 : (0 : ZMod 13) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  have hS : Support 13 5 A := ⟨h0, hcardA, aperiodic_of_not_wordSum_prime hmiss⟩
  -- The fiber at `r` is nonempty, so `r` is a label.
  have hrA : r ∈ A :=
    hAn ▸ mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by omega)
  have hb' : ∀ᶠ m : ℕ in U, (m : ZMod 13) = (n : ZMod 13) := hb.mono fun _ h => h.trans hbn.symm
  have hrows := (packingRows_of_profile hP hp0 ht hat (hfib.mono fun _ h => h.2.1) hL hA
    hb').mono h0 ht'
  have hshift := (shiftedRows_of_labelTail hP hp0 ht hL hA hb' (by linarith)
    (halfFull_labelTail hp0 ht hfib')).mono ht' (by linarith : 2 * t ≤ 2 * (1 / 7))
  have hsum := sum_le_of_shiftedLevelCap (fun c hcd hcl _ => by
      obtain rfl : c = 1 := ((Fact.out : (13).Prime).eq_one_or_self_of_dvd c hcd).resolve_right
        (by omega)
      exact band7_tripleCap) hpn hS (by omega) hrA hmiss hrows hshift
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  push_cast at hsum
  linarith

/-- **Band-seven exceptional branch at 11 or 13.** A half-full fiber at the join `5/36` modulo
a missing `p = 11` or `13` dividing the least positive members bounds the profile at every
cutoff `1/8 ≤ s ≤ 1/7` above the scale by the ramp of `p`. Three labels at 13 give at most
`1/78`, which is at most the first two terms of the ramp from `1/8` on. -/
theorem band7_exceptional_le (hP : StandingProfile U S P a) {s : ℝ} (has : a ≤ s)
    (hs : 1 / 8 ≤ s) (hs' : s ≤ 1 / 7) {p : ℕ} (hp : p = 11 ∨ p = 13) {r : ZMod p}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(5 / 36 : ℝ) * n⌋₊ r).card) :
    P s ≤ primeRampScore p s := by
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
  have hp3 : 3 ≤ p := by omega
  have hramp : 1 / ((p : ℝ) - 1) ≤ s := by
    rcases hp with rfl | rfl <;> norm_num <;> linarith
  -- The first two terms of the ramp are at least `1/78` on the band.
  have hfloor : 1 / 78 ≤ primeRampScore p s := by
    refine le_trans ?_ (two_terms_le_primeRampScore (d := p) (by omega) (by linarith))
    rw [Nat.cast_sub (by omega), Nat.cast_one, max_eq_right (by linarith),
      le_div_iff₀ (by positivity)]
    rcases hp with rfl | rfl <;> norm_num <;> linarith
  have hcases : P s ≤ 1 / 78 ∨ ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊s * n⌋₊).card ≤ 2 := by
    rcases le_total s (5 / 36) with hsu | hsu
    · rcases band7_exceptional hP (has.trans hsu) (by norm_num) (by norm_num) hp hfib with h | h
      · exact Or.inl ((profile_monotone hP.toIsProfile hsu).trans h)
      · exact Or.inr (eventually_card_le_two_mono hsu h)
    · exact band7_exceptional hP has (by linarith) hs' hp (eventually_halfFull_mono hsu hfib)
  rcases hcases with h | h
  · exact h.trans hfloor
  · exact profile_le_primeRampScore hP has hp3 hramp
      ((hfib.and h).mono fun n h => ⟨h.1.2.1, h.1.2.2.1, h.2⟩)

/-- **Labels of a half-full fiber at 9.** At a cutoff `t ≤ 1/7`, on targets divisible by 3, a
half-full fiber at a label modulo 9 dividing the least positive members leaves at most two
labels in the row modulo 9 through `t n`. The sums of five labels miss the target less twice
the label, and their aperiodic quotient has order 3 or 9; order 3 divides the target, so the
quotient is 9 itself. -/
theorem band7_nine_card_le (hP : StandingProfile U S P a) (ht : 0 ≤ t) (ht' : t ≤ 1 / 7)
    (hn : ∀ᶠ n : ℕ in U, 3 ∣ n) {r : ZMod 9}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 9 ∣ leastPositive (S n) ∧
      leastPositive (S n) / 9 < 2 * (windowFiber (S n) (leastPositive (S n)) 9 ⌊t * n⌋₊ r).card) :
    ∀ᶠ n : ℕ in U, (rowResidues (S n) 9 ⌊t * n⌋₊).card ≤ 2 := by
  have hkt : ((5 : ℕ) + 2 : ℝ) * t ≤ 1 := by
    push_cast
    linarith
  filter_upwards [eventually_not_wordSum_of_halfFull hP ht (by norm_num) hkt hfib, hfib, hn]
    with n hmiss hfn h3
  obtain ⟨-, -, hcard⟩ := hfn
  have hr : r ∈ rowResidues (S n) 9 ⌊t * n⌋₊ :=
    mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
      have := (Nat.zero_le _).trans_lt hcard
      omega)
  obtain ⟨e, he9, he0, hS, hW⟩ :=
    exists_supportQuotient (by norm_num) (zero_mem_rowResidues _ _ _) hmiss
  rw [image_cast_rowResidues he9] at hS hW
  rw [ZMod.cast_sub he9, ZMod.cast_add he9, ZMod.cast_natCast he9] at hW
  have hcardS := hS.card
  have he : e = 3 ∨ e = 9 := by
    have := Nat.le_of_dvd (by norm_num) he9
    interval_cases e <;> omega
  rcases he with rfl | rfl
  · -- Order 3 divides the target, so the shifted sums would hit it.
    exfalso
    have hr' : (ZMod.cast r : ZMod 3) ∈ rowResidues (S n) 3 ⌊t * n⌋₊ := by
      rw [← image_cast_rowResidues he9]
      exact Finset.mem_image_of_mem _ hr
    exact hW (wordSum_sub_two_of_dvd (by norm_num) (by norm_num) hr' h3)
  · omega

/-- **Band-seven exceptional branch at 9.** On targets divisible by 3, a half-full fiber at the
join `5/36` modulo a missing 9 dividing the least positive members bounds the profile at every
cutoff `1/8 ≤ s ≤ 1/7` above the scale by `s/9`. Below the join the row at `s` is inside the
row at the join; above it the fiber stays half full. -/
theorem band7_nine_le (hP : StandingProfile U S P a) {s : ℝ} (has : a ≤ s) (hs : 1 / 8 ≤ s)
    (hs' : s ≤ 1 / 7) (hn : ∀ᶠ n : ℕ in U, 3 ∣ n) {r : ZMod 9}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 9 ∣ leastPositive (S n) ∧ ¬ 9 ∣ n ∧
      leastPositive (S n) / 9 <
        2 * (windowFiber (S n) (leastPositive (S n)) 9 ⌊(5 / 36 : ℝ) * n⌋₊ r).card) :
    P s ≤ s / 9 := by
  classical
  have hs0 : 0 ≤ s := by linarith
  have htwo : ∀ᶠ n : ℕ in U, (rowResidues (S n) 9 ⌊s * n⌋₊).card ≤ 2 := by
    rcases le_total s (5 / 36) with hsu | hsu
    · exact eventually_card_le_two_mono hsu (band7_nine_card_le hP (by norm_num) (by norm_num) hn
        (hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩))
    · exact band7_nine_card_le hP hs0 hs' hn
        ((eventually_halfFull_mono hsu hfib).mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 9 ⌊s * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 9
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs0 9
  obtain ⟨n, ⟨-, -, hn9, -⟩, hn3, hcard, hAn, hbn⟩ :=
    (hfib.and (hn.and (htwo.and (hA.and hb)))).exists
  have h0 : (0 : ZMod 9) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  rw [hAn] at hcard
  obtain ⟨c, hc, hc0⟩ : ∃ c : ZMod 9, A ⊆ {0, c} ∧ c ≠ 0 := by
    by_cases hex : ∃ c ∈ A, c ≠ 0
    · obtain ⟨c, hcA, hc0⟩ := hex
      have heq : ({0, c} : Finset (ZMod 9)) = A := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hcA))
        (by rw [Finset.card_pair (Ne.symm hc0)]; exact hcard)
      exact ⟨c, heq.ge, hc0⟩
    · push Not at hex
      exact ⟨1, fun c hc => by simp [hex c hc], by decide⟩
  -- The target is 3 or 6 modulo 9.
  have hb36 : b = 3 ∨ b = 6 := by
    rw [← hbn, ← ZMod.natCast_mod]
    have : n % 9 = 3 ∨ n % 9 = 6 := by omega
    rcases this with h | h <;> rw [h] <;> simp
  have hrows := packingRows_of_profile hP (by norm_num) hs0 has (hfib.mono fun _ h => h.2.1) hL
    hA hb
  have := sum_le_twoLabels_nine hrows hc hc0 hb36 (by linarith)
  rw [sum_labelMass hP.toIsProfile hL] at this
  push_cast at this
  rw [le_div_iff₀ (by norm_num)]
  linarith

end Profile

end Erdos361
