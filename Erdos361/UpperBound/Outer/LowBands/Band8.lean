module

public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band8
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Positivity

/-! # Band eight

The join of band eight is `u = 11/90` with baseline `B_* = 1/90`, on targets divisible by
`2520`. A quotient of order `d < 44` other than 11 and 13 whose row of `8` copies is an
aperiodic support missing the target bounds the profile at the join by `B_*`, through the
kernel caps of the band-eight top supports. A quotient of order `d < 30` with a half-full fiber at
a label `r`, whose row of `6` copies is an aperiodic support missing the target less `2r`, bounds
it through the caps of the shifted supports. -/

@[expose] public section

namespace Erdos361

open Filter Certificates.LowBandsDense

/-- **Band-eight top supports.** At the join `11/90`, on targets divisible by `2520`, a
quotient of order `d < 44` other than 11 and 13, dividing the least positive member, whose row
is a support of arity `8` with sums missing the target, bounds the profile by `1/90`. -/
theorem band8_top_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 11 / 90) (hn : ∀ᶠ n : ℕ in U, 2520 ∣ n)
    {d : ℕ} (hd : d < 44) (hd11 : d ≠ 11) (hd13 : d ≠ 13)
    (hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 8 (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) 8 (n : ZMod d)) :
    P (11 / 90) ≤ 1 / 90 := by
  have hd0 : 0 < d := by
    obtain ⟨n, -, -, hS, -⟩ := hrow.exists
    have := hS.card
    omega
  let : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (by norm_num : (0 : ℝ) ≤ 11 / 90) d
  obtain ⟨n, hn, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile hP hd0 (by norm_num) ha (hrow.mono fun _ h => h.1) hL hA
    (hb.mono fun _ h => h.trans hbn.symm)
  have hsum := sum_le_of_topCap (fun c hcd hcl hgc => band8_topCap ?_) hdn hS hmiss hrows
  · rw [sum_labelMass hP.toIsProfile hL] at hsum
    exact le_of_mul_le_mul_left hsum (by positivity)
  refine ((band8_pairs_iff d (List.mem_range.mpr hd) c
    (List.mem_range.mpr (by have := Nat.le_of_dvd hd0 hcd; omega))).1).mpr
    ⟨hd11, hd13, fun h => hdn (h.trans hn), hcd, hcl, hgc _ (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans hn)⟩

/-- **Band-eight shifted supports.** At the join `11/90`, on targets divisible by `2520`, a
quotient of order `d < 30` other than 11 and 13, dividing the least positive member, with a
half-full fiber at a label `r` of its row, whose row is a support of arity `6` with sums
missing the target less `2r`, bounds the profile by `1/90`. -/
theorem band8_shifted_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 11 / 90) (hn : ∀ᶠ n : ℕ in U, 2520 ∣ n)
    {d : ℕ} (hd : d < 30) (hd11 : d ≠ 11) (hd13 : d ≠ 13) {r : ZMod d}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(11 / 90 : ℝ) * n⌋₊ r).card ∧
      ¬ d ∣ n ∧ Support d 6 (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) ∧
      r ∈ rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊ ∧
      ¬ WordSum (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) 6 ((n : ZMod d) - (r + r))) :
    P (11 / 90) ≤ 1 / 90 := by
  have hd0 : 0 < d := by
    obtain ⟨n, -, -, -, -, hS, -⟩ := hrow.exists
    have := hS.card
    omega
  let : NeZero d := ⟨hd0.ne'⟩
  have ht : (0 : ℝ) ≤ 11 / 90 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht d
  obtain ⟨n, hn, ⟨-, -, -, hdn, hS, hr, hmiss⟩, hAn, hbn⟩ :=
    (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hr hmiss
  have hb' : ∀ᶠ m : ℕ in U, (m : ZMod d) = (n : ZMod d) := hb.mono fun _ h => h.trans hbn.symm
  have hrows := packingRows_of_profile hP hd0 ht ha (hrow.mono fun _ h => h.2.1) hL hA hb'
  have hshift := shiftedRows_of_labelTail hP hd0 ht hL hA hb' (by norm_num)
    (halfFull_labelTail hd0 ht (hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩))
  have hsum := sum_le_of_shiftedCap (fun c hcd hcl hgc => band8_shiftedCap ?_) hdn hS hr hmiss
    hrows hshift
  · rw [sum_labelMass hP.toIsProfile hL] at hsum
    exact le_of_mul_le_mul_left hsum (by positivity)
  have hpairs := band8_pairs_iff d (List.mem_range.mpr (by omega)) c
    (List.mem_range.mpr (by have := Nat.le_of_dvd hd0 hcd; omega))
  exact hpairs.2.mpr ⟨hpairs.1.mpr ⟨hd11, hd13, fun h => hdn (h.trans hn), hcd, hcl,
    hgc _ (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hn)⟩, hd⟩

/-- **Band-eight top cases.** At the join `11/90`, on targets divisible by `2520`, the profile
is at most `1/90`, or Kneser's quotient of the row of `8` copies has order 11 or 13 along the
ultrafilter, or it has order at least 44. -/
theorem band8_top_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 11 / 90) (hn : ∀ᶠ n : ℕ in U, 2520 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    P (11 / 90) ≤ 1 / 90 ∨
      (∃ d, (d = 11 ∨ d = 13) ∧ ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 8 (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) 8 (n : ZMod d)) ∨
      ∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 8 (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) 8 (n : ZMod d) := by
  -- The quotient of each target, when the target is omitted and the least member positive.
  have hex (n : ℕ) : ∃ d, n ∉ S n → 0 < leastPositive (S n) →
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ 0 < d ∧
        Support d 8 (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) 8 (n : ZMod d) := by
    by_cases h : n ∉ S n ∧ 0 < leastPositive (S n)
    · have hbudget : 8 * ⌊(11 / 90 : ℝ) * n⌋₊ < n + leastPositive (S n) := by
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 11 / 90 * n)
        have hlt : ((8 * ⌊(11 / 90 : ℝ) * n⌋₊ : ℕ) : ℝ) < n + leastPositive (S n) := by
          push_cast
          have : (0 : ℝ) < leastPositive (S n) := by exact_mod_cast h.2
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact_mod_cast hlt
      obtain ⟨d, hd⟩ := exists_rowQuotient h.1 (leastPositive_mem h.2) h.2 (by norm_num) hbudget
      exact ⟨d, fun _ _ => hd⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose D hD using hex
  have hq := (hP.omits.and hx).mono fun n h => hD n h.1 h.2
  rcases U.em fun n => 44 ≤ D n with hbig | hsmall
  · refine Or.inr (Or.inr ((hq.and hbig).mono fun n h => ?_))
    obtain ⟨⟨h1, h2, -, h3, h4⟩, hd⟩ := h
    exact ⟨D n, hd, h1, h2, h3, h4⟩
  obtain ⟨d, hd, hconst⟩ := Shared.boundedEventuallyConst U D 43 (hsmall.mono fun n h => by omega)
  have hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 8 (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) 8 (n : ZMod d) :=
    (hq.and hconst).mono fun n h => by
    obtain ⟨⟨h1, h2, -, h3, h4⟩, hdn⟩ := h
    rw [hdn] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  by_cases hex : d = 11 ∨ d = 13
  · exact Or.inr (Or.inl ⟨d, hex, hrow⟩)
  push Not at hex
  exact Or.inl (band8_top_le hP ha hn (by omega) hex.1 hex.2 hrow)

/-- **Band-eight cases.** At the join `11/90`, on targets divisible by `2520`, the profile is at
most `1/90`, or a missing order 11 or 13 dividing the least positive member has a half-full
fiber along the ultrafilter, or Kneser's quotient of the row of `8` copies has order at least
44. -/
theorem band8_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 11 / 90) (hn : ∀ᶠ n : ℕ in U, 2520 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    P (11 / 90) ≤ 1 / 90 ∨
      (∃ d, (d = 11 ∨ d = 13) ∧ ∃ r : ZMod d, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ leastPositive (S n) / d <
          2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(11 / 90 : ℝ) * n⌋₊ r).card) ∨
      ∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 8 (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) 8 (n : ZMod d) := by
  rcases band8_top_cases hP ha hn hx with h | ⟨d, hd, hrow⟩ | h
  · exact Or.inl h
  · have hd0 : 0 < d := by rcases hd with rfl | rfl <;> norm_num
    let : NeZero d := ⟨hd0.ne'⟩
    rcases U.em (fun n => ∀ r : ZMod d,
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(11 / 90 : ℝ) * n⌋₊ r).card ≤
          leastPositive (S n) / d) with hsparse | hdense
    · refine Or.inl ?_
      have hle := profile_le_of_sparse hP.toIsProfile (s := 11 / 90) (by norm_num) (m := 2) hd0
        (((hrow.and hx).and hsparse).mono fun n h => by
          obtain ⟨⟨⟨h1, -, h3, -⟩, h0⟩, h4⟩ := h
          have := h3.card
          exact ⟨h0, h1, by rcases hd with rfl | rfl <;> omega, h4⟩)
      rcases hd with rfl | rfl <;> norm_num at hle ⊢ <;> linarith
    · refine Or.inr (Or.inl ⟨d, hd, ?_⟩)
      have hex (n : ℕ) : ∃ r : ZMod d, (¬ ∀ r : ZMod d,
          2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(11 / 90 : ℝ) * n⌋₊ r).card ≤
            leastPositive (S n) / d) → leastPositive (S n) / d <
              2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(11 / 90 : ℝ) * n⌋₊ r).card := by
        by_cases h : ∀ r : ZMod d,
            2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(11 / 90 : ℝ) * n⌋₊ r).card ≤
              leastPositive (S n) / d
        · exact ⟨0, fun h' => absurd h h'⟩
        · push Not at h
          obtain ⟨r, hr⟩ := h
          exact ⟨r, fun _ => hr⟩
      choose R hR using hex
      obtain ⟨r, hr⟩ := Shared.exists_eventually_eq_of_finite U R
      refine ⟨r, ((hrow.and hx).and (hdense.and hr)).mono fun n h => ?_⟩
      obtain ⟨⟨⟨h1, h2, -, -⟩, h0⟩, h3, h4⟩ := h
      exact ⟨h0, h1, h2, h4 ▸ hR n h3⟩
  · exact Or.inr (Or.inr h)

end Erdos361
