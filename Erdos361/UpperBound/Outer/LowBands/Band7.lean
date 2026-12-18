module

public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band7
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Outer.LowBands.Strips
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Positivity

/-! # Band seven

The join of band seven is `u = 5/36` with baseline `B_* = 1/72`, on targets divisible by
`840`. A quotient of order `d < 44` other than 9, 11 and 13 whose row of `7` copies is an
aperiodic support missing the target bounds the profile at the join by `B_*`, through the
kernel caps of the band-seven top supports. A quotient of order `d < 32` with a half-full fiber
at a label `r`, whose row of `5` copies is an aperiodic support missing the target less `2r`,
bounds it through the caps of the shifted supports.

At the orders 9, 11 and 13 the row has at most two labels, or three at 13, and a nonzero label
or its double has its double outside the row. Without a half-full fiber the half strips then
bound the profile by `3u/(4d)`, or `5u/52` at 13 (`band7_sparse_le`). So the profile at the join
is at most `B_*`, or an order 9, 11 or 13 has a half-full fiber, or the top quotient has order
at least 44 (`band7_cases`). -/

@[expose] public section

namespace Erdos361

open Filter Certificates.LowBandsDense

/-- **Band-seven top supports.** At the join `5/36`, on targets divisible by `840`, a
quotient of order `d < 44` other than 9, 11 and 13, dividing the least positive member, whose
row is a support of arity `7` with sums missing the target, bounds the profile by `1/72`. -/
theorem band7_top_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 36) (hn : ∀ᶠ n : ℕ in U, 840 ∣ n)
    {d : ℕ} (hd : d < 44) (hd9 : d ≠ 9) (hd11 : d ≠ 11) (hd13 : d ≠ 13)
    (hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) 7 (n : ZMod d)) :
    P (5 / 36) ≤ 1 / 72 := by
  have hd0 : 0 < d := by
    obtain ⟨n, -, -, hS, -⟩ := hrow.exists
    have := hS.card
    omega
  let : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (by norm_num : (0 : ℝ) ≤ 5 / 36) d
  obtain ⟨n, hn, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile hP hd0 (by norm_num) ha (hrow.mono fun _ h => h.1) hL hA
    (hb.mono fun _ h => h.trans hbn.symm)
  have hsum := sum_le_of_topCap (fun c hcd hcl hgc => band7_topCap ?_) hdn hS hmiss hrows
  · rw [sum_labelMass hP.toIsProfile hL] at hsum
    exact le_of_mul_le_mul_left hsum (by positivity)
  refine ((band7_pairs_iff d (List.mem_range.mpr hd) c
    (List.mem_range.mpr (by have := Nat.le_of_dvd hd0 hcd; omega))).1).mpr
    ⟨hd9, hd11, hd13, fun h => hdn (h.trans hn), hcd, hcl, hgc _ (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans hn)⟩

/-- **Band-seven shifted supports.** At the join `5/36`, on targets divisible by `840`, a
quotient of order `d < 32` other than 9, 11 and 13, dividing the least positive member, with a
half-full fiber at a label `r` of its row, whose row is a support of arity `5` with sums
missing the target less `2r`, bounds the profile by `1/72`. -/
theorem band7_shifted_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 36) (hn : ∀ᶠ n : ℕ in U, 840 ∣ n)
    {d : ℕ} (hd : d < 32) (hd9 : d ≠ 9) (hd11 : d ≠ 11) (hd13 : d ≠ 13) {r : ZMod d}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(5 / 36 : ℝ) * n⌋₊ r).card ∧
      ¬ d ∣ n ∧ Support d 5 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) ∧
      r ∈ rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊ ∧
      ¬ WordSum (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) 5 ((n : ZMod d) - (r + r))) :
    P (5 / 36) ≤ 1 / 72 := by
  have hd0 : 0 < d := by
    obtain ⟨n, -, -, -, -, hS, -⟩ := hrow.exists
    have := hS.card
    omega
  let : NeZero d := ⟨hd0.ne'⟩
  have ht : (0 : ℝ) ≤ 5 / 36 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht d
  obtain ⟨n, hn, ⟨-, -, -, hdn, hS, hr, hmiss⟩, hAn, hbn⟩ :=
    (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hr hmiss
  have hb' : ∀ᶠ m : ℕ in U, (m : ZMod d) = (n : ZMod d) := hb.mono fun _ h => h.trans hbn.symm
  have hrows := packingRows_of_profile hP hd0 ht ha (hrow.mono fun _ h => h.2.1) hL hA hb'
  have hshift := shiftedRows_of_labelTail hP hd0 ht hL hA hb' (by norm_num)
    (halfFull_labelTail hd0 ht (hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩))
  have hsum := sum_le_of_shiftedCap (fun c hcd hcl hgc => band7_shiftedCap ?_) hdn hS hr hmiss
    hrows hshift
  · rw [sum_labelMass hP.toIsProfile hL] at hsum
    exact le_of_mul_le_mul_left hsum (by positivity)
  have hpairs := band7_pairs_iff d (List.mem_range.mpr (by omega)) c
    (List.mem_range.mpr (by have := Nat.le_of_dvd hd0 hcd; omega))
  exact hpairs.2.mpr ⟨hpairs.1.mpr ⟨hd9, hd11, hd13, fun h => hdn (h.trans hn), hcd, hcl,
    hgc _ (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hn)⟩, hd⟩

/-- **Sparse rows at 9, 11 and 13.** At the join `5/36`, if `d = 9, 11` or `13` divides the least
positive members, the row modulo `d` has at most `m` labels, with `m ≤ 2`, or `m = 3` at 13, and
no fiber is more than half full, the profile is at most `1/72`. A nonzero label, or its double,
has its double outside the row, so the half strips give at most `3u/(4d)`, or `5u/52` at 13. -/
theorem band7_sparse_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) {d m : ℕ} (hd : d = 9 ∨ d = 11 ∨ d = 13)
    (hm : m ≤ 2 ∨ (d = 13 ∧ m = 3))
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊).card ≤ m ∧
      ∀ r, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(5 / 36 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / d) :
    P (5 / 36) ≤ 1 / 72 := by
  classical
  have hd9 : 9 ≤ d := by rcases hd with rfl | rfl | rfl <;> norm_num
  let : NeZero d := ⟨by omega⟩
  have hdR : (9 : ℝ) ≤ d := by exact_mod_cast hd9
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊
  obtain ⟨n, ⟨-, -, hcard, -⟩, hAn⟩ := (hrow.and hA).exists
  rw [hAn] at hcard
  have h0 : (0 : ZMod d) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  -- The half strips with `Z` the labels whose doubles are outside the row.
  have hstrip (Z : Finset (ZMod d)) (hZ : ∀ c ∈ Z, c ∈ A ∧ c + c ∉ A)
      (hZA : 2 * Z.card ≤ A.card) :=
    profile_le_of_halfStrips hP.toIsProfile (by norm_num) hZ hZA
      ((hrow.and hA).mono fun n h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2.2⟩)
  by_cases hex : ∃ c ∈ A, c ≠ 0
  swap
  · -- Only the zero label: at most `u/(2d)`.
    push Not at hex
    have hA1 : A.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by rw [hex x hx, hex y hy]
    refine (hstrip ∅ (by simp) (by simp)).trans ?_
    have : ((2 * A.card - (∅ : Finset (ZMod d)).card : ℕ) : ℝ) ≤ 2 := by
      have : 2 * A.card - (∅ : Finset (ZMod d)).card ≤ 2 := by simp; omega
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨c, hcA, hc0⟩ := hex
  have hA2 : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨0, h0, c, hcA, hc0.symm⟩
  -- The bound with one label of absent double.
  have hone (c' : ZMod d) (hc' : c' ∈ A ∧ c' + c' ∉ A) (hK : ((2 * A.card - 1 : ℕ) : ℝ) *
      (5 / 36) / (4 * d) ≤ 1 / 72) : P (5 / 36) ≤ 1 / 72 :=
    (hstrip {c'} (by simpa using hc') (by simpa using hA2)).trans (by simpa using hK)
  by_cases hcc : c + c ∈ A
  swap
  · refine hone c ⟨hcA, hcc⟩ ?_
    -- At most `3u/(4d)` with two labels, `5u/52` with three at 13.
    rcases hm with hm | ⟨rfl, rfl⟩
    · have : ((2 * A.card - 1 : ℕ) : ℝ) ≤ 3 := by
        have : 2 * A.card - 1 ≤ 3 := by omega
        exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · have : ((2 * A.card - 1 : ℕ) : ℝ) ≤ 5 := by
        have : 2 * A.card - 1 ≤ 5 := by omega
        exact_mod_cast this
      norm_num
      linarith
  -- The double `c + c` is a label: three labels at 13, and the double of `c + c` is outside.
  have h3 : ({0, c, c + c} : Finset (ZMod d)).card = 3 := by
    rcases hd with rfl | rfl | rfl
    · exact (by decide : ∀ c : ZMod 9, c ≠ 0 → ({0, c, c + c} : Finset (ZMod 9)).card = 3) c hc0
    · exact (by decide : ∀ c : ZMod 11, c ≠ 0 → ({0, c, c + c} : Finset (ZMod 11)).card = 3) c
        hc0
    · exact (by decide : ∀ c : ZMod 13, c ≠ 0 → ({0, c, c + c} : Finset (ZMod 13)).card = 3) c
        hc0
  have hA3 : 3 ≤ A.card := h3 ▸ Finset.card_le_card (by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption)
  obtain ⟨rfl, rfl⟩ : d = 13 ∧ m = 3 := by
    rcases hm with hm | hm
    · omega
    · exact hm
  have h4 : (c + c) + (c + c) ∉ A := by
    intro h4
    have hc4 : ({0, c, c + c, (c + c) + (c + c)} : Finset (ZMod 13)).card = 4 :=
      (by decide : ∀ c : ZMod 13, c ≠ 0 →
        ({0, c, c + c, (c + c) + (c + c)} : Finset (ZMod 13)).card = 4) c hc0
    have := hc4 ▸ Finset.card_le_card (s := {0, c, c + c, (c + c) + (c + c)}) (t := A) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption)
    omega
  refine hone (c + c) ⟨hcc, h4⟩ ?_
  have : ((2 * A.card - 1 : ℕ) : ℝ) ≤ 5 := by
    have : 2 * A.card - 1 ≤ 5 := by omega
    exact_mod_cast this
  norm_num
  linarith

/-- **Band-seven top cases.** At the join `5/36`, on targets divisible by `840`, the profile is
at most `1/72`, or Kneser's quotient of the row of `7` copies has order 9, 11 or 13 along the
ultrafilter, or it has order at least 44. -/
theorem band7_top_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 36) (hn : ∀ᶠ n : ℕ in U, 840 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    P (5 / 36) ≤ 1 / 72 ∨
      (∃ d, (d = 9 ∨ d = 11 ∨ d = 13) ∧ ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) 7 (n : ZMod d)) ∨
      ∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) 7 (n : ZMod d) := by
  -- The quotient of each target, when the target is omitted and the least member positive.
  have hex (n : ℕ) : ∃ d, n ∉ S n → 0 < leastPositive (S n) →
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ 0 < d ∧
        Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) 7 (n : ZMod d) := by
    by_cases h : n ∉ S n ∧ 0 < leastPositive (S n)
    · have hbudget : 7 * ⌊(5 / 36 : ℝ) * n⌋₊ < n + leastPositive (S n) := by
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 5 / 36 * n)
        have hlt : ((7 * ⌊(5 / 36 : ℝ) * n⌋₊ : ℕ) : ℝ) < n + leastPositive (S n) := by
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
      Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) 7 (n : ZMod d) :=
    (hq.and hconst).mono fun n h => by
    obtain ⟨⟨h1, h2, -, h3, h4⟩, hdn⟩ := h
    rw [hdn] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  by_cases hex : d = 9 ∨ d = 11 ∨ d = 13
  · exact Or.inr (Or.inl ⟨d, hex, hrow⟩)
  push Not at hex
  exact Or.inl (band7_top_le hP ha hn (by omega) hex.1 hex.2.1 hex.2.2 hrow)

/-- **Band-seven cases.** At the join `5/36`, on targets divisible by `840`, the profile is at
most `1/72`, or a missing order 9, 11 or 13 dividing the least positive member has a half-full
fiber along the ultrafilter, or Kneser's quotient of the row of `7` copies has order at least
44. -/
theorem band7_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 36) (hn : ∀ᶠ n : ℕ in U, 840 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    P (5 / 36) ≤ 1 / 72 ∨
      (∃ d, (d = 9 ∨ d = 11 ∨ d = 13) ∧ ∃ r : ZMod d, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ leastPositive (S n) / d <
          2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(5 / 36 : ℝ) * n⌋₊ r).card) ∨
      ∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) 7 (n : ZMod d) := by
  rcases band7_top_cases hP ha hn hx with h | ⟨d, hd, hrow⟩ | h
  · exact Or.inl h
  · have hd0 : 0 < d := by rcases hd with rfl | rfl | rfl <;> norm_num
    let : NeZero d := ⟨hd0.ne'⟩
    rcases sparse_or_exists_halfFull U S (5 / 36) d with hsparse | ⟨r, hr⟩
    · -- Seven copies leave at most two labels modulo 9, 11 or 13.
      refine Or.inl (band7_sparse_le hP hd (m := 2) (Or.inl le_rfl)
        (((hrow.and hx).and hsparse).mono fun n h => ?_))
      obtain ⟨⟨⟨h1, -, h3, -⟩, h0⟩, h4⟩ := h
      have := h3.card
      exact ⟨h0, h1, by rcases hd with rfl | rfl | rfl <;> omega, h4⟩
    · exact Or.inr (Or.inl ⟨d, hd, r, ((hrow.and hx).and hr).mono fun n h =>
        ⟨h.1.2, h.1.1.1, h.1.1.2.1, h.2⟩⟩)
  · exact Or.inr (Or.inr h)

end Erdos361
