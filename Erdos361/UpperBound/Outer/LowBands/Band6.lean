module

public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band6
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Outer.LowBands.Strips
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Positivity

/-! # Band six

The join of band six is `u = 9/56` with baseline `B_* = 1/56`, on targets divisible by `420`. A
quotient of order `d < 44` other than 8, 11 and 13 whose row of `6` copies is an aperiodic
support missing the target bounds the profile at the join by `B_*`, through the kernel caps of
the band-six top supports. A quotient of order `d < 32` with a half-full fiber at a label `r`,
whose row of `4` copies is an aperiodic support missing the target less `2r`, bounds it through
the caps of the shifted supports.

At the orders 8, 11 and 13 the row of `6` copies has at most two labels, and the nonzero label
has its double outside the row: at 8 a label of order two would make the sums periodic. Without
a half-full fiber the half strips then bound the profile by `3u/(4d)` (`band6_sparse_le`). So the
profile at the join is at most `B_*`, or an order 8, 11 or 13 has a half-full fiber, or the top
quotient has order at least 44 (`band6_cases`). -/

@[expose] public section

namespace Erdos361

open Filter Certificates.LowBandsDense

/-- **Band-six top supports.** At the join `9/56`, on targets divisible by `420`, a quotient of
order `d < 44` other than 8, 11 and 13, dividing the least positive member, whose row is a
support of arity `6` with sums missing the target, bounds the profile by `1/56`. -/
theorem band6_top_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 9 / 56) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    {d : ℕ} (hd : d < 44) (hd8 : d ≠ 8) (hd11 : d ≠ 11) (hd13 : d ≠ 13)
    (hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d)) :
    P (9 / 56) ≤ 1 / 56 := by
  have hd0 : 0 < d := by
    obtain ⟨n, -, -, hS, -⟩ := hrow.exists
    have := hS.card
    omega
  let : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (by norm_num : (0 : ℝ) ≤ 9 / 56) d
  obtain ⟨n, hn, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile hP hd0 (by norm_num) ha (hrow.mono fun _ h => h.1) hL hA
    (hb.mono fun _ h => h.trans hbn.symm)
  have hsum := sum_le_of_topCap (fun c hcd hcl hgc => band6_topCap ?_) hdn hS hmiss hrows
  · rw [sum_labelMass hP.toIsProfile hL] at hsum
    exact le_of_mul_le_mul_left hsum (by positivity)
  refine ((band6_pairs_iff d (List.mem_range.mpr hd) c
    (List.mem_range.mpr (by have := Nat.le_of_dvd hd0 hcd; omega))).1).mpr
    ⟨hd8, hd11, hd13, fun h => hdn (h.trans hn), hcd, hcl, hgc _ (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans hn)⟩

/-- **Band-six shifted supports.** At the join `9/56`, on targets divisible by `420`, a quotient
of order `d < 32` other than 8, 11 and 13, dividing the least positive member, with a half-full
fiber at a label `r` of its row, whose row is a support of arity `4` with sums missing the target
less `2r`, bounds the profile by `1/56`. -/
theorem band6_shifted_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 9 / 56) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    {d : ℕ} (hd : d < 32) (hd8 : d ≠ 8) (hd11 : d ≠ 11) (hd13 : d ≠ 13) {r : ZMod d}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(9 / 56 : ℝ) * n⌋₊ r).card ∧
      ¬ d ∣ n ∧ Support d 4 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
      r ∈ rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊ ∧
      ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 4 ((n : ZMod d) - (r + r))) :
    P (9 / 56) ≤ 1 / 56 := by
  have hd0 : 0 < d := by
    obtain ⟨n, -, -, -, -, hS, -⟩ := hrow.exists
    have := hS.card
    omega
  let : NeZero d := ⟨hd0.ne'⟩
  have ht : (0 : ℝ) ≤ 9 / 56 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht d
  obtain ⟨n, hn, ⟨-, -, -, hdn, hS, hr, hmiss⟩, hAn, hbn⟩ :=
    (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hr hmiss
  have hb' : ∀ᶠ m : ℕ in U, (m : ZMod d) = (n : ZMod d) := hb.mono fun _ h => h.trans hbn.symm
  have hrows := packingRows_of_profile hP hd0 ht ha (hrow.mono fun _ h => h.2.1) hL hA hb'
  have hshift := shiftedRows_of_labelTail hP hd0 ht hL hA hb' (by norm_num)
    (halfFull_labelTail hd0 ht (hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩))
  have hsum := sum_le_of_shiftedCap (fun c hcd hcl hgc => band6_shiftedCap ?_) hdn hS hr hmiss
    hrows hshift
  · rw [sum_labelMass hP.toIsProfile hL] at hsum
    exact le_of_mul_le_mul_left hsum (by positivity)
  have hpairs := band6_pairs_iff d (List.mem_range.mpr (by omega)) c
    (List.mem_range.mpr (by have := Nat.le_of_dvd hd0 hcd; omega))
  exact hpairs.2.mpr ⟨hpairs.1.mpr ⟨hd8, hd11, hd13, fun h => hdn (h.trans hn), hcd, hcl,
    hgc _ (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hn)⟩, hd⟩

/-- **No label of order two in two labels.** A support of at most two labels with a nonzero label
`c` has `c + c ≠ 0`: otherwise its sums would lie in the subgroup `{0, c}`, which `c`
translates into itself. -/
theorem eq_zero_of_add_self_of_support {d k : ℕ} [NeZero d] {A : Finset (ZMod d)} (hk : 1 ≤ k)
    (hA : Support d k A) (h2 : A.card ≤ 2) {c : ZMod d} (hc : c ∈ A) (hcc : c + c = 0) :
    c = 0 := by
  classical
  by_contra hc0
  have hpair : A = {0, c} := (Finset.eq_of_subset_of_card_le (Finset.insert_subset hA.zero_mem
    (Finset.singleton_subset_iff.mpr hc)) (by rw [Finset.card_pair (Ne.symm hc0)]; omega)).symm
  -- Every sum of labels is `0` or `c`.
  have hsum (w : List (ZMod d)) (hw : ∀ r ∈ w, r ∈ A) : w.sum = 0 ∨ w.sum = c := by
    induction w with
    | nil => exact Or.inl List.sum_nil
    | cons r w ih =>
      have hr := hw r List.mem_cons_self
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hr
      rw [List.sum_cons]
      rcases ih fun y hy => hw y (List.mem_cons_of_mem _ hy) with h | h <;>
        rcases hr with rfl | rfl <;> simp [h, hcc]
  refine hc0 (hA.aperiodic c fun y ⟨w, hwk, hwA, hwy⟩ => ?_)
  rcases hsum w hwA with h | h
  · exact ⟨[c], by simpa using hk, by simpa using hc, by rw [← hwy, h]; simp⟩
  · exact ⟨[], by simp, by simp, by rw [← hwy, h, hcc]; simp⟩

/-- **Sparse rows of two labels.** At the join `9/56`, if an order `d ≥ 8` divides the least
positive members, the row modulo `d` has at most two labels, none of order two, and no fiber is
more than half full, the profile is at most `1/56`. The nonzero label has its double outside the
row, so the half strips give at most `3u/(4d)`. -/
theorem band6_sparse_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) {d : ℕ} (hd8 : 8 ≤ d)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊).card ≤ 2 ∧
      (∀ c ∈ rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊, c + c = 0 → c = 0) ∧
      ∀ r, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(9 / 56 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / d) :
    P (9 / 56) ≤ 1 / 56 := by
  classical
  let : NeZero d := ⟨by omega⟩
  have hdR : (8 : ℝ) ≤ d := by exact_mod_cast hd8
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊
  obtain ⟨n, ⟨-, -, hcard, hdouble, -⟩, hAn⟩ := (hrow.and hA).exists
  rw [hAn] at hcard hdouble
  have h0 : (0 : ZMod d) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  -- The half strips with `Z` the labels whose doubles are outside the row.
  have hstrip (Z : Finset (ZMod d)) (hZ : ∀ c ∈ Z, c ∈ A ∧ c + c ∉ A)
      (hZA : 2 * Z.card ≤ A.card) :=
    profile_le_of_halfStrips hP.toIsProfile (by norm_num) hZ hZA
      ((hrow.and hA).mono fun n h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2.2.2⟩)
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
  -- The labels are `0` and `c`, and the double of `c` is neither.
  have hpair : A = {0, c} := (Finset.eq_of_subset_of_card_le (Finset.insert_subset h0
    (Finset.singleton_subset_iff.mpr hcA)) (by rw [Finset.card_pair (Ne.symm hc0)]; omega)).symm
  have hcc : c + c ∉ A := by
    rw [hpair, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hc0 (hdouble c hcA h)
    · exact hc0 (by simpa using h)
  refine (hstrip {c} (by simpa using ⟨hcA, hcc⟩) (by simpa using hA2)).trans ?_
  have : ((2 * A.card - ({c} : Finset (ZMod d)).card : ℕ) : ℝ) ≤ 3 := by
    have : 2 * A.card - ({c} : Finset (ZMod d)).card ≤ 3 := by simp; omega
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Band-six top cases.** At the join `9/56`, on targets divisible by `420`, the profile is at
most `1/56`, or Kneser's quotient of the row of `6` copies has order 8, 11 or 13 along the
ultrafilter, or it has order at least 44. -/
theorem band6_top_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 9 / 56) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    P (9 / 56) ≤ 1 / 56 ∨
      (∃ d, (d = 8 ∨ d = 11 ∨ d = 13) ∧ ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d)) ∨
      ∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d) := by
  -- The quotient of each target, when the target is omitted and the least member positive.
  have hex (n : ℕ) : ∃ d, n ∉ S n → 0 < leastPositive (S n) →
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ 0 < d ∧
        Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d) := by
    by_cases h : n ∉ S n ∧ 0 < leastPositive (S n)
    · have hbudget : 6 * ⌊(9 / 56 : ℝ) * n⌋₊ < n + leastPositive (S n) := by
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 9 / 56 * n)
        have hlt : ((6 * ⌊(9 / 56 : ℝ) * n⌋₊ : ℕ) : ℝ) < n + leastPositive (S n) := by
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
      Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d) :=
    (hq.and hconst).mono fun n h => by
    obtain ⟨⟨h1, h2, -, h3, h4⟩, hdn⟩ := h
    rw [hdn] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  by_cases hex : d = 8 ∨ d = 11 ∨ d = 13
  · exact Or.inr (Or.inl ⟨d, hex, hrow⟩)
  push Not at hex
  exact Or.inl (band6_top_le hP ha hn (by omega) hex.1 hex.2.1 hex.2.2 hrow)

/-- **Band-six cases.** At the join `9/56`, on targets divisible by `420`, the profile is at
most `1/56`, or a missing order 8, 11 or 13 dividing the least positive member has a half-full
fiber along the ultrafilter, or Kneser's quotient of the row of `6` copies has order at least
44. -/
theorem band6_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 9 / 56) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    P (9 / 56) ≤ 1 / 56 ∨
      (∃ d, (d = 8 ∨ d = 11 ∨ d = 13) ∧ ∃ r : ZMod d, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ leastPositive (S n) / d <
          2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(9 / 56 : ℝ) * n⌋₊ r).card) ∨
      ∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d) := by
  rcases band6_top_cases hP ha hn hx with h | ⟨d, hd, hrow⟩ | h
  · exact Or.inl h
  · have hd0 : 0 < d := by rcases hd with rfl | rfl | rfl <;> norm_num
    let : NeZero d := ⟨hd0.ne'⟩
    rcases sparse_or_exists_halfFull U S (9 / 56) d with hsparse | ⟨r, hr⟩
    · -- Six copies leave at most two labels modulo 8, 11 or 13, none of order two.
      refine Or.inl (band6_sparse_le hP (d := d) (by rcases hd with rfl | rfl | rfl <;> norm_num)
        (((hrow.and hx).and hsparse).mono fun n h => ?_))
      obtain ⟨⟨⟨h1, -, h3, -⟩, h0⟩, h4⟩ := h
      have := h3.card
      have h2 : (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊).card ≤ 2 := by
        rcases hd with rfl | rfl | rfl <;> omega
      exact ⟨h0, h1, h2, fun c hc hcc => eq_zero_of_add_self_of_support (by norm_num) h3 h2 hc hcc,
        h4⟩
    · exact Or.inr (Or.inl ⟨d, hd, r, ((hrow.and hx).and hr).mono fun n h =>
        ⟨h.1.2, h.1.1.1, h.1.1.2.1, h.2⟩⟩)
  · exact Or.inr (Or.inr h)

end Erdos361
