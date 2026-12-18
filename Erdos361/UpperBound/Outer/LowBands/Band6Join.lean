module

public import Erdos361.UpperBound.Outer.LowBands.Band6
public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.Certificates.LowBandsDense.Band6
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.UpperBound.Outer.LowBands.SpanDense
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Outer.LowBands.Strips
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases

/-! # Band six at the join

At the join `u = 9/56`, on targets divisible by `420`, a half-full fiber at a label `r` modulo
a missing order `d < 32` dividing the least positive member makes the sums of four labels of the
row miss the target less `2r`, since `6u ≤ 1`. Their aperiodic quotient has order `e ∣ d`. If
`e = d`, the kernel caps of the shifted supports give `P u ≤ 1/56` (`band6_shifted_le`). A
proper `e ≤ 6` divides the target, so `e - 2 ≤ 4` copies of `r` would hit it. The other proper
quotients are 8 inside 16 and 24, 9 inside 18 and 27, 11 inside 22, 12 inside 24 and 13 inside
26 (`band6_shifted_divisors`).

* At 8 or 9 dividing the target the labels are `0` and the image `c` of `r`. The zero label is
  sparse, and `c` has mass at most `u - 1/9`, or `e` copies of `c` would fill the class of the
  target below `n` (`spanDense_labelTail`). Hence `P u ≤ (u/2 + u - 1/9)/8 < 1/56`
  (`band6_period_le`).
* At 9 missing the target the target is 3 or 6 modulo 9 and the row has two labels, so
  `P u ≤ u/9 = 1/56` (`band6_nine_le`).
* At 12 the target is zero, and a half-full fiber is capped by `13/840` through the kernel check
  of the shifted supports of order 12 at the target zero (`band6_twelve_le`).
* At 8 missing the target, and at 11, 12 and 13, Kneser leaves two labels at 8 and three at the
  others. Two labels have a nonzero label whose double is not a label. Of three labels
  `0, c₁, c₂`, either `c₁ + c₂` is not a label or neither double is, unless the labels are
  closed under addition, which would make the sums periodic; then members of `c₁` and `c₂` sum
  past the cutoff (`profile_le_of_pairStrips`). With no half-full fiber the half strips bound
  the profile by `3u/(4e)` or `15u/(13e)` (`band6_fewStrips_le`); otherwise 8, 11, 12 or 13 has
  a half-full fiber (`band6_fewLabels_cases`).

With `band6_cases`, the profile at the join is at most `1/56`, or a missing order 8, 11 or 13 has
a half-full fiber, or the top quotient has order at least 44 and no missing order below 32
dividing the least positive member has a half-full fiber (`band6_join_cases`). -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

/-- The divisors met by the shifted branch of band six: an order below 32 missing `420`, other
than 8, 11 and 13, has besides itself only divisors at most 6 dividing `420`, and 8 inside 16 and
24, 9 inside 18 and 27, 11 inside 22, 12 inside 24 and 13 inside 26. -/
theorem band6_shifted_divisors {d e : ℕ} (hd : d < 32) (hd0 : 0 < d) (hd420 : ¬ d ∣ 420)
    (hd8 : d ≠ 8) (hd11 : d ≠ 11) (hd13 : d ≠ 13) (hed : e ∣ d) :
    d = e ∨ (e ≤ 6 ∧ e ∣ 420) ∨ (e = 8 ∧ (d = 16 ∨ d = 24)) ∨ (e = 9 ∧ (d = 18 ∨ d = 27)) ∨
      (e = 11 ∧ d = 22) ∨ (e = 12 ∧ d = 24) ∨ (e = 13 ∧ d = 26) := by
  have he : e ≤ d := Nat.le_of_dvd hd0 hed
  interval_cases d <;> interval_cases e <;> omega

/-- **Closed rows are periodic.** A support whose labels are closed under addition has only the
zero label: its sums are its labels, which each label translates into themselves. -/
theorem eq_zero_of_addClosed_of_support {d k : ℕ} [NeZero d] {A : Finset (ZMod d)} (hk : 1 ≤ k)
    (hA : Support d k A) (hclosed : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) {c : ZMod d} (hc : c ∈ A) :
    c = 0 := by
  -- Every sum of labels is a label.
  have hsum (w : List (ZMod d)) (hw : ∀ r ∈ w, r ∈ A) : w.sum ∈ A := by
    induction w with
    | nil => exact hA.zero_mem
    | cons r w ih =>
      rw [List.sum_cons]
      exact hclosed r (hw r List.mem_cons_self) _ (ih fun y hy => hw y (List.mem_cons_of_mem _ hy))
  refine hA.aperiodic c fun y ⟨w, _, hwA, hwy⟩ => ?_
  subst hwy
  exact ⟨[c + w.sum], by simpa using hk, by simpa using hclosed c hc _ (hsum w hwA), by simp⟩

/-- Two distinct nonzero labels modulo 11, 12 or 13 have their sum outside `{0, c₁, c₂}`, or
both doubles outside, or `{0, c₁, c₂}` is closed under addition. -/
theorem pair_or_addClosed {p : ℕ} (hp : p = 11 ∨ p = 12 ∨ p = 13) :
    ∀ c₁ c₂ : ZMod p, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
      (c₁ + c₂ ∉ ({0, c₁, c₂} : Finset (ZMod p)) ∨
        (c₁ + c₁ ∉ ({0, c₁, c₂} : Finset (ZMod p)) ∧
          c₂ + c₂ ∉ ({0, c₁, c₂} : Finset (ZMod p)))) ∨
      ∀ x ∈ ({0, c₁, c₂} : Finset (ZMod p)), ∀ y ∈ ({0, c₁, c₂} : Finset (ZMod p)),
        x + y ∈ ({0, c₁, c₂} : Finset (ZMod p)) := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

section Strips

variable {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

/-- **Pair strips.** If along the filter `d` divides the least positive member, the row modulo
`d` through `s n` lies in `{0, c₁, c₂}`, no fiber is more than half full, and `c₁ + c₂` is not
a label, or neither double is, then the profile at `s` is at most `15 s/(13 d)`. A member of
`c₁` and one of `c₂` sum past the cutoff, so the half strips give the two nonzero labels
together at most `(s + a)/(2d)` and zero at most `s/(2d) - a/(4d)`, and the same-label count
gives each label at most `(s - a)/d`; twelve times the first bound plus the second is free of
`a`. -/
theorem profile_le_of_pairStrips [l.NeBot] (hP : IsProfile l S P) {s : ℝ} (hs : 0 ≤ s) {d : ℕ}
    [NeZero d] {A : Finset (ZMod d)} {c₁ c₂ : ZMod d} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hc : c₁ ≠ c₂) (hA : A ⊆ {0, c₁, c₂}) (hpair : c₁ + c₂ ∉ A ∨ (c₁ + c₁ ∉ A ∧ c₂ + c₂ ∉ A))
    (h : ∀ᶠ n : ℕ in l, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      rowResidues (S n) d ⌊s * n⌋₊ = A ∧
      ∀ r, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊s * n⌋₊ r).card ≤
        leastPositive (S n) / d) :
    P s ≤ 15 * s / (13 * d) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine profile_le_of_eventually_card_le hP (C := 3) ?_
  filter_upwards [h] with n ⟨hx, hdx, hA', hfib⟩
  set x := leastPositive (S n)
  set E := ⌊s * n⌋₊
  have hxS : x ∈ S n := leastPositive_mem hx
  -- Every member is at least `x`, and its label is in `A`.
  have hmem (c : ZMod d) (y : ℕ) (hy : y ∈ labelMembers (S n) E d c) :
      x ≤ y ∧ y ≤ E ∧ y ∈ S n ∧ c ∈ A := by
    obtain ⟨h1, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
    refine ⟨Nat.sInf_le ⟨h1, hyS⟩, hyE, hyS, ?_⟩
    rw [← hA', ← hyc]
    exact natCast_mem_rowResidues hyS hyE
  -- A member of label `c₁` and one of label `c₂` sum past `E`.
  have hsum (y₁ y₂ : ℕ) (h₁ : y₁ ∈ labelMembers (S n) E d c₁)
      (h₂ : y₂ ∈ labelMembers (S n) E d c₂) : E < y₁ + y₂ := by
    obtain ⟨-, -, hyS₁, hyc₁⟩ := mem_labelMembers.mp h₁
    obtain ⟨-, -, hyS₂, hyc₂⟩ := mem_labelMembers.mp h₂
    have hrow (y z : ℕ) (hyS : y ∈ S n) (hzS : z ∈ S n) (hyz : y + z ≤ E) :
        (y : ZMod d) + z ∈ A := by
      rw [← hA', ← Nat.cast_add]
      exact natCast_mem_rowResidues ((S n).add_mem hyS hzS) hyz
    by_contra hle
    push Not at hle
    rcases hpair with hp | ⟨hp₁, hp₂⟩
    · have := hrow y₁ y₂ hyS₁ hyS₂ hle
      rw [hyc₁, hyc₂] at this
      exact hp this
    · rcases le_total y₁ y₂ with h12 | h12
      · have := hrow y₁ y₁ hyS₁ hyS₁ (by omega)
        rw [hyc₁] at this
        exact hp₁ this
      · have := hrow y₂ y₂ hyS₂ hyS₂ (by omega)
        rw [hyc₂] at this
        exact hp₂ this
  -- The count, as a natural number inequality.
  have hnat : 52 * (d * semigroupPrefixCard (S n) E) ≤ 60 * E + 156 * d := by
    rcases lt_or_ge E x with hxE | hxE
    · -- No member is at most `E`.
      have : semigroupPrefixCard (S n) E = 0 := by
        rw [← sum_labelMembers_card (e := d)]
        exact Finset.sum_eq_zero fun c _ => Finset.card_eq_zero.mpr
          (Finset.eq_empty_of_forall_notMem fun y hy => by have := hmem c y hy; omega)
      rw [this, Nat.mul_zero, Nat.mul_zero]
      exact Nat.zero_le _
    have hcount : semigroupPrefixCard (S n) E = (labelMembers (S n) E d 0).card +
        (labelMembers (S n) E d c₁).card + (labelMembers (S n) E d c₂).card := by
      have hsub := Finset.sum_subset (f := fun c => (labelMembers (S n) E d c).card)
        (Finset.subset_univ ({0, c₁, c₂} : Finset (ZMod d))) fun c _ hc =>
          Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy =>
            hc (hA (hmem c y hy).2.2.2))
      rw [← sum_labelMembers_card (e := d), ← hsub,
        Finset.sum_insert (by simp [Ne.symm hc₁, Ne.symm hc₂]), Finset.sum_pair hc, add_assoc]
    -- Each label has at most `(E - x)/d + 1` members.
    have hsame (c : ZMod d) : d * (labelMembers (S n) E d c).card ≤ E - x + d :=
      card_mul_le_of_same_label hd _ c fun y hy =>
        ⟨(hmem c y hy).1, (hmem c y hy).2.1, (mem_labelMembers.mp hy).2.2.2⟩
    -- The zero label in its half strip.
    have hzero := card_labelMembers_le_strip hxS hx hd hdx E (fun y hy => (hmem 0 y hy).1)
      (hfib 0)
    -- The two nonzero labels in half strips that meet at `E`.
    have hpairs : 4 * d * (labelMembers (S n) E d c₁).card +
        4 * d * (labelMembers (S n) E d c₂).card ≤ 2 * E + 2 * x + 8 * d := by
      rcases (labelMembers (S n) E d c₁).eq_empty_or_nonempty with he | hne
      · have := card_labelMembers_le_strip hxS hx hd hdx E (fun y hy => (hmem c₂ y hy).1)
          (hfib c₂)
        rw [he, Finset.card_empty, Nat.mul_zero, Nat.zero_add]
        omega
      · obtain ⟨L, hL, hLmin⟩ := (labelMembers (S n) E d c₁).exists_min_image id hne
        have hLE := (hmem c₁ L hL).2.1
        have h₁ := card_labelMembers_le_strip hxS hx hd hdx E (L := L) hLmin (hfib c₁)
        have h₂ := card_labelMembers_le_strip hxS hx hd hdx E (L := E + 1 - L)
          (fun y hy => by have := hsum L y hL hy; omega) (hfib c₂)
        omega
    simp only [Nat.mul_assoc] at hzero hpairs
    rw [hcount]
    simp only [Nat.mul_add]
    have h0 := hsame 0
    have h1 := hsame c₁
    have h2 := hsame c₂
    omega
  have hE : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hreal : (52 : ℝ) * (d * semigroupPrefixCard (S n) E) ≤ 60 * E + 156 * d := by
    exact_mod_cast hnat
  have key : (52 * d : ℝ) * semigroupPrefixCard (S n) E ≤
      (52 * d : ℝ) * (n * (15 * s / (13 * d)) + 3) := by
    have hr : (52 * d : ℝ) * (n * (15 * s / (13 * d)) + 3) = 60 * (s * n) + 156 * d := by
      field_simp
      ring
    rw [hr]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end Strips

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Few labels without a half-full fiber.** At the join `9/56`, if `p = 8, 11, 12` or `13`
divides the least positive members, the row of four copies modulo `p` is a support, and no fiber
is more than half full, the profile is at most `1/56`. Kneser leaves two labels at 8 and three at
the others; two labels give `3u/(4p)` and three `15u/(13p)`. -/
theorem band6_fewStrips_le (hP : StandingProfile U S P a) {p : ℕ}
    (hp : p = 8 ∨ p = 11 ∨ p = 12 ∨ p = 13)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      Support p 4 (rowResidues (S n) p ⌊(9 / 56 : ℝ) * n⌋₊) ∧
      ∀ r, 2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(9 / 56 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / p) :
    P (9 / 56) ≤ 1 / 56 := by
  classical
  have hp8 : 8 ≤ p := by rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  let : NeZero p := ⟨by omega⟩
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) p ⌊(9 / 56 : ℝ) * n⌋₊
  obtain ⟨n, ⟨-, -, hS, -⟩, hAn⟩ := (hrow.and hA).exists
  rw [hAn] at hS
  have hcard := hS.card
  by_cases h2 : A.card ≤ 2
  · refine band6_sparse_le hP hp8 ((hrow.and hA).mono fun n h => ?_)
    obtain ⟨⟨h1, h2', -, h4⟩, hAn⟩ := h
    rw [hAn]
    exact ⟨h1, h2', h2, fun c hc hcc => eq_zero_of_add_self_of_support (by norm_num) hS h2 hc hcc,
      h4⟩
  -- Three labels `0, c₁, c₂`, at 11, 12 or 13.
  have hp11 : p = 11 ∨ p = 12 ∨ p = 13 := by rcases hp with rfl | h <;> omega
  have h3 : A.card = 3 := by rcases hp11 with rfl | rfl | rfl <;> omega
  have h0 := hS.zero_mem
  obtain ⟨c₁, c₂, hc12, hpair⟩ := Finset.card_eq_two.mp
    (show (A.erase 0).card = 2 by rw [Finset.card_erase_of_mem h0, h3])
  have hc₁ : c₁ ≠ 0 := Finset.ne_of_mem_erase (hpair ▸ Finset.mem_insert_self _ _)
  have hc₂ : c₂ ≠ 0 :=
    Finset.ne_of_mem_erase (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hAeq : A = {0, c₁, c₂} := by rw [← hpair, Finset.insert_erase h0]
  have hcases : c₁ + c₂ ∉ A ∨ (c₁ + c₁ ∉ A ∧ c₂ + c₂ ∉ A) := by
    rcases pair_or_addClosed hp11 c₁ c₂ hc₁ hc₂ hc12 with h | h
    · rwa [hAeq]
    · exact absurd (eq_zero_of_addClosed_of_support (by norm_num) hS (by rw [hAeq]; exact h)
        (by rw [hAeq]; simp)) hc₁
  refine (profile_le_of_pairStrips hP.toIsProfile (by norm_num) hc₁ hc₂ hc12 hAeq.subset hcases
    ((hrow.and hA).mono fun n h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2.2⟩)).trans ?_
  have hpR : (11 : ℝ) ≤ p := by
    have : 11 ≤ p := by rcases hp11 with rfl | rfl | rfl <;> norm_num
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Few labels.** At the join `9/56`, if `p = 8, 11, 12` or `13` divides the least positive
members and the row of four copies modulo `p` is a support, the profile is at most `1/56`, or
`p` has a half-full fiber. -/
theorem band6_fewLabels_cases (hP : StandingProfile U S P a) {p : ℕ}
    (hp : p = 8 ∨ p = 11 ∨ p = 12 ∨ p = 13)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      Support p 4 (rowResidues (S n) p ⌊(9 / 56 : ℝ) * n⌋₊)) :
    P (9 / 56) ≤ 1 / 56 ∨ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
      p ∣ leastPositive (S n) ∧ leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(9 / 56 : ℝ) * n⌋₊ r).card := by
  have : NeZero p := ⟨by rcases hp with rfl | rfl | rfl | rfl <;> norm_num⟩
  rcases sparse_or_exists_halfFull U S (9 / 56) p with hsparse | ⟨r, hr⟩
  · exact Or.inl (band6_fewStrips_le hP hp ((hrow.and hsparse).mono fun n h =>
      ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩))
  · exact Or.inr ⟨r, (hrow.and hr).mono fun n h => ⟨h.1.1, h.1.2.1, h.2⟩⟩

/-- **Band-six quotients 8 and 9 dividing the target.** At the join `9/56`, if `e = 8` or `9`
divides the targets, `d` has a half-full fiber at `r` with `e ∣ d`, and the sums of four labels
of the row modulo `e` are aperiodic and miss the target less twice the image of `r`, the profile
is at most `1/56`. -/
theorem band6_period_le (hP : StandingProfile U S P a) (ha : a ≤ 9 / 56) {e d : ℕ}
    (he : e = 8 ∨ e = 9) (hed : e ∣ d) (hn : ∀ᶠ n : ℕ in U, e ∣ n) {r : ZMod d}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(9 / 56 : ℝ) * n⌋₊ r).card ∧
      Support e 4 (rowResidues (S n) e ⌊(9 / 56 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) e ⌊(9 / 56 : ℝ) * n⌋₊) 4
        ((n : ZMod e) - (ZMod.cast r + ZMod.cast r))) :
    P (9 / 56) ≤ 1 / 56 := by
  have he0 : 0 < e := by rcases he with rfl | rfl <;> norm_num
  have he8 : (8 : ℝ) ≤ e := by rcases he with rfl | rfl <;> norm_num
  have he9 : (e : ℝ) ≤ 9 := by rcases he with rfl | rfl <;> norm_num
  let : NeZero e := ⟨he0.ne'⟩
  have ht : (0 : ℝ) ≤ 9 / 56 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) e ⌊(9 / 56 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht e
  have hex : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) := hrow.mono fun n h => hed.trans h.2.1
  obtain ⟨n, hne, ⟨hx, hdx, hcard, hS, hW⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hdx hx).ne'⟩
  rw [hAn] at hS hW
  have hn0 : (n : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff n e).mpr hne
  obtain rfl : b = 0 := hbn.symm.trans hn0
  have hrows := packingRows_of_profile hP he0 ht ha hex hL hA hb
  obtain ⟨c, hc⟩ : ∃ c : ZMod e, c = ZMod.cast r := ⟨_, rfl⟩
  rw [← hc, hn0, zero_sub] at hW
  -- The image `c` of `r` is a label whose double is neither zero nor `c`.
  have hcA : c ∈ A := by
    rw [hc, ← hAn, ← image_cast_rowResidues hed]
    exact Finset.mem_image_of_mem _ (mem_rowResidues_of_windowFiber (x := leastPositive (S n))
      (by
        have := (Nat.zero_le _).trans_lt hcard
        omega))
  have hcc0 : c + c ≠ 0 := fun h => hW ⟨[], by simp, by simp, by rw [h, neg_zero, List.sum_nil]⟩
  have hc0 : c ≠ 0 := fun h => hcc0 (by rw [h, add_zero])
  have hsub : A ⊆ {0, c} := by
    have heq : ({0, c} : Finset (ZMod e)) = A := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hS.zero_mem (Finset.singleton_subset_iff.mpr hcA)) (by
        rw [Finset.card_pair (Ne.symm hc0)]
        have := hS.card
        rcases he with rfl | rfl <;> omega)
    exact heq.ge
  have hsum := (sum_labelMass hP.toIsProfile hL).symm.trans (sum_eq_of_twoLabels hrows hsub hc0)
  -- The empty word hits the target, so the zero label is sparse.
  have h0 : 2 * μ 0 ≤ 9 / 56 := by
    by_contra hdense
    push Not at hdense
    have hrow := hrows.zero hdense [] (by simp) (by simp)
    simp only [List.map_nil, List.sum_nil, List.length_nil] at hrow
    push_cast at hrow
    linarith [hrows.le 0]
  -- A label of mass above `u - 1/9` would be dense in its span: `e` copies reach the target.
  have hcμ : μ c ≤ 25 / 504 := by
    by_contra hdense
    push Not at hdense
    have hμ : 0 < μ c := by linarith
    have hκ : labelCostScale (9 / 56) μ lam c = lam c := ite_eq_left hμ
    have hcc : c + c ∉ A := by
      intro hin
      rcases Finset.mem_insert.mp (hsub hin) with h | h
      · exact hcc0 h
      · exact hc0 (by simpa using Finset.mem_singleton.mp h)
    have hclos := closure_cost_le hP he0 ht hL hA ![c, c]
      (fun i => by fin_cases i <;> exact hcA) (by simpa [Fin.sum_univ_two] using hcc)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hκ] at hclos
    obtain ⟨hpack, -⟩ := labelPacking he0 hP ht hL hμ
    have hwide : a < e * μ c := by
      have := mul_le_mul_of_nonneg_right he8 hμ.le
      linarith
    have hδ : 0 < (1 - 9 * (9 / 56 - μ c)) / 2 := by linarith
    have htail := spanDense_labelTail hP he0 ht hex hL hμ (by linarith) (h := e)
      (by rcases he with rfl | rfl <;> norm_num) hwide hδ
    rw [hκ] at htail
    have hC : 0 ≤ ((e : ℝ) - 2) * lam c + 2 * (9 / 56 - μ c) + (1 - 9 * (9 / 56 - μ c)) / 2 := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ e - 2) (by linarith : 0 ≤ lam c)
      linarith [hrows.le c]
    have hrow := shiftedRows_of_labelTail hP he0 ht hL hA hb hC htail [] (by simp)
      (by rw [List.sum_nil, add_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    simp only [List.map_nil, List.sum_nil, List.length_nil] at hrow
    push_cast at hrow
    have h1 : ((e : ℝ) - 2) * lam c ≤ ((e : ℝ) - 2) * (9 / 56 - μ c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (e : ℝ) * (9 / 56 - μ c) ≤ 9 * (9 / 56 - μ c) :=
      mul_le_mul_of_nonneg_right he9 (by linarith [hrows.le c])
    linarith
  rcases he with rfl | rfl <;> push_cast at hsum <;> linarith

/-- **Band-six quotient 9 missing the target.** At the join `9/56`, on targets divisible by 3,
if 9 divides the least positive members but not the targets and the row of four copies modulo 9
is a support, the profile is at most `u/9 = 1/56`: the row has two labels and the target is 3 or
6 modulo 9. -/
theorem band6_nine_le (hP : StandingProfile U S P a) (ha : a ≤ 9 / 56)
    (hn : ∀ᶠ n : ℕ in U, 3 ∣ n)
    (hrow : ∀ᶠ n : ℕ in U, 9 ∣ leastPositive (S n) ∧ ¬ 9 ∣ n ∧
      Support 9 4 (rowResidues (S n) 9 ⌊(9 / 56 : ℝ) * n⌋₊)) :
    P (9 / 56) ≤ 1 / 56 := by
  classical
  have ht : (0 : ℝ) ≤ 9 / 56 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 9 ⌊(9 / 56 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 9
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 9
  obtain ⟨n, ⟨-, hn9, hS⟩, hn3, hAn, hbn⟩ := (hrow.and (hn.and (hA.and hb))).exists
  rw [hAn] at hS
  have h0 := hS.zero_mem
  have hcard : A.card ≤ 2 := by
    have := hS.card
    omega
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
  have hrows := packingRows_of_profile hP (by norm_num) ht ha (hrow.mono fun _ h => h.1) hL hA hb
  have := sum_le_twoLabels_nine hrows hc hc0 hb36 (by norm_num)
  rw [sum_labelMass hP.toIsProfile hL] at this
  push_cast at this
  linarith

/-- **Band-six quotient 12.** At the join `9/56`, on targets divisible by 12, a half-full fiber
at a label `r` modulo 12 dividing the least positive members, whose row of four copies is a
support, bounds the profile by `13/840 < 1/56` through the kernel caps of the shifted supports of
order 12 at the target zero. -/
theorem band6_twelve_le (hP : StandingProfile U S P a) (ha : a ≤ 9 / 56)
    (hn : ∀ᶠ n : ℕ in U, 12 ∣ n) {r : ZMod 12}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 12 ∣ leastPositive (S n) ∧
      leastPositive (S n) / 12 <
        2 * (windowFiber (S n) (leastPositive (S n)) 12 ⌊(9 / 56 : ℝ) * n⌋₊ r).card ∧
      Support 12 4 (rowResidues (S n) 12 ⌊(9 / 56 : ℝ) * n⌋₊)) :
    P (9 / 56) ≤ 1 / 56 := by
  have ht : (0 : ℝ) ≤ 9 / 56 := by norm_num
  have hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 12 ∣ leastPositive (S n) ∧
      leastPositive (S n) / 12 <
        2 * (windowFiber (S n) (leastPositive (S n)) 12 ⌊(9 / 56 : ℝ) * n⌋₊ r).card :=
    hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  have hmiss := eventually_not_wordSum_of_halfFull hP ht (k := 4) (by norm_num) (by norm_num) hfib
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 12 ⌊(9 / 56 : ℝ) * n⌋₊
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 12
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod 12) = ((0 : ℕ) : ZMod 12) := hn.mono fun n h => by
    rw [Nat.cast_zero]
    exact (ZMod.natCast_eq_zero_iff n 12).mpr h
  obtain ⟨n, hn12, ⟨-, -, hcard, hS⟩, hmn, hAn⟩ := (hn.and (hrow.and (hmiss.and hA))).exists
  rw [hAn] at hS hmn
  have hr : r ∈ A := hAn ▸ mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
    have := (Nat.zero_le _).trans_lt hcard
    omega)
  rw [(ZMod.natCast_eq_zero_iff n 12).mpr hn12] at hmn
  have hrows := packingRows_of_profile hP (by norm_num) ht ha (hrow.mono fun _ h => h.2.1) hL hA
    hb
  have hshift := shiftedRows_of_labelTail hP (by norm_num) ht hL hA hb (by norm_num)
    (halfFull_labelTail (by norm_num) ht hfib)
  have hsum := band6_twelveCap A hS r hr (by rwa [Nat.cast_zero]) μ hrows hshift
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  push_cast at hsum
  linarith

/-- **Band-six shifted branch.** At the join `9/56`, on targets divisible by `420`, a half-full
fiber at a label `r` modulo a missing order `d < 32` dividing the least positive member gives
`P u ≤ 1/56`, or a half-full fiber at a missing order 8, 11 or 13. -/
theorem band6_shifted_branch (hP : StandingProfile U S P a) (ha : a ≤ 9 / 56)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) {d : ℕ} (hd : d < 32) {r : ZMod d}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(9 / 56 : ℝ) * n⌋₊ r).card) :
    P (9 / 56) ≤ 1 / 56 ∨
      ∃ p, (p = 8 ∨ p = 11 ∨ p = 13) ∧ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
          2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(9 / 56 : ℝ) * n⌋₊ r).card := by
  by_cases hex : d = 8 ∨ d = 11 ∨ d = 13
  · exact Or.inr ⟨d, hex, r, hfib⟩
  push Not at hex
  obtain ⟨n₀, h₀, hx₀, hdx₀, hdn₀, -⟩ := (hn.and hfib).exists
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdx₀ hx₀
  have hd420 : ¬ d ∣ 420 := fun h => hdn₀ (h.trans h₀)
  have : NeZero d := ⟨hd0.ne'⟩
  have ht : (0 : ℝ) ≤ 9 / 56 := by norm_num
  have hfib' : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(9 / 56 : ℝ) * n⌋₊ r).card :=
    hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hmiss := eventually_not_wordSum_of_halfFull hP ht hd0 (k := 4) (by norm_num) hfib'
  have hr : ∀ᶠ n : ℕ in U, r ∈ rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊ :=
    hfib'.mono fun n h => mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
      have := (Nat.zero_le _).trans_lt h.2.2
      omega)
  -- The aperiodic quotient of the shifted sums has one order along the ultrafilter.
  have hquot (n : ℕ) : ∃ e, ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 4
      ((n : ZMod d) - (r + r)) → e ∣ d ∧ 0 < e ∧
        Support e 4 ((rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊).image
          (ZMod.cast : ZMod d → ZMod e)) ∧
        ¬ WordSum ((rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊).image
          (ZMod.cast : ZMod d → ZMod e)) 4 (ZMod.cast ((n : ZMod d) - (r + r))) := by
    by_cases h : WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 4 ((n : ZMod d) - (r + r))
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨e, he⟩ := exists_supportQuotient (by norm_num) (zero_mem_rowResidues _ _ _) h
      exact ⟨e, fun _ => he⟩
  choose E hE using hquot
  obtain ⟨e, -, hEe⟩ := Shared.boundedEventuallyConst U E d
    (hmiss.mono fun n h => Nat.le_of_dvd hd0 (hE n h).1)
  have hq : ∀ᶠ n : ℕ in U, e ∣ d ∧ 0 < e ∧
      Support e 4 (rowResidues (S n) e ⌊(9 / 56 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) e ⌊(9 / 56 : ℝ) * n⌋₊) 4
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
  -- The row of four copies modulo `e`, for the few-label cases.
  have hsupp : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
      Support e 4 (rowResidues (S n) e ⌊(9 / 56 : ℝ) * n⌋₊) :=
    (hfib.and hq).mono fun n h => ⟨h.1.1, h.2.1.trans h.1.2.1, h.2.2.2.1⟩
  -- A quotient `p` with `q p = d` and `q ∣ 420` coprime to `p` misses the targets.
  have hpn (p q : ℕ) (hpq : q * p = d) (hcop : Nat.Coprime q p) (hq420 : q ∣ 420) :
      ∀ᶠ n : ℕ in U, ¬ p ∣ n :=
    (hn.and hfib).mono fun n h hpn => h.2.2.2.1 (by
      rw [← hpq]
      exact hcop.mul_dvd_of_dvd_of_dvd (hq420.trans h.1) hpn)
  rcases band6_shifted_divisors hd hd0 hd420 hex.1 hex.2.1 hex.2.2 hed with
    rfl | ⟨he6, he420⟩ | ⟨rfl, hd'⟩ | ⟨rfl, hd'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- An aperiodic quotient of order `d` itself: the kernel caps of the shifted supports.
    refine Or.inl (band6_shifted_le hP ha hn hd hex.1 hex.2.1 hex.2.2 (r := r) ?_)
    filter_upwards [hfib, hr, hq] with n ⟨hx, hdx, hdn, hcard⟩ hrn ⟨_, _, hS, hW⟩
    rw [ZMod.cast_id] at hW
    exact ⟨hx, hdx, hcard, hdn, hS, hrn, hW⟩
  · -- A small quotient divides the target, so the shifted sums would hit it.
    exfalso
    have : NeZero e := ⟨he0.ne'⟩
    have hr' : (ZMod.cast r : ZMod e) ∈ rowResidues (S n₁) e ⌊(9 / 56 : ℝ) * n₁⌋₊ := by
      rw [← image_cast_rowResidues hed]
      exact Finset.mem_image_of_mem _ hr₁
    exact hW₁ (wordSum_sub_two_of_dvd he2 (by omega) hr' (he420.trans hn₁))
  · -- 8 inside 16 or 24.
    rcases U.em fun n => 8 ∣ n with h8 | h8
    · rcases hd' with rfl | rfl
      · exact Or.inl (band6_period_le hP ha (Or.inl rfl) hed h8
          ((hfib.and hq).mono fun n h => ⟨h.1.1, h.1.2.1, h.1.2.2.2, h.2.2.2.1, h.2.2.2.2⟩))
      · exfalso
        obtain ⟨n, h420, h8n, -, -, hdn, -⟩ := (hn.and (h8.and hfib)).exists
        exact hdn (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 8)
          ((by norm_num : 3 ∣ 420).trans h420) h8n)
    · rcases band6_fewLabels_cases hP (Or.inl rfl) hsupp with h | ⟨r', hr'⟩
      · exact Or.inl h
      · exact Or.inr ⟨8, Or.inl rfl, r', (hr'.and h8).mono fun n h =>
          ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩⟩
  · -- 9 inside 18 or 27.
    rcases U.em fun n => 9 ∣ n with h9 | h9
    · rcases hd' with rfl | rfl
      · exfalso
        obtain ⟨n, h420, h9n, -, -, hdn, -⟩ := (hn.and (h9.and hfib)).exists
        exact hdn (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 9)
          ((by norm_num : 2 ∣ 420).trans h420) h9n)
      · exact Or.inl (band6_period_le hP ha (Or.inr rfl) hed h9
          ((hfib.and hq).mono fun n h => ⟨h.1.1, h.1.2.1, h.1.2.2.2, h.2.2.2.1, h.2.2.2.2⟩))
    · exact Or.inl (band6_nine_le hP ha (hn.mono fun n h => (by norm_num : 3 ∣ 420).trans h)
        ((hsupp.and h9).mono fun n h => ⟨h.1.2.1, h.2, h.1.2.2⟩))
  · -- 11 inside 22 misses the target.
    rcases band6_fewLabels_cases hP (Or.inr (Or.inl rfl)) hsupp with h | ⟨r', hr'⟩
    · exact Or.inl h
    · exact Or.inr ⟨11, Or.inr (Or.inl rfl), r', (hr'.and (hpn 11 2 rfl (by decide)
        (by norm_num))).mono fun n h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩⟩
  · -- 12 inside 24 divides the target.
    rcases band6_fewLabels_cases hP (Or.inr (Or.inr (Or.inl rfl))) hsupp with h | ⟨r', hr'⟩
    · exact Or.inl h
    · exact Or.inl (band6_twelve_le hP ha (hn.mono fun n h => (by norm_num : 12 ∣ 420).trans h)
        ((hr'.and hsupp).mono fun n h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.2.2⟩))
  · -- 13 inside 26 misses the target.
    rcases band6_fewLabels_cases hP (Or.inr (Or.inr (Or.inr rfl))) hsupp with h | ⟨r', hr'⟩
    · exact Or.inl h
    · exact Or.inr ⟨13, Or.inr (Or.inr rfl), r', (hr'.and (hpn 13 2 rfl (by decide)
        (by norm_num))).mono fun n h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩⟩

/-- **Band-six join.** At the join `9/56`, on targets divisible by `420`, the profile is at most
`1/56`, or a missing order 8, 11 or 13 dividing the least positive member has a half-full fiber,
or Kneser's quotient of the row of `6` copies has order at least 44 and no missing order below 32
dividing the least positive member has a half-full fiber. -/
theorem band6_join_cases (hP : StandingProfile U S P a) (ha : a ≤ 9 / 56)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    P (9 / 56) ≤ 1 / 56 ∨
      (∃ p, (p = 8 ∨ p = 11 ∨ p = 13) ∧ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
          2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(9 / 56 : ℝ) * n⌋₊ r).card) ∨
      ((∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
          Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
          ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d)) ∧
        ∀ d, 0 < d → d < 32 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
          ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
            ⌊(9 / 56 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) := by
  rcases band6_cases hP ha hn hx with h | h | htop
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  by_cases hhalf : ∃ d < 32, ∃ r : ZMod d, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(9 / 56 : ℝ) * n⌋₊ r).card
  · obtain ⟨d, hd, r, hfib⟩ := hhalf
    rcases band6_shifted_branch hP ha hn hd hfib with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ⟨htop, fun d hd0 hd => ?_⟩)
  have : NeZero d := ⟨hd0.ne'⟩
  rcases U.em fun n => d ∣ leastPositive (S n) ∧ ¬ d ∣ n with hdiv | hdiv
  · rcases sparse_or_exists_halfFull U S (9 / 56) d with hsparse | ⟨r, hr⟩
    · exact hsparse.mono fun n h _ _ => h
    · exact absurd ⟨d, hd, r, (hx.and (hdiv.and hr)).mono fun n h =>
        ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩⟩ hhalf
  · exact hdiv.mono fun n h hdx hdn => absurd ⟨hdx, hdn⟩ h

end Erdos361
