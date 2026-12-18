module

public import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Half strips of sparse fibers

When the fiber of a label `c` modulo `d ∣ x` in the last window through `E` is at most half
full, the members of label `c` through `E`, all at least `L`, number at most
`(E - L)/(2d) + x/(4d) + 1`: each translate of the last window by a multiple of `x` holds at
most `x/(2d)` of them, and the lowest translate at most its width over `d`
(`card_labelMembers_le_strip`). A label whose double is not a label has its members above
`E/2`, so it contributes about `E/(4d) + x/(4d)`, and any other label about `E/(2d) - x/(4d)`.
With labels `A`, of which those in `Z` have absent doubles and `2|Z| ≤ |A|`, the profile at a
cutoff `s` with no half-full fiber is at most `(2|A| - |Z|) s/(4d)` (`profile_le_of_halfStrips`). -/

@[expose] public section

open Filter

namespace Erdos361

open Shared

/-- **Half strip.** If the fiber of label `c` modulo `d ∣ x` in the last window through `E` is
at most half full, the members of label `c` through `E`, all at least `L`, satisfy
`4 d N ≤ 2 (E - L) + x + 4 d`. -/
theorem card_labelMembers_le_strip {S : AddSubmonoid ℕ} {x d L : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hd : 0 < d) (hdx : d ∣ x) {c : ZMod d} (E : ℕ)
    (hL : ∀ y ∈ labelMembers S E d c, L ≤ y)
    (hfib : 2 * (windowFiber S x d E c).card ≤ x / d) :
    4 * d * (labelMembers S E d c).card ≤ 2 * (E - L) + x + 4 * d := by
  classical
  induction E using Nat.strong_induction_on with
  | _ E ih =>
  -- The members in the last window lie in the fiber, so they number at most `x / (2d)`.
  have hwin : ((labelMembers S E d c).filter fun y => E < y + x).card ≤
      (windowFiber S x d E c).card := by
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨hy, hyx⟩ := Finset.mem_filter.mp hy
    obtain ⟨-, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
    unfold windowFiber
    exact Finset.mem_filter.mpr ⟨Shared.mem_lastWindow.mpr ⟨hyE, hyx⟩, hyc, hyS⟩
  have hwin' : 2 * (d * ((labelMembers S E d c).filter fun y => E < y + x).card) ≤ x := by
    have h := Nat.mul_le_mul_left d ((Nat.mul_le_mul_left 2 hwin).trans hfib)
    rw [Nat.mul_div_cancel' hdx] at h
    linarith
  rcases lt_or_ge E (L + x) with hE | hE
  · -- Every member is in the last window, and in `[L, E]`.
    have hall : (labelMembers S E d c).filter (fun y => E < y + x) = labelMembers S E d c :=
      Finset.filter_true_of_mem fun y hy => by have := hL y hy; omega
    have hlen := card_mul_le_of_same_label (lo := L) (hi := E) hd (labelMembers S E d c) c
      fun y hy => ⟨hL y hy, (mem_labelMembers.mp hy).2.1, (mem_labelMembers.mp hy).2.2.2⟩
    rw [hall] at hwin'
    rw [mul_assoc]
    omega
  · -- The members below the last window are those through `E - x`.
    have hsplit : labelMembers S E d c ⊆ labelMembers S (E - x) d c ∪
        (labelMembers S E d c).filter fun y => E < y + x := by
      intro y hy
      by_cases hyx : E < y + x
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hyx⟩)
      · obtain ⟨h1, -, hyS, hyc⟩ := mem_labelMembers.mp hy
        exact Finset.mem_union_left _ (mem_labelMembers.mpr ⟨h1, by omega, hyS, hyc⟩)
    have hsub : labelMembers S (E - x) d c ⊆ labelMembers S E d c := fun y hy => by
      obtain ⟨h1, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
      exact mem_labelMembers.mpr ⟨h1, by omega, hyS, hyc⟩
    have hrec := ih (E - x) (by omega) (fun y hy => hL y (hsub hy))
      ((Nat.mul_le_mul_left 2 (windowFiber_card_mono_cutoff hxS hx hdx (Nat.sub_le E x) c)).trans
        hfib)
    have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have hmul := Nat.mul_le_mul_left d hcard
    rw [Nat.mul_add] at hmul
    rw [mul_assoc] at hrec ⊢
    omega

variable {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

/-- **Half strips.** If along the filter `d` divides the least positive member, the row modulo
`d` through `s n` is `A`, no fiber is more than half full, and the labels in `Z ⊆ A` have
doubles outside `A`, with `2 |Z| ≤ |A|`, then the profile at `s` is at most
`(2 |A| - |Z|) s / (4 d)`. -/
theorem profile_le_of_halfStrips [l.NeBot] (hP : IsProfile l S P) {s : ℝ} (hs : 0 ≤ s) {d : ℕ}
    [NeZero d] {A Z : Finset (ZMod d)} (hZ : ∀ c ∈ Z, c ∈ A ∧ c + c ∉ A)
    (hZA : 2 * Z.card ≤ A.card)
    (h : ∀ᶠ n : ℕ in l, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      rowResidues (S n) d ⌊s * n⌋₊ = A ∧
      ∀ r, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊s * n⌋₊ r).card ≤
        leastPositive (S n) / d) :
    P s ≤ ((2 * A.card - Z.card : ℕ) : ℝ) * s / (4 * d) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hZsub : Z ⊆ A := fun c hc => (hZ c hc).1
  have hZle : Z.card ≤ A.card := Finset.card_le_card hZsub
  refine profile_le_of_eventually_card_le hP (C := A.card) ?_
  filter_upwards [h] with n ⟨hx, hdx, hA, hfib⟩
  set x := leastPositive (S n)
  set E := ⌊s * n⌋₊
  have hxS : x ∈ S n := leastPositive_mem hx
  -- Every member is at least `x`, and its label is in `A`.
  have hmem (c : ZMod d) (y : ℕ) (hy : y ∈ labelMembers (S n) E d c) :
      x ≤ y ∧ y ≤ E ∧ y ∈ S n ∧ c ∈ A := by
    obtain ⟨h1, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
    refine ⟨Nat.sInf_le ⟨h1, hyS⟩, hyE, hyS, ?_⟩
    rw [← hA, ← hyc]
    exact natCast_mem_rowResidues hyS hyE
  have hout (c : ZMod d) (hc : c ∉ A) : (labelMembers (S n) E d c).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy => hc (hmem c y hy).2.2.2)
  -- The count, as a natural number inequality.
  have hnat : 4 * d * semigroupPrefixCard (S n) E ≤ (2 * A.card - Z.card) * E + 4 * d * A.card := by
    rcases lt_or_ge E x with hxE | hxE
    · -- No member is at most `E`.
      have : semigroupPrefixCard (S n) E = 0 := by
        rw [← sum_labelMembers_card (e := d)]
        exact Finset.sum_eq_zero fun c _ => Finset.card_eq_zero.mpr
          (Finset.eq_empty_of_forall_notMem fun y hy => by have := hmem c y hy; omega)
      rw [this, Nat.mul_zero]
      exact Nat.zero_le _
    -- A label of `Z` has its members above `E / 2`; the others are at least `x`.
    have hZc (c : ZMod d) (hc : c ∈ Z) :
        4 * d * (labelMembers (S n) E d c).card ≤ E + x + 4 * d := by
      have hhalf : ∀ y ∈ labelMembers (S n) E d c, E - E / 2 ≤ y := fun y hy => by
        obtain ⟨-, hyE, hyS, -⟩ := hmem c y hy
        by_contra hlt
        have h2 : y + y ≤ E := by omega
        have hcc := natCast_mem_rowResidues (x := d) ((S n).add_mem hyS hyS) h2
        rw [hA, Nat.cast_add, (mem_labelMembers.mp hy).2.2.2] at hcc
        exact (hZ c hc).2 hcc
      have := card_labelMembers_le_strip hxS hx hd hdx E hhalf (hfib c)
      omega
    have hAc (c : ZMod d) (_ : c ∈ A \ Z) :
        4 * d * (labelMembers (S n) E d c).card + x ≤ 2 * E + 4 * d := by
      have := card_labelMembers_le_strip hxS hx hd hdx E (fun y hy => (hmem c y hy).1) (hfib c)
      omega
    have hcount : semigroupPrefixCard (S n) E = ∑ c ∈ A, (labelMembers (S n) E d c).card := by
      rw [← sum_labelMembers_card (e := d)]
      exact (Finset.sum_subset (Finset.subset_univ A) fun c _ hc => hout c hc).symm
    have hsplit := Finset.sum_sdiff hZsub (f := fun c => 4 * d * (labelMembers (S n) E d c).card)
    have h1 : ∑ c ∈ A \ Z, (4 * d * (labelMembers (S n) E d c).card + x) ≤
        ∑ _c ∈ A \ Z, (2 * E + 4 * d) := Finset.sum_le_sum hAc
    have h2 : ∑ c ∈ Z, 4 * d * (labelMembers (S n) E d c).card ≤ ∑ _c ∈ Z, (E + x + 4 * d) :=
      Finset.sum_le_sum hZc
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      Finset.card_sdiff_of_subset hZsub] at h1
    rw [Finset.sum_const, smul_eq_mul] at h2
    rw [hcount, Finset.mul_sum, ← hsplit]
    obtain ⟨p, hp⟩ : ∃ p, A.card - Z.card = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, Z.card = q := ⟨_, rfl⟩
    have hAc' : A.card = p + q := by omega
    have hqp : q ≤ p := by omega
    rw [hp] at h1
    rw [hq] at h2
    rw [hAc', hq, show 2 * (p + q) - q = 2 * p + q by omega]
    have hqx : q * x ≤ p * x := Nat.mul_le_mul_right x hqp
    nlinarith
  have hE : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hcoef : (0 : ℝ) ≤ ((2 * A.card - Z.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have hreal : (4 * d : ℝ) * semigroupPrefixCard (S n) E ≤
      ((2 * A.card - Z.card : ℕ) : ℝ) * E + 4 * d * A.card := by exact_mod_cast hnat
  have key : (4 * d : ℝ) * semigroupPrefixCard (S n) E ≤
      (4 * d : ℝ) * (n * (((2 * A.card - Z.card : ℕ) : ℝ) * s / (4 * d)) + A.card) := by
    have : ((2 * A.card - Z.card : ℕ) : ℝ) * E ≤ ((2 * A.card - Z.card : ℕ) : ℝ) * (s * n) :=
      mul_le_mul_of_nonneg_left hE hcoef
    have hr : (4 * d : ℝ) * (n * (((2 * A.card - Z.card : ℕ) : ℝ) * s / (4 * d)) + A.card) =
        ((2 * A.card - Z.card : ℕ) : ℝ) * (s * n) + 4 * d * A.card := by
      field_simp
    rw [hr]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end Erdos361
