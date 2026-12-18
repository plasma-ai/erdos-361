module

public import Erdos361.Exact.FifthEight
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith

/-!
# Complementary count for the multiples of eight

A prefix nonmultiple excludes all the upper partners of sixteen
sites in its residue class just above the prefix. At most six of
the lower partners can be present.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- For each site y the difference y - x can be supplied by prefix
multiples, so the complementary term n - y is forbidden. -/
private theorem fifth_eight_partners {n N x : ℕ} {A : Finset ℕ}
    (hn : 100000000 ≤ n) (hl : n / 6 ≤ N) (hu : 5 * N ≤ n) (ha : Avoids A n)
    (hholes : 100000000 * ((multiplesInInterval N 8 \ A).card + 1) ≤ n)
    (hx : x ∈ A) (hxN : x ≤ N) (hx8 : ¬ 8 ∣ x) :
    ∃ C : Finset ℕ, C.card = 16 ∧
      ∀ y ∈ C, N < y ∧ 100 * y ≤ 23 * n ∧ ¬ 8 ∣ y ∧ n - y ∉ A := by
  let f (i : ℕ) := 8 * (N / 8 + n / 800 + i) + x % 8
  have hinj : Function.Injective f := by
    intro i j he
    unfold f at he
    omega
  refine ⟨(Finset.range 16).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  have hi' := Finset.mem_range.mp hi
  have hgap : n ≤ 1000 * (f i - x) := by unfold f; omega
  have hyN : N < f i := by unfold f; omega
  have htop : 100 * f i ≤ 23 * n := by unfold f; omega
  have hdiv : 8 ∣ f i - x := by unfold f; omega
  refine ⟨hyN, htop, by omega, ?_⟩
  intro hny
  have hx' : x ∉ multiplesInInterval N 8 := by
    intro hm
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hm
    exact hx8 ⟨j, he.symm⟩
  have hny' : n - f i ∉ multiplesInInterval N 8 := by
    intro hm
    have := (Finset.mem_Icc.mp (multiplesInInterval_subset N (by decide : 0 < 8) hm)).2
    omega
  have hpair : {x, n - f i} ⊆ A \ multiplesInInterval N 8 :=
    Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hny, hny'⟩))
  have hsum : ∑ b ∈ ({x, n - f i} : Finset ℕ), b = x + (n - f i) :=
    Finset.sum_pair (by omega : x ≠ n - f i)
  have hdef : n - (∑ b ∈ ({x, n - f i} : Finset ℕ), b) = f i - x := by rw [hsum]; omega
  have hcost : 8 * (8 * (2 * ((multiplesInInterval N 8 \ A).card + 2 * 8) + 3)) ≤ f i - x := by
    linarith only [hholes, hgap, Nat.zero_le (multiplesInInterval N 8 \ A).card]
  apply forbid_deficit_of_multiples (k := 8) (by decide) ha hpair
  · rwa [hdef]
  · rwa [hdef]
  · clear * - hl hn
    omega
  · rw [hsum]
    omega

/-- Any nonmultiple in the prefix forces more empty pairs than
the total number of nonmultiples in the prefix. -/
theorem fifth_eight_upper_high {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (h8 : ¬ 8 ∣ n) (hn : 100000000 ≤ n) (hl : n / 6 ≤ N) (hu : 5 * N ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hholes : 100000000 * ((multiplesInInterval N 8 \ A).card + 1) ≤ n) :
    A.card ≤ n / 2 - N + N / 8 := by
  let D := A ∩ Finset.Icc 1 N
  let E := D \ multiplesInInterval N 8
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have hcount : D.card ≤ E.card + (multiplesInInterval N 8).card :=
    Finset.card_le_card_sdiff_add_card
  rw [multiplesInInterval_card N (by decide)] at hcount
  have hE (x : ℕ) (hx : x ∈ E) : x ∈ A ∧ x ≤ N ∧ ¬ 8 ∣ x := by
    obtain ⟨hxD, hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hxD
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hxI
    refine ⟨hxA, hxN, fun hdvd => hnot ?_⟩
    exact Finset.mem_image.mpr ⟨x / 8, Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hx1 hdvd) (by decide), Nat.div_le_div_right hxN⟩,
      Nat.mul_div_cancel' hdvd⟩
  have hbound : E.card ≤
      ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
    by_cases he : E.Nonempty
    · obtain ⟨x, hx⟩ := he
      obtain ⟨hxA, hxN, hx8⟩ := hE x hx
      obtain ⟨C, hcard, hC⟩ := fifth_eight_partners hn hl hu ha hholes hxA hxN hx8
      have hp : E.card ≤ 6 := by
        apply fifth_eight_few hd h8 hn hl ha hholes
          (Finset.sdiff_subset.trans Finset.inter_subset_left)
        intro y hy
        obtain ⟨_, hyN, hy8⟩ := hE y hy
        exact ⟨hy8, by omega⟩
      have hs : (C ∩ A).card ≤ 6 := by
        apply fifth_eight_few hd h8 hn hl ha hholes Finset.inter_subset_right
        intro y hy
        obtain ⟨_, hyt, hy8, _⟩ := hC y (Finset.mem_inter.mp hy).1
        exact ⟨hy8, hyt⟩
      have hsub : C \ A ⊆ (Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
        intro y hy
        obtain ⟨hyC, hyA⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨hyN, hyt, _, hny⟩ := hC y hyC
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hyN, by omega⟩, hyA, hny⟩
      have hsplit := Finset.card_sdiff_add_card_inter C A
      exact le_trans (by omega) (Finset.card_le_card hsub)
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  unfold D at hcount
  omega

end Erdos361.Reciprocal
