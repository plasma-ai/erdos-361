module

public import Erdos361.Exact.CriticalMultiples
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Excluding two exceptional classes modulo nine

At seven thirtieths a prefix term of label seven or eight forbids
sixteen upper partners with lower sites through the quarter cutoff.
At most three lower partners remain available.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- For each site y the difference y - x can be supplied by prefix
multiples, so the complementary term n - y is forbidden. -/
private theorem fourth_local_nine_partners {n N x : ℕ} {A : Finset ℕ}
    (hn : 100000000 ≤ n) (hl : n / 6 ≤ N) (hu : 30 * N ≤ 7 * n) (ha : Avoids A n)
    (hholes : 100000000 * ((multiplesInInterval N 9 \ A).card + 1) ≤ n)
    (hx : x ∈ A) (hxN : x ≤ N) (hx9 : ¬ 9 ∣ x) :
    ∃ C : Finset ℕ, C.card = 16 ∧
      ∀ y ∈ C, N < y ∧ 4 * y ≤ n ∧ y ≡ x [MOD 9] ∧ n - y ∉ A := by
  let f (i : ℕ) := 9 * (N / 9 + n / 900 + i) + x % 9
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
  have htop : 4 * f i ≤ n := by unfold f; omega
  have hdiv : 9 ∣ f i - x := by unfold f; omega
  refine ⟨hyN, htop, by unfold Nat.ModEq f; omega, ?_⟩
  intro hny
  have hx' : x ∉ multiplesInInterval N 9 := by
    intro hm
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hm
    exact hx9 ⟨j, he.symm⟩
  have hny' : n - f i ∉ multiplesInInterval N 9 := by
    intro hm
    have := (Finset.mem_Icc.mp (multiplesInInterval_subset N (by decide : 0 < 9) hm)).2
    omega
  have hpair : {x, n - f i} ⊆ A \ multiplesInInterval N 9 :=
    Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hny, hny'⟩))
  have hsum : ∑ b ∈ ({x, n - f i} : Finset ℕ), b = x + (n - f i) :=
    Finset.sum_pair (by omega : x ≠ n - f i)
  have hdef : n - (∑ b ∈ ({x, n - f i} : Finset ℕ), b) = f i - x := by rw [hsum]; omega
  have hcost : 9 * (9 * (2 * ((multiplesInInterval N 9 \ A).card + 2 * 9) + 3)) ≤ f i - x := by
    linarith only [hholes, hgap, Nat.zero_le (multiplesInInterval N 9 \ A).card]
  apply forbid_deficit_of_multiples (k := 9) (by decide) ha hpair
  · rwa [hdef]
  · rwa [hdef]
  · clear * - hl hn
    omega
  · rw [hsum]
    omega

/-- When the number of empty pairs is small, neither exceptional
class can occur in the prefix. -/
theorem fourth_local_nine_exclude {n N u : ℕ} {A : Finset ℕ}
    (h9 : ¬ 9 ∣ n) (hn : 100000000 ≤ n) (hN : N = 7 * (n / 30) - 1)
    (hu : n ≡ 6 * u [MOD 9]) (ha : Avoids A n)
    (hh : 100000000 * ((multiplesInInterval N 9 \ A).card + 1) ≤ n)
    (hfew : ((A ∩ Finset.Icc 1 (n / 4)).filter
      (fun x => x ≡ 7 * u [MOD 9] ∨ x ≡ 8 * u [MOD 9])).card ≤ 3)
    (hempty : ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card ≤ 10) :
    ∀ x ∈ A ∩ Finset.Icc 1 N, ¬ (x ≡ 7 * u [MOD 9] ∨ x ≡ 8 * u [MOD 9]) := by
  intro x hx hres
  obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hx
  have hxN := (Finset.mem_Icc.mp hxI).2
  have hx9 : ¬ 9 ∣ x := by
    change n % 9 = (6 * u) % 9 at hu
    rcases hres with h | h <;> unfold Nat.ModEq at h <;> omega
  obtain ⟨C, hc, hC⟩ :=
    fourth_local_nine_partners hn (by omega) (by omega) ha hh hxA hxN hx9
  have hlow : (C ∩ A).card ≤ 3 := by
    apply le_trans _ hfew
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyC, hyA⟩ := Finset.mem_inter.mp hy
    obtain ⟨hyN, hyt, hym, _⟩ := hC y hyC
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
      ⟨hyA, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hres.imp hym.trans hym.trans⟩
  have hhigh : (C \ A).card ≤ 10 := by
    apply le_trans _ hempty
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyC, hyA⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hyN, hyt, _, hny⟩ := hC y hyC
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hyN, by omega⟩, hyA, hny⟩
  have hsplit := Finset.card_sdiff_add_card_inter C A
  omega

end Erdos361.Reciprocal
