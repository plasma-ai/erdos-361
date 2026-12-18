module

public import Erdos361.Exact.CriticalMultiples
import Erdos361.Exact.OuterPairs

/-!
# The multiples of four at two thirds

A prefix exception has odd residue, and two exceptions cannot have
the same residue. Charge each exception x to a pair with lower member
y near 2n/5 in its residue. Both x+y and x+(n-y) leave large deficits
divisible by four, so the pair must be empty.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Dense multiples of four supply each sufficiently large deficit. -/
private theorem two_thirds_forbid {n : ℕ} {A B : Finset ℕ} (ha : Avoids A n)
    (hh : 10000 * ((multiplesInInterval (n / 3) 4 \ A).card + 1) ≤ n)
    (hB : B ⊆ A \ multiplesInInterval (n / 3) 4)
    (hdiv : 4 ∣ n - (∑ b ∈ B, b)) (hsize : 24 * (∑ b ∈ B, b) ≤ 23 * n) : False :=
  forbid_deficit_of_multiples (k := 4) (by decide) ha hB hdiv (by omega) (by omega) (by omega)

/-- If a competing set has almost every multiple of four in the prefix,
each nonmultiple costs at least one pair above the prefix. -/
theorem two_thirds_multiples {n : ℕ} {A : Finset ℕ} (h6 : 6 ∣ n)
    (hA : A ⊆ Finset.Icc 1 (2 * n / 3)) (ha : Avoids A n)
    (hh : 10000 * ((multiplesInInterval (n / 3) 4 \ A).card + 1) ≤ n) :
    A.card ≤ n / 4 + 1 := by
  have hlarge : 10000 ≤ n := by omega
  have h4 : ¬ 4 ∣ n := by
    intro h
    exact two_thirds_forbid ha hh (Finset.empty_subset _) (by simpa) (by simp)
  let N := n / 3 - 1
  let D := A ∩ Finset.Icc 1 N
  let P := multiplesInInterval (n / 3) 4
  let E := D \ P
  let H := (Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)
  have hN : N = n / 3 - 1 := rfl
  have hEA : E ⊆ A \ P := Finset.sdiff_subset_sdiff Finset.inter_subset_left (Finset.Subset.refl _)
  have hprefix {x : ℕ} (hx : x ∈ E) : x ∈ Finset.Icc 1 N :=
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
  have hodd {x : ℕ} (hx : x ∈ E) : x % 4 = 1 ∨ x % 4 = 3 := by
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hprefix hx)
    have hnd : ¬ 4 ∣ x := by
      intro hd
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr
        ⟨x / 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' hd⟩)
    by_contra h
    apply two_thirds_forbid ha hh (Finset.singleton_subset_iff.mpr (hEA hx))
    · rw [Finset.sum_singleton]
      omega
    · rw [Finset.sum_singleton]
      omega
  have hpair {x z : ℕ} (hx : x ∈ E) (hz : z ∈ A \ P) (hne : x ≠ z)
      (hmod : 4 ∣ n - (x + z)) (hsize : 24 * (x + z) ≤ 23 * n) : False := by
    apply two_thirds_forbid ha hh (Finset.insert_subset (hEA hx) (Finset.singleton_subset_iff.mpr hz))
    · rwa [Finset.sum_pair hne]
    · rwa [Finset.sum_pair hne]
  have hout {z : ℕ} (hz : n / 3 < z) (hzA : z ∈ A) : z ∈ A \ P := by
    refine Finset.mem_sdiff.mpr ⟨hzA, fun h => ?_⟩
    exact hz.not_ge (Finset.mem_Icc.mp (multiplesInInterval_subset _ (by decide : 0 < 4) h)).2
  let f (x : ℕ) := 4 * (n / 10) + x % 4
  have hm : Set.MapsTo f E H := by
    intro x hx
    have hxo := hodd hx
    have hxn := (Finset.mem_Icc.mp (hprefix hx)).2
    have hf : f x = 4 * (n / 10) + x % 4 := rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro hy
      exact hpair hx (hout (by omega) hy) (by omega) (by omega) (by omega)
    · intro hy
      exact hpair hx (hout (by omega) hy) (by omega) (by omega) (by omega)
  have hi : (E : Set ℕ).InjOn f := by
    intro x hx z hz heq
    have hxo := hodd hx
    have hxn := (Finset.mem_Icc.mp (hprefix hx)).2
    have hzn := (Finset.mem_Icc.mp (hprefix hz)).2
    have hres : x % 4 = z % 4 := Nat.add_left_cancel heq
    by_contra hne
    exact hpair hx (hEA hz) hne (by omega) (by omega)
  have hempty : E.card ≤ H.card := Finset.card_le_card_of_injOn f hm hi
  have hpairs : A.card + H.card ≤ D.card + (n / 2 - N) :=
    outer_pairs (by omega : 2 * N + 1 ≤ n)
      (by rwa [show n - N - 1 = 2 * n / 3 by omega]) ha
  have hcover : D.card ≤ E.card + P.card := Finset.card_le_card_sdiff_add_card
  have hcount : P.card = n / 3 / 4 := multiplesInInterval_card _ (by decide : 0 < 4)
  omega

end Erdos361.Reciprocal
