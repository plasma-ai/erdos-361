module

public import Erdos361.Reciprocal.Lower
import all Erdos361.Exact.FifthNineHigh
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Choose

/-! # Charging even terms against empty pairs on the odd progression -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- In each residue class of a selected even step v, take the last
selected odd site below the terminal interval. Its successor and
the complementary site are both absent. The starts lie in an
interval of length v, so their residue classes are distinct. -/
theorem fourth_local_odd_even {D : ℕ} {A : Finset ℕ} (hd : 2 ∣ D) (hn : 10 ^ 18 ≤ D)
    (ha : Avoids A (30 * D))
    (hsmall : ∀ x ∈ A, x ≤ 7 * D → x % 2 = 0 → x ≤ 2 * D + D / 10 ^ 8)
    (hterminal : ∀ x : ℕ, x % 2 = 1 → 19 * D ≤ 2 * x → 2 * x ≤ 24 * D → x ∉ A)
    {v : ℕ} (hv : v ∈ A) (hvv : v ≤ 7 * D) (hv0 : 0 < v) (hve : v % 2 = 0) :
    ((A ∩ Icc (7 * D - v) (7 * D - 1)).filter (fun x => x % 2 = 1)).card ≤
      ((Icc (7 * D) (19 * D / 2 + v)).filter fun y => y ∉ A ∧ 30 * D - y ∉ A).card := by
  classical
  let E := (A ∩ Icc (7 * D - v) (7 * D - 1)).filter (fun x => x % 2 = 1)
  let H := (Icc (7 * D) (19 * D / 2 + v)).filter fun y => y ∉ A ∧ 30 * D - y ∉ A
  have hbound := hsmall v hv hvv hve
  have hcharge (y : ℕ) (hy : y ∈ E) : ∃ z ∈ H, z ≡ y [MOD v] := by
    obtain ⟨hyA, hyodd⟩ := mem_filter.mp hy
    obtain ⟨hyA, hyI⟩ := mem_inter.mp hyA
    obtain ⟨hyl, hyu⟩ := mem_Icc.mp hyI
    let T := A.filter fun x => x ≤ 19 * D / 2 ∧ x % v = y % v
    have hyT : y ∈ T := mem_filter.mpr ⟨hyA, by omega, rfl⟩
    let x := T.max' ⟨y, hyT⟩
    have hyx : y ≤ x := T.le_max' _ hyT
    have hx : x ∈ T := T.max'_mem _
    obtain ⟨hxA, hxu, hmod⟩ := mem_filter.mp hx
    have hxodd : x % 2 = 1 :=
      Eq.trans ((show x ≡ y [MOD v] from hmod).of_dvd (Nat.dvd_of_mod_eq_zero hve)) hyodd
    have hnext : x + v ∉ A := by
      intro h
      by_cases hcut : x + v ≤ 19 * D / 2
      · have hm : x + v ∈ T := mem_filter.mpr ⟨h, hcut, by rw [Nat.add_mod_right, hmod]⟩
        have hmax : x + v ≤ x := T.le_max' _ hm
        omega
      exact hterminal (x + v) (by omega) (by omega) (by omega) h
    refine ⟨x + v, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hnext,
      nine_partner ha hxA hv (by omega) (by omega)⟩, ?_⟩
    exact (Nat.add_mod_right x v).trans hmod
  choose! f hf hmod using hcharge
  refine card_le_card_of_injOn f (fun x hx => hf x hx) ?_
  intro x hx y hy heq
  have hxy : x ≡ y [MOD v] := (hmod x hx).symm.trans (heq.symm ▸ hmod y hy)
  obtain ⟨hxl, hxu⟩ := mem_Icc.mp (mem_inter.mp (mem_filter.mp hx).1).2
  obtain ⟨hyl, hyu⟩ := mem_Icc.mp (mem_inter.mp (mem_filter.mp hy).1).2
  exact hxy.eq_of_abs_lt (abs_lt.mpr ⟨by omega, by omega⟩)

end Erdos361.Reciprocal
