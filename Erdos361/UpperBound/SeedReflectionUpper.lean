module

public import Erdos361.Statement
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos361

/-- In the central interval, distinct integers paired by reflection about
$n/2$ cannot both belong to a subset-sum avoider. The midpoint occupies
one slot. Two extra slots suffice for all rounding errors. -/
theorem seedReflection_upper (c : ℝ) (n : ℕ) (hc : 1 / 2 ≤ c) (hu : c ≤ 1) :
    (maximumSizeReal c n : ℝ) ≤ maximumSizeReal (1 - c) n + (c - 1 / 2) * n + 2 := by
  classical
  let l := ⌊(1 - c) * n⌋₊
  let m := ⌊c * n⌋₊
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hl : (l : ℝ) ≤ (1 - c) * n := Nat.floor_le (mul_nonneg (by linarith) hn)
  have hm : (m : ℝ) ≤ c * n := Nat.floor_le (mul_nonneg (by linarith) hn)
  have hsum : l + m ≤ n := by
    exact_mod_cast (show (l : ℝ) + m ≤ n by linarith)
  have hmid : 2 * l ≤ n := by
    have h := mul_le_mul_of_nonneg_right hc hn
    exact_mod_cast (show 2 * (l : ℝ) ≤ n by linarith)
  have hnat : maximumSizeReal c n ≤ maximumSizeReal (1 - c) n + (n / 2 + 1 - l) := by
    unfold maximumSizeReal
    apply Finset.sup_le
    intro A hA
    obtain ⟨hsub, havoid⟩ := Finset.mem_filter.mp hA
    have hinter : A ⊆ Finset.Icc 1 m := Finset.mem_powerset.mp hsub
    let keep := fun x : ℕ => x ≤ l
    have hkeep : A.filter keep ⊆ Finset.Icc 1 l := by
      intro x hx
      obtain ⟨hxA, hxl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hinter hxA)).1, hxl⟩
    have hav : Avoids (A.filter keep) n := by
      intro B hB
      exact havoid B (Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp hB).trans (Finset.filter_subset _ _)))
    let slot (x : ℕ) := min x (n - x)
    let center := A.filter fun x => ¬ keep x
    have hmaps : Set.MapsTo slot center (Finset.Icc l (n / 2)) := by
      intro x hx
      obtain ⟨hxA, hxl⟩ := Finset.mem_filter.mp hx
      have hm' := (Finset.mem_Icc.mp (hinter hxA)).2
      change ¬ x ≤ l at hxl
      apply Finset.mem_Icc.mpr
      dsimp [slot]
      omega
    have hinj : (center : Set ℕ).InjOn slot := by
      intro x hx y hy heq
      obtain ⟨hxA, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, _⟩ := Finset.mem_filter.mp hy
      have hxm := (Finset.mem_Icc.mp (hinter hxA)).2
      have hym := (Finset.mem_Icc.mp (hinter hyA)).2
      by_contra hxy
      have hpair : ({x, y} : Finset ℕ) ⊆ A :=
        Finset.insert_subset hxA (Finset.singleton_subset_iff.mpr hyA)
      have havoid_pair := havoid {x, y} (Finset.mem_powerset.mpr hpair)
      have hsum_ne : x + y ≠ n := by simpa [hxy] using havoid_pair
      dsimp [slot] at heq
      omega
    rw [← Finset.card_filter_add_card_filter_not keep]
    apply Nat.add_le_add
    · exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hkeep, hav⟩)
    · simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn slot hmaps hinj
  have h' : maximumSizeReal c n + l ≤ maximumSizeReal (1 - c) n + n / 2 + 1 := by omega
  have hr : (maximumSizeReal c n : ℝ) + l ≤ maximumSizeReal (1 - c) n + (↑(n / 2) : ℝ) + 1 := by
    exact_mod_cast h'
  have hhalf : 2 * (↑(n / 2) : ℝ) ≤ n := by
    exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
  have hfloor : (1 - c) * n < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

end Erdos361
