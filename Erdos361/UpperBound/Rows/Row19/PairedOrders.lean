module

public import Erdos361.UpperBound.Rows.Row19.PairedSmall
import Erdos361.Certificates.T4Exclusion.Cover
import Mathlib.Tactic.IntervalCases

/-! # The exceptional orders of the `3/11` paired cap

With two copies of each cutoff, an allowed pair fits the cap `3/11` except at orders where it
leaves less than one fiber of holes: the conductor orders, the literal conductor orders 18, 25
and 27, and the receiver orders 39 and 51. Ranks 5 at order 16, 7 at order 24, 9 at order 32,
10 at order 36 and 11 at order 40 are excluded literally. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row19

/-- The target of a multiple of `420` at a quotient order `e` that does not divide it. -/
private theorem target_cast {e n : ℕ} : (n : ZMod e) = ((n % e : ℕ) : ZMod e) :=
  (ZMod.natCast_mod n e).symm

/-- **Literal exclusion.** No allowed pair of rank nine exists at order 32. -/
theorem not_halfWordPair_thirtyTwo : ¬ HalfWordPair 32 2 420 9 := by
  rintro ⟨n, hd, hen, U, V, h0, hUV, hmiss, hlow, hup, hk⟩
  simp only [Fin.sum_univ_two] at hmiss hlow hup
  have hev : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans hd)
  simp only [halfWordFixedPointCorrection, show ¬ Odd 32 by decide, hev, ↓reduceIte] at hup
  rw [target_cast] at hmiss
  exact hmiss (Certificates.T4Exclusion.order32_hits
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) h0 hUV hk (by omega) hup)

/-- **Literal exclusion.** No allowed pair of rank ten exists at order 36. -/
theorem not_halfWordPair_thirtySix : ¬ HalfWordPair 36 2 420 10 := by
  rintro ⟨n, hd, hen, U, V, h0, hUV, hmiss, hlow, hup, hk⟩
  simp only [Fin.sum_univ_two] at hmiss hlow hup
  have hev : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans hd)
  simp only [halfWordFixedPointCorrection, show ¬ Odd 36 by decide, hev, ↓reduceIte] at hup
  rw [target_cast] at hmiss
  exact hmiss (Certificates.T4Exclusion.order36_hits
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) h0 hUV hk (by omega) hup)

/-- **Literal exclusion.** No allowed pair of rank eleven exists at order 40. -/
theorem not_halfWordPair_forty : ¬ HalfWordPair 40 2 420 11 := by
  rintro ⟨n, hd, hen, U, V, h0, hUV, hmiss, hlow, hup, hk⟩
  simp only [Fin.sum_univ_two] at hmiss hlow hup
  have hev : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans hd)
  simp only [halfWordFixedPointCorrection, show ¬ Odd 40 by decide, hev, ↓reduceIte] at hup
  rw [target_cast, show n % 40 = 20 by omega] at hmiss
  exact hmiss (Certificates.T4Exclusion.order40_hits h0 hUV hk (by omega) hup)

/-- **Orders.** With two copies of each cutoff, an allowed pair fits the cap `3/11`, or
leaves less than one fiber of holes at a conductor order, at a literal conductor order 18, 25
or 27, or at a receiver order 39 or 51. -/
theorem threeElevenPair_cases {e k : ℕ} (h : HalfWordPair e 2 420 k) :
    11 * k ≤ 3 * e ∨ (11 * k ≤ 3 * e + 11 ∧ (e ∈ lowGuards ∨ e ∈ ({18, 25, 27} : Finset ℕ) ∨
      e ∈ ({39, 51} : Finset ℕ))) := by
  obtain ⟨n, hd, hen, hk2, hb⟩ := h.bound
  have hf := one_le_fixedPointCorrection (e := e) hd
  by_cases he : 55 ≤ e
  · left
    omega
  have hcap (k₀ : ℕ) (hle : k ≤ k₀) (hk₀ : 11 * (k₀ - 1) ≤ 3 * e)
      (hex : ¬ HalfWordPair e 2 420 k₀) : 11 * k ≤ 3 * e := by
    rcases (by omega : k + 1 ≤ k₀ ∨ k = k₀) with hk | rfl
    · omega
    · exact absurd h hex
  by_cases h16 : e = 16
  · subst h16
    exact Or.inl (hcap 5 (by omega) (by norm_num) not_halfWordPair_sixteen)
  by_cases h24 : e = 24
  · subst h24
    exact Or.inl (hcap 7 (by omega) (by norm_num) not_halfWordPair_twentyFour)
  by_cases h32 : e = 32
  · subst h32
    exact Or.inl (hcap 9 (by omega) (by norm_num) not_halfWordPair_thirtyTwo)
  by_cases h36 : e = 36
  · subst h36
    exact Or.inl (hcap 10 (by omega) (by norm_num) not_halfWordPair_thirtySix)
  by_cases h40 : e = 40
  · subst h40
    exact Or.inl (hcap 11 (by omega) (by norm_num) not_halfWordPair_forty)
  interval_cases e <;>
    first
    | (left; omega)
    | (right; exact ⟨by omega, by decide⟩)

end Erdos361.Row19
