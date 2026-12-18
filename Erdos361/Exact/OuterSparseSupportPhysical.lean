module

public import Erdos361.Exact.OuterSparseSupportWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Excluding an accessible top support of three or four classes -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The cheaper reserve is either sparse or available for both words. -/
noncomputable def outerSparseBound (j d : ℕ) (s : ℝ) : ℝ :=
  max (j * s / 2)
    (j * s - outerSparseRate j d / (1 + 2 * outerSparseRate j d / j))

/-- An accessible least-deficit nonzero label forces a loss at the top
of the prefix, up to one rounding unit per label. -/
theorem outer_sparse_physical {S : AddSubmonoid ℕ} {n x d : ℕ}
    {s : ℝ} {P : Finset (ZMod d)} {a : ZMod d} (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hn : n ∉ S) (hx : 0 < x) (hxS : x ∈ S) (hxmin : ∀ z ∈ S, 0 < z → x ≤ z)
    (hdx : d ∣ x) (hdn : ¬ d ∣ n) (h8 : 8 ∣ n) (hj : 3 ≤ P.card)
    (hP : IsTopLabelSupport P S ⌊s * n⌋₊) (ha : a ∈ P.erase 0)
    (hcheap : ∀ u ∈ P.erase 0, topLabelDeficit S ⌊s * n⌋₊ d a ≤ topLabelDeficit S ⌊s * n⌋₊ d u)
    (haccess : ∃ t : ℕ, t • a = (n : ZMod d)) :
    (d : ℝ) * semigroupPrefixCard S ⌊s * n⌋₊ ≤
      n * outerSparseBound P.card d s + (P.card : ℝ) * d := by
  classical
  let E := ⌊s * n⌋₊
  let j := P.card
  let Y := topLabelDeficit S E d
  let H := ∑ r ∈ P, Y r
  have : NeZero d := ⟨by omega⟩
  have hj3 : 3 ≤ j := hj
  have h0P : 0 ∈ P := (hP 0).mpr (Or.inl rfl)
  have ha0 := (Finset.mem_erase.mp ha).1
  have haP := (Finset.mem_erase.mp ha).2
  let Q := (P.erase 0).erase a
  have hQ : Q.card = j - 2 := by
    simp only [Q, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem h0P, j]
    omega
  obtain ⟨b, hb, hmin⟩ := Q.exists_min_image Y (Finset.card_pos.mp (by omega))
  have hbP0 := (Finset.mem_erase.mp hb).2
  have hb0 := (Finset.mem_erase.mp hbP0).1
  have hbA := (Finset.mem_erase.mp hb).1
  have hab : Y a ≤ Y b := hcheap _ hbP0
  let r := if Y 0 ≤ Y a then (0 : ZMod d) else a
  have hr : r = 0 ∨ r = a := by dsimp [r]; split <;> simp
  have hrmin (u : ZMod d) (hu : u ∈ P) : Y r ≤ Y u := by
    by_cases hu0 : u = 0
    · subst u
      dsimp [r]; split <;> omega
    · have h := hcheap u (Finset.mem_erase.mpr ⟨hu0, hu⟩)
      change Y a ≤ Y u at h
      dsimp [r]; split <;> omega
  have hR : j * Y r ≤ H := by
    simpa [j, H] using Finset.sum_le_sum (s := P) (f := fun _ => Y r) hrmin
  have hrest : Y a + (j - 2) * Y b ≤ H := by
    have hsum : (j - 2) * Y b ≤ ∑ u ∈ Q, Y u := by
      simpa only [Finset.sum_const, smul_eq_mul, hQ] using
        Finset.sum_le_sum (s := Q) (f := fun _ => Y b) hmin
    have hsa := Finset.sum_erase_add (P.erase 0) Y ha
    have hs0 := Finset.sum_erase_add P Y h0P
    change (∑ u ∈ Q, Y u) + Y a = _ at hsa
    change _ = H at hs0
    omega
  have hsum := sum_topLabelDeficit_add (by omega : 0 < d) hP
  change H + d * semigroupPrefixCard S E = j * (E + d) at hsum
  have hsumR : (H : ℝ) + d * semigroupPrefixCard S E = j * ((E : ℝ) + d) := by exact_mod_cast hsum
  have hE : (E : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg _))
  have hscale := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α := ℝ) j)
  by_cases hden : 2 * Y r ≤ E
  case neg =>
    have hRH : (j : ℝ) * Y r ≤ H := by exact_mod_cast hR
    have h' : (E : ℝ) ≤ 2 * Y r := by exact_mod_cast (le_of_not_ge hden)
    have hlow : j * s / 2 ≤ outerSparseBound j d s := le_max_left _ _
    change (d : ℝ) * semigroupPrefixCard S E ≤
      n * outerSparseBound j d s + (j : ℝ) * d
    linarith only [hsumR, hscale, hRH, mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg n)]
  obtain ⟨t, ht⟩ := haccess
  have hres : ∃ t' : ℕ, t' • a = (n : ZMod d) - (r + r) := by
    rcases hr with hr | hr
    · exact ⟨t, by simpa [hr] using ht⟩
    · let v : ZMod d := (t : ZMod d) - 2
      refine ⟨v.val, ?_⟩
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, hr, ← ht, nsmul_eq_mul]
      dsimp [v]
      ring
  have haOcc := ((hP a).mp haP).resolve_left ha0
  have hfirst := outer_sparse_single (by omega) hdx hx hxS hxmin hn
    hden haOcc h8 hdn hr ⟨t, ht⟩ hres
  let D : Finset (ZMod d) := {0, a, b}
  have hzero : 0 ∈ D := by simp [D]
  have hA : a ∈ D := by simp [D]
  have hthree : 3 ≤ D.card := by
    simp [D, ha0.symm, hb0.symm, hbA.symm]
  have hcl : (n : ZMod d) - (r + r) ∈ AddSubgroup.closure (D : Set (ZMod d)) := by
    obtain ⟨t', ht'⟩ := hres
    rw [← ht']
    exact (AddSubgroup.closure _).nsmul_mem (AddSubgroup.subset_closure hA) _
  have hsecond := lt_half_word_topLabelReserve_of_notMem hd hdx hx hxS hxmin hn hden hzero hthree
    (Y := Y b) (fun u hu => by
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> subst u
      · exact Or.inl rfl
      · exact Or.inr ⟨haOcc, hab⟩
      · exact Or.inr ⟨((hP b).mp (Finset.mem_erase.mp hbP0).2).resolve_left hb0, le_rfl⟩) hcl
  have hbudget := outer_sparse_budget hd (by omega) hR hrest hfirst.le hsecond.le
  have hhigh : j * s - outerSparseRate j d / (1 + 2 * outerSparseRate j d / j) ≤
      outerSparseBound j d s := le_max_right _ _
  change (d : ℝ) * semigroupPrefixCard S E ≤
    n * outerSparseBound j d s + (j : ℝ) * d
  linarith only [hsumR, hscale, hbudget, mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg n)]

end Erdos361.Reciprocal
