module

public import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
public import Erdos361.UpperBound.Outer.Bands.Statement
import Erdos361.UpperBound.Outer.Bands.Join
import Erdos361.UpperBound.Outer.Dense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Assembly with physical scalar rows

The trim is used at the original cutoff. The numerical cover is used at the
join, after taking the top projection of the original prefix. The finite
rounding errors are absorbed in the asymptotic error of the band statement. -/

@[expose] public section

namespace Erdos361

/-- A numerical scalar cover through a fixed upper bound on the normalized minimum. -/
def ScalarCover (k : ℕ) (A : ℝ) (P L : ℕ → ℝ) (C T : ℝ) : Prop :=
  ∀ (a : ℝ) (mass : ℕ → ℝ), 0 < a → a ≤ A → ScalarRowModel k a P L C T mass →
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ bandBaseline k

/-- Finite scalar model and cover at the clipped cutoff, with an explicit error
for the transition back to the original prefix. -/
theorem semigroupPrefixCard_le_of_scalarModel {S : AddSubmonoid ℕ} {k n x D : ℕ}
    {s A : ℝ} (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hA : (x : ℝ)/n ≤ A) {P L : ℕ → ℝ} {C T : ℝ} (hcover : ScalarCover k A P L C T)
    (hmodel : ScalarRowModel k ((x : ℝ)/n) P L C T
      (correctedBandRowMass S k n x ⌊min s (bandJoin k)*n⌋₊ D)) :
    (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ) ≤ n*bandBase k s + n*(bandJoin k/D) + D + 1 := by
  let E := ⌊min s (bandJoin k)*n⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : E ≤ ⌊bandJoin k*n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have hsum := sum_bandRowMass_le_corrected (S := S) (k := k) (E := E) (D := D) hn hx
  have hB := hcover ((x : ℝ)/n) (correctedBandRowMass S k n x E D) (by positivity) hA hmodel
  dsimp only at hsum
  rw [sum_bandRowMass_eq hn hx hxS hmin hE] at hsum
  have hcount : (semigroupPrefixCard S E : ℝ)/n ≤ bandBaseline k + bandJoin k/D + (D : ℝ)/n :=
    hsum.trans (by linarith)
  rw [div_le_iff₀ hn', add_mul, add_mul, div_mul_cancel₀ _ hn'.ne'] at hcount
  have hclip : (semigroupPrefixCard S ⌊min s (bandJoin k)*n⌋₊ : ℝ) ≤
      n*bandBaseline k + (n*(bandJoin k/D) + D) := by
    change (semigroupPrefixCard S E : ℝ) ≤ _
    linarith
  linarith [semigroupPrefixCard_le_of_join_clip S hclip]

/-- The two scalar covers close the sparse branch once the original prefix obeys
the trim and its bounded top projections obey the fixed top cap. -/
theorem semigroupPrefixCard_le_of_scalar_covers {S : AddSubmonoid ℕ} {k n x D : ℕ}
    {s A C : ℝ} {P L : ℕ → ℝ}
    (hk : 10 ≤ k) (hs : 1/((k : ℝ)+1) ≤ s) (hs' : s ≤ 1/(k : ℝ))
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hmiss : n ∉ S) (hD : 1 ≤ D) (hdiv : ∀ i, 0 < i → i ≤ k+1 → i ∣ n)
    (hsparse : SparsePhases S n x ⌊s*n⌋₊ (2*k-2)) (hA : (x : ℝ)/n ≤ A)
    (hP : ∀ h, 0 ≤ P h) (hL : ∀ h, 0 ≤ L h ∧ 1 / (h : ℝ) ≤ L h) (hC : 0 ≤ C)
    (hsmall : ∀ h d j : ℕ, k ≤ h → 0 < d → ¬ d ∣ n → d < 2*k-2 → 1 ≤ j →
      h * (j - 1) + 2 ≤ d → (j : ℝ) / d ≤ P h)
    (hlarge : ∀ h d j : ℕ, k ≤ h → 0 < d → ¬ d ∣ n → 2*k-2 ≤ d → 1 ≤ j →
      h * (j - 1) + 2 ≤ d → (j : ℝ) / d ≤ L h)
    (hfixed : ∀ d, d ∣ x → ¬ d ∣ n → 0 < d → 2*k-2 ≤ d → d ≤ D →
      let j := (projectedBandRow S x ⌊s*n⌋₊ d).card
      1 ≤ j → k*(j-1)+2 ≤ d →
        (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ) ≤ n*lowCutoffCandidate s n + 8 ∨ (j : ℝ)/d ≤ C)
    (hcoverLarge : ScalarCover k A P L (1/(k : ℝ)) 1) (hcoverFixed : ScalarCover k A P L C C) :
    (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ) ≤
      n*lowCutoffCandidate s n + max 8 (n*(bandJoin k/D) + D + 1) := by
  let E₀ := ⌊s*n⌋₊
  let E := ⌊min s (bandJoin k)*n⌋₊
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hk0 : 0 < k := by omega
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hs2 : s ≤ 1/2 := hs'.trans ((one_div_le_one_div_of_le (by norm_num) hkR).trans (by norm_num))
  have hBL := bandBase_le_lowCutoffCandidate (by omega : 1 ≤ k) hs hs' hs2 n
  have hBLE := mul_le_mul_of_nonneg_left hBL (Nat.cast_nonneg (α := ℝ) n)
  have hE : E ≤ ⌊bandJoin k*n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have hE₀ : E ≤ E₀ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  obtain ⟨d, hdx, hdn, hd, hj, hrank⟩ := exists_pureRowRank hmiss hxS hx hk0
    (topWord_budget hk0 hn hx hs0.le hs')
  rcases lt_or_ge d (2*k-2) with hdJ | hdJ
  · exact (semigroupPrefixCard_le_of_smallTopRank hk hs hs' hmiss hxS hx hmin hdiv hd hdx hdn
        hdJ hrank).trans (add_le_add_right ((by norm_num : (6 : ℝ) ≤ 8).trans (le_max_left _ _)) _)
  have finish {P₀ T₀ : ℝ} (hcover : ScalarCover k A P L P₀ T₀)
      (hmodel : ScalarRowModel k ((x : ℝ)/n) P L P₀ T₀ (correctedBandRowMass S k n x E D)) :
      (semigroupPrefixCard S E₀ : ℝ) ≤ n*lowCutoffCandidate s n +
        max 8 (n*(bandJoin k/D) + D + 1) := by
    have h := semigroupPrefixCard_le_of_scalarModel hn hx hxS hmin hA hcover hmodel
    linarith [le_max_right (8 : ℝ) (n*(bandJoin k/D) + D + 1)]
  rcases le_or_gt D d with hdD | hdD
  · obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_large hk0 hn hx hxS hmin hD hdx hdD hE₀ hE hj hrank
    exact finish hcoverLarge (scalarRowModel_of_physical hk0 hn hx hxS hmin hmiss hD hE hE₀ hsparse
      hP hL hsmall hlarge (by positivity) (by norm_num) hcap hstrip)
  · rcases hfixed d hdx hdn hd hdJ hdD.le hj hrank with hbound | hfixed'
    · exact hbound.trans (add_le_add_right (le_max_left _ _) _)
    obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_fixed hn hx hxS hmin hd hdx hdD.le hE₀ hE hfixed'
    exact finish hcoverFixed (scalarRowModel_of_physical hk0 hn hx hxS hmin hmiss hD hE hE₀ hsparse
      hP hL hsmall hlarge hC hC (fun i => (hcap i).trans (le_add_of_nonneg_right (by positivity)))
      hstrip)

end Erdos361
