module

public import Erdos361.UpperBound.Outer.Bands.Statement
import Erdos361.UpperBound.Outer.Bands.PhysicalTrim
import Erdos361.UpperBound.Outer.Bands.ScalarAssembly
import Erdos361.UpperBound.Outer.Bands.TopReservePhysical
import Erdos361.UpperBound.Outer.Dense
import Erdos361.Certificates.BandsScalar.RankMain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The reciprocal scalar bands from 18 to 224 -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.BandsScalar (real)

/-- Every cutoff in a scalar band from 18 through 224 satisfies the
semigroup upper bound. -/
theorem semigroupUpperOnBand_of_scalar {k : ℕ} (hk : 18 ≤ k) (hk' : k ≤ 224) :
    SemigroupUpperOnBand k := by
  classical
  intro s hs hs' ε hε
  obtain ⟨w⟩ := Certificates.BandsScalar.scalarBandWitness hk hk'
  let P := Certificates.BandsScalar.profileSmall w.profile
  let L := Certificates.BandsScalar.profileLarge w.profile
  let C := real w.fixedLarge.cap
  let A := min (real w.diverging.trim) (real w.fixedLarge.trim)
  let θ : ℝ := if k < 28 then 3/2 else 1
  have hθ : real (Certificates.BandsScalar.trimTheta k) = θ :=
    Certificates.BandsScalar.real_trimTheta k
  have htrimAt (b) (hb : b ∈ w.branches) :
      ∀ᶠ n : ℕ in atTop, ∀ (S : AddSubmonoid ℕ) (x : ℕ), n ∉ S → x ∈ S → 0 < x →
        (∀ y ∈ S, 0 < y → x ≤ y) →
        n*(lowCutoffCandidate s n + ε) < (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ) →
          (x : ℝ)/n ≤ real b.trim := by
    obtain ⟨hlo, hhi⟩ := w.trimRange b hb
    obtain ⟨hθlo, hq⟩ := w.trimBounds b hb
    rw [hθ] at hθlo hq
    exact bandTrim_eventually hk hs hs' hε hlo hhi hθlo (by linarith)
  have hP (h : ℕ) : 0 ≤ P h := by
    unfold P Certificates.BandsScalar.profileSmall real
    exact_mod_cast (w.profile.atArity h).1.val_nonneg
  have hL := (w.branchTrace w.diverging w.divergingMem).largeFloor
  have hC : 0 ≤ C := by unfold C real; exact_mod_cast w.fixedLarge.cap.val_nonneg
  have hcover {b : Certificates.BandsScalar.Branch} (hb : b ∈ w.branches)
      (hA : A ≤ real b.trim) : ScalarCover k A P L (real b.cap) (real b.strip) :=
    fun _ _ hpos ha hmodel => (Certificates.BandsScalar.data_branch_rows_lt w.dataMem hb (by omega)
      hpos (ha.trans hA) (w.branchTrace b hb) hmodel).le
  have hcovLarge := hcover w.divergingMem (min_le_left _ _)
  rw [w.divergingCap, w.divergingStrip] at hcovLarge
  have hcovFixed := hcover w.fixedLargeMem (min_le_right _ _)
  rw [w.fixedLargeStrip] at hcovFixed
  have hjoin : 0 < bandJoin k := by unfold bandJoin bandBaseline; positivity
  obtain ⟨D, hD⟩ := exists_nat_gt (3*bandJoin k/ε)
  have hD0 : 0 < D := by
    have h : (0 : ℝ) < D := (by positivity : 0 < 3*bandJoin k/ε).trans hD
    exact_mod_cast h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  have hsmallError : bandJoin k/D ≤ ε/3 := by
    rw [div_le_iff₀ hD']
    have h := (div_lt_iff₀ hε).mp hD
    linarith
  have hbigN : ∀ᶠ n : ℕ in atTop, max (8/ε) (3*((D : ℝ)+1)/ε) ≤ (n : ℝ) :=
    (eventually_ge_atTop ⌈max (8/ε) (3*((D : ℝ)+1)/ε)⌉₊).mono fun _ hn =>
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [← eventually_atTop]
  filter_upwards [htrimAt w.diverging w.divergingMem, htrimAt w.fixedLarge w.fixedLargeMem,
    hbigN, eventually_gt_atTop 0] with n htrimLarge htrimFixed hn hn0
  intro S hmiss
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hexc : 8 ≤ (n : ℝ)*ε := by
    have h := (le_max_left _ _).trans hn
    rwa [div_le_iff₀ hε] at h
  have herr : (n : ℝ)*(bandJoin k/D) + D + 1 ≤ n*ε := by
    have h := (le_max_right _ _).trans hn
    rw [div_le_iff₀ hε] at h
    linarith [mul_le_mul_of_nonneg_left hsmallError hnR.le]
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hkR : (18 : ℝ) ≤ k := by exact_mod_cast hk
  have hs2 : s ≤ 1/2 := hs'.trans ((one_div_le_one_div_of_le (by norm_num) hkR).trans (by norm_num))
  by_contra! hbad
  by_cases hdiv : ∀ i, 0 < i → i ≤ k+1 → i ∣ n
  swap
  · push Not at hdiv
    obtain ⟨q, hq, hqk, hqd⟩ := hdiv
    have hqs : ((q : ℝ)-1)*s ≤ 1 := by
      have hqR : (q : ℝ) ≤ k+1 := by exact_mod_cast hqk
      have h := mul_le_mul_of_nonneg_right (show (q : ℝ)-1 ≤ k by linarith) hs0.le
      have h₁ := (le_div_iff₀ (show 0 < (k : ℝ) by positivity)).mp hs'
      nlinarith
    have h := semigroupPrefixCard_le_of_not_dvd hs0 hs2 hq hqd hqs hmiss
    linarith
  have hpos : 0 < semigroupPrefixCard S ⌊s*n⌋₊ := by
    have h := bandBase_le_lowCutoffCandidate (by omega : 1 ≤ k) hs hs' hs2 n
    have hB₀ : 0 < bandBaseline k := by unfold bandBaseline; positivity
    have hbase : 0 < bandBase k s := hB₀.trans_le (le_max_left _ _)
    have hc := (mul_pos hnR (show 0 < lowCutoffCandidate s n+ε by linarith)).trans hbad
    exact_mod_cast hc
  let T := (Finset.Icc 1 ⌊s*n⌋₊).filter (· ∈ S)
  have hT : T.Nonempty := Finset.card_pos.mp hpos
  let x := T.min' hT
  obtain ⟨hxI, hxS⟩ := Finset.mem_filter.mp (T.min'_mem hT)
  obtain ⟨hx, hxE⟩ := Finset.mem_Icc.mp hxI
  have hmin (y : ℕ) (hyS : y ∈ S) (hy : 0 < y) : x ≤ y := by
    by_cases h : y ≤ ⌊s*n⌋₊
    · exact T.min'_le y (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy,h⟩, hyS⟩)
    · omega
  have hA : (x : ℝ)/n ≤ A := le_min (htrimLarge S x hmiss hxS hx hmin hbad)
    (htrimFixed S x hmiss hxS hx hmin hbad)
  by_cases hsparse : SparsePhases S n x ⌊s*n⌋₊ (2*k-2)
  swap
  · have h := semigroupPrefixCard_le_of_not_sparsePhases (by omega : 5 ≤ k) hs hs' hmiss hxS hx hxE
      hdiv hsparse
    linarith
  have hfix (d : ℕ) (hdx : d ∣ x) (hdn : ¬ d ∣ n) (hd : 0 < d)
      (_ : 2*k-2 ≤ d) (_ : d ≤ D) :
      let j := (projectedBandRow S x ⌊s*n⌋₊ d).card
      1 ≤ j → k*(j-1)+2 ≤ d →
      (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ) ≤ n*lowCutoffCandidate s n + 8 ∨ (j : ℝ)/d ≤ C := by
    intro j hj hrank
    by_cases hj₂ : j ≤ 2
    · have h := semigroupPrefixCard_le_of_twoProjectedClasses (by omega) hs hs' hmiss hxS hx hmin hdx
        hd hdn hdiv hj₂
      exact Or.inl (by linarith)
    by_cases hfew : j = 3 ∨ (j = 4 ∧ 3*d ≤ 10*k)
    · have hsmall : j = 3 ∨ (j = 4 ∧ 11 ≤ k ∧ 3*d ≤ 10*k) := by
        rcases hfew with h | ⟨h,h'⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, by omega, h'⟩
      exact Or.inl (semigroupPrefixCard_le_of_smallTopReserve (by omega) hs hs' hmiss hx hxS hmin
        hdx hdn hdiv hrank hsmall)
    exact Or.inr (w.fixedLargeRank hdiv hdn hd (by omega) (by omega) hrank)
  have h := semigroupPrefixCard_le_of_scalar_covers (by omega) hs hs' hn0 hx hxS hmin hmiss hD0 hdiv
    hsparse hA hP hL hC
    (fun _ _ _ hh hd dm hj hj' hr => (w.ownRanks hh hdiv dm hd hj' hr).1 hj)
    (fun _ _ _ hh hd dm hj hj' hr => (w.ownRanks hh hdiv dm hd hj' hr).2 hj)
    hfix hcovLarge hcovFixed
  have hεall : max (8 : ℝ) (n*(bandJoin k/D)+D+1) ≤ n*ε := max_le hexc herr
  linarith

end Erdos361
