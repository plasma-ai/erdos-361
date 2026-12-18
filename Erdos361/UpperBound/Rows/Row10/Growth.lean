module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.MiddleGamma
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Reciprocal.Normalization
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The growth range of the order-five comparison on multiples of six -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

private theorem lev_tail {S : AddSubmonoid ℕ} {B : Finset ℕ} {d L k m t : ℕ}
    (hd : 0 < d) (hzero : 0 ∈ B) (htop : L ∈ B) (hbounded : B ⊆ Finset.Icc 0 L)
    (hgcd : B.gcd id = 1) (hm : m = B.card - 2) (hcard : 3 ≤ B.card)
    (hB : ∀ x ∈ B, d * x ∈ S) (hsmall : k * m < L) (hlarge : L ≤ (k + 1) * m)
    (hdiv : d ∣ t) (hmargin : 2 * k * (d * L) ≤ t + d * (k * ((k + 1) * m + 2))) : t ∈ S := by
  let f : ℕ →+ ℕ :=
    { toFun := (d * ·)
      map_zero' := Nat.mul_zero d
      map_add' := Nat.mul_add d }
  have ht : d * (t / d) = t := Nat.mul_div_cancel' hdiv
  have hmargin' : 2 * (k * L) ≤ t / d + k * ((k + 1) * m + 2) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d * (2 * (k * L)) = 2 * k * (d * L) := by ring
      _ ≤ t + d * (k * ((k + 1) * m + 2)) := hmargin
      _ = d * (t / d + k * ((k + 1) * m + 2)) := by rw [Nat.mul_add d (t / d), ht]
  have hmem : t / d ∈ S.comap f := Reciprocal.mem_submonoid_of_lev_growth hzero htop
    hbounded hgcd hcard hB (hm ▸ hsmall) (hm ▸ hlarge) (hm ▸ hmargin')
  change d * (t / d) ∈ S at hmem
  rwa [ht] at hmem

private theorem lev_parameter_bounds {B : Finset ℕ} {L k m : ℕ}
    (hbounded : B ⊆ Finset.Icc 0 L) (hcard : 3 ≤ B.card) (hm : m = B.card - 2)
    (hk : k = (L - 1) / m) : 1 ≤ k ∧ k * m < L ∧ L ≤ (k + 1) * m := by
  have hB : B.card ≤ L + 1 := by simpa using Finset.card_le_card hbounded
  have hmpos : 0 < m := by omega
  have hsmall := Nat.div_mul_le_self (L - 1) m
  have hlarge := (Nat.div_lt_iff_lt_mul hmpos).mp (Nat.lt_succ_self ((L - 1) / m))
  have hone : 1 ≤ (L - 1) / m := (Nat.le_div_iff_mul_le hmpos).mpr (by omega)
  rw [← hk] at hsmall hlarge hone
  change L - 1 < (k + 1) * m at hlarge
  exact ⟨hone, by omega, by omega⟩

private theorem double_prefix_card {S : AddSubmonoid ℕ} {E n : ℕ}
    (hdiv : 6 ∣ n) (hmiss : n ∉ S) (hcut : 2 * E ≤ n)
    (hlarge : E < 4 * (semigroupPrefixCard S E - 1)) :
    3 * semigroupPrefixCard S E ≤ semigroupPrefixCard S (2 * E) + 1 := by
  classical
  let A := (Finset.Icc 1 E).filter (· ∈ S)
  change E < 4 * (A.card - 1) at hlarge
  have hcard : 2 ≤ A.card := by omega
  obtain ⟨d, L, B, hd, hpack, -, hLE, hzero, htop, hB, hgcd, hBcard, hscale⟩ :=
    Reciprocal.exists_gcd_normalization (A := A) (Finset.filter_subset _ _) hcard
  have hBmem (z : ℕ) (hz : z ∈ B) : d * z ∈ S := by
    by_cases hz0 : z = 0
    · simp [hz0]
    · exact (Finset.mem_filter.mp (hscale z hz hz0)).2
  let m := B.card - 2
  let k := (L - 1) / m
  have hm : m = A.card - 1 := by dsimp [m]; omega
  have hBcard' : 3 ≤ B.card := by omega
  obtain ⟨-, hsmall, hspan⟩ := lev_parameter_bounds hB hBcard' (show m = B.card - 2 from rfl)
    (show k = (L - 1) / m from rfl)
  have hpack' : A.card * d ≤ E := (Nat.le_div_iff_mul_le hd).mp hpack
  have hd4 : d < 4 := by
    by_contra! hge
    have := Nat.mul_le_mul_left A.card hge
    omega
  have hdn : d ∣ n := by
    apply dvd_trans _ hdiv
    interval_cases d <;> decide
  have hk3 : 3 ≤ k := by
    by_contra! hkle
    apply hmiss
    apply lev_tail (m := m) hd hzero htop hB hgcd rfl hBcard' hBmem hsmall hspan hdn
    rw [Nat.mul_assoc 2 k]
    have hleft : k * (d * L) ≤ n := (Nat.mul_le_mul (show k ≤ 2 by omega) hLE).trans hcut
    have hright : k * (d * L) ≤ d * (k * ((k + 1) * m + 2)) := by
      rw [show k * (d * L) = d * (k * L) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hspan.trans (by omega)))
    omega
  have hd1 : d = 1 := by
    by_contra hne
    have hdm : 2 ≤ d := by omega
    have hkL : 3 * m < L := (Nat.mul_le_mul_right _ hk3).trans_lt hsmall
    have hle : 2 * (3 * m) ≤ d * L := Nat.mul_le_mul hdm hkL.le
    omega
  have hBmem' : ∀ z ∈ B, z ∈ S := by simpa [hd1] using hBmem
  have hE : L ≤ E := by simpa [hd1] using hLE
  have hmin : 2 * m + 1 ≤ L := by
    have := (Nat.mul_le_mul_right _ hk3).trans_lt hsmall
    omega
  have hgrowth := Reciprocal.lev_growth hzero htop hB hgcd hBcard' 1
  have hfirst : Reciprocal.repeatedSumset B 1 = B := by simp [Reciprocal.repeatedSumset]
  rw [hfirst] at hgrowth
  change B.card + min L (2 * m + 1) ≤ (Reciprocal.repeatedSumset B 2).card at hgrowth
  rw [min_eq_right hmin] at hgrowth
  let C := (Finset.Icc 1 (2 * E)).filter (· ∈ S)
  have hsub : Reciprocal.repeatedSumset B 2 ⊆ insert 0 C := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    have hzE := (Finset.mem_Icc.mp (Reciprocal.repeatedSumset_subset_Icc hB 2 hz)).2
    obtain ⟨zs, -, hzs, rfl⟩ := Reciprocal.mem_repeatedSumset.mp hz
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, S.list_sum_mem (fun x hx => hBmem' x (hzs x hx))⟩)
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [C])] at hcount
  change 3 * A.card ≤ C.card + 1
  omega

private theorem all_dvd_four_of_dense_short_prefix {S : AddSubmonoid ℕ} {E n : ℕ}
    (hdiv : 6 ∣ n) (hmiss : n ∉ S) (hquarter : n ≤ 4 * E + 3) (hthird : 3 * E ≤ n)
    (hlarge : E < 5 * (semigroupPrefixCard S E - 1))
    (haffine : 8 * E < 20 * (semigroupPrefixCard S E - 1) + n) :
    ∀ z ∈ S, 4 ∣ z ∨ 2 * z > n - n / 4 := by
  classical
  let A := (Finset.Icc 1 E).filter (· ∈ S)
  change E < 5 * (A.card - 1) at hlarge
  change 8 * E < 20 * (A.card - 1) + n at haffine
  have hcard : 2 ≤ A.card := by omega
  obtain ⟨d, L, B, hd, hpack, -, hLE, hzero, htop, hB, hgcd, hBcard, hscale⟩ :=
    Reciprocal.exists_gcd_normalization (A := A) (Finset.filter_subset _ _) hcard
  have hBmem (z : ℕ) (hz : z ∈ B) : d * z ∈ S := by
    by_cases hz0 : z = 0
    · simp [hz0]
    · exact (Finset.mem_filter.mp (hscale z hz hz0)).2
  let m := B.card - 2
  let k := (L - 1) / m
  have hm : m = A.card - 1 := by dsimp [m]; omega
  have hBcard' : 3 ≤ B.card := by omega
  obtain ⟨hkpos, hsmall, hspan⟩ := lev_parameter_bounds hB hBcard' (show m = B.card - 2 from rfl)
    (show k = (L - 1) / m from rfl)
  have hpack' : A.card * d ≤ E := (Nat.le_div_iff_mul_le hd).mp hpack
  have hd5 : d < 5 := by
    by_contra! hge
    have := Nat.mul_le_mul_left A.card hge
    omega
  have hk5 : k < 5 := by
    by_contra! hge
    have := (Nat.mul_le_mul_right m hge).trans_lt hsmall
    have := Nat.le_mul_of_pos_left L hd
    omega
  have hnd : ¬ d ∣ n := by
    intro hdn
    apply hmiss
    apply lev_tail (m := m) hd hzero htop hB hgcd rfl hBcard' hBmem hsmall hspan hdn
    rcases le_or_gt k 3 with hk3 | hk4
    · rw [Nat.mul_assoc 2 k]
      have hleft : k * (d * L) ≤ n := (Nat.mul_le_mul hk3 hLE).trans hthird
      have hright : k * (d * L) ≤ d * (k * ((k + 1) * m + 2)) := by
        rw [show k * (d * L) = d * (k * L) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hspan.trans (by omega)))
      omega
    · have hk : k = 4 := by omega
      have hm' := Nat.le_mul_of_pos_left m hd
      rw [hk]
      have he : d * (4 * ((4 + 1) * m + 2)) = 20 * (d * m) + 8 * d := by ring
      rw [he]
      omega
  have hd4 : d = 4 := by
    by_contra hne
    apply hnd
    apply dvd_trans _ hdiv
    interval_cases d <;> first | contradiction | decide
  subst d
  have hk1 : k = 1 := by
    have hklt : k < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by omega)
    omega
  have htail (z : ℕ) (hz : 4 ∣ z) (hzlarge : n / 4 ≤ z) : z ∈ S := by
    apply lev_tail (m := m) hd hzero htop hB hgcd rfl hBcard' hBmem hsmall hspan hz
    rw [hk1]
    omega
  have hn2 : n % 4 = 2 := by omega
  intro z hz
  by_contra! hbad
  obtain ⟨hz4, hzle⟩ := hbad
  apply hmiss
  by_cases hz2 : z % 4 = 2
  · have hc : n - z ∈ S := htail _ (by omega) (by omega)
    simpa [Nat.add_sub_of_le (show z ≤ n by omega)] using S.add_mem hz hc
  · have hc : n - (z + z) ∈ S := htail _ (by omega) (by omega)
    simpa [Nat.add_sub_of_le (show z + z ≤ n by omega)] using S.add_mem (S.add_mem hz hz) hc

private theorem prefix_card_le_of_dvd_four {S : AddSubmonoid ℕ} {E : ℕ}
    (h : ∀ z ∈ S, z ≤ E → 4 ∣ z) : 4 * semigroupPrefixCard S E ≤ E := by
  classical
  let A := (Finset.Icc 1 E).filter (· ∈ S)
  have hinj : A.card ≤ (Finset.Icc 1 (E / 4)).card := by
    apply Finset.card_le_card_of_injOn (· / 4)
    · intro z hz
      obtain ⟨hzE, hzS⟩ := Finset.mem_filter.mp (show z ∈ A from hz)
      have hz' := Finset.mem_Icc.mp hzE
      have hdvd := h z hzS hz'.2
      have := Nat.mul_div_cancel' hdvd
      change z / 4 ∈ Finset.Icc 1 (E / 4)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro z hz z' hz' heq
      obtain ⟨hzE, hzS⟩ := Finset.mem_filter.mp (show z ∈ A from hz)
      obtain ⟨hzE', hzS'⟩ := Finset.mem_filter.mp (show z' ∈ A from hz')
      have := h z hzS (Finset.mem_Icc.mp hzE).2
      have := h z' hzS' (Finset.mem_Icc.mp hzE').2
      change z / 4 = z' / 4 at heq
      omega
  simp only [Nat.card_Icc, add_tsub_cancel_right] at hinj
  change 4 * A.card ≤ E
  omega

/-- The growth argument proves the order-five bound through cutoff `3/8` at every minimum scale. -/
theorem row10_growth_scaled {s : ℝ} (hslo : 1 / 3 ≤ s) (hshi : s ≤ 3 / 8) :
    ScaledPrefixBound 6 s (2 / 5 * s - 1 / 20) 0 s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ _ _ hexcess
  let t := 1 - 2 * s
  have hs0 : 0 ≤ s := by linarith
  have htlo : 1 / 4 ≤ t := by dsimp [t]; linarith
  have hthi : t ≤ 1 / 3 := by dsimp [t]; linarith
  have hpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hshift (z : ℝ) : Tendsto (fun n => prefixDensity (S n) n z - 1 / (n : ℝ)) U (𝓝 (P z)) := by
    simpa only [sub_zero] using (hP.tendsto z).sub hone
  have hbig : ∀ᶠ n in (U : Filter ℕ),
      ⌊s * ((n : ℕ) : ℝ)⌋₊ < 4 * (semigroupPrefixCard (S n) ⌊s * n⌋₊ - 1) := by
    filter_upwards [(hshift s).eventually (lt_mem_nhds (show s / 4 < P s by linarith)), hpos]
      with n hn hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    simp only [prefixDensity, ← sub_div] at hn
    have h' := (lt_div_iff₀ hnR).mp hn
    have hE : (⌊s * n⌋₊ : ℝ) ≤ s * n := Nat.floor_le (by positivity)
    have hcard : ⌊s * n⌋₊ + 4 < 4 * semigroupPrefixCard (S n) ⌊s * n⌋₊ := by
      exact_mod_cast (show (⌊s * n⌋₊ : ℝ) + 4 < 4 * (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ)
        by linarith only [h', hE])
    omega
  have hgrowth : 3 * P s ≤ P (2 * s) := by
    have hlim : Tendsto (fun n => 3 * prefixDensity (S n) n s - 1 / (n : ℝ)) U (𝓝 (3 * P s)) := by
      simpa only [sub_zero] using (tendsto_const_nhds.mul (hP.tendsto s)).sub hone
    refine le_of_tendsto_of_tendsto hlim (hP.tendsto (2 * s)) ?_
    filter_upwards [hS, hP.omits, hbig, hpos] with n hn hmiss hlarge hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hE : (⌊s * n⌋₊ : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs0 hnR.le)
    have hcut : 2 * ⌊s * n⌋₊ ≤ n := by
      exact_mod_cast (show 2 * (⌊s * n⌋₊ : ℝ) ≤ n by
        linarith [mul_le_mul_of_nonneg_right hshi hnR.le])
    have hcut' : 2 * ⌊s * n⌋₊ ≤ ⌊(2 * s) * n⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hcount := (double_prefix_card hn.1 hmiss hcut hlarge).trans
      (Nat.add_le_add_right (Shared.semigroupPrefixCard_mono (S n) hcut') 1)
    simp only [prefixDensity, ← mul_div_assoc, ← sub_div, div_le_div_iff_of_pos_right hnR]
    have hcount' : 3 * (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) ≤
        (semigroupPrefixCard (S n) ⌊(2 * s) * n⌋₊ : ℝ) + 1 := by exact_mod_cast hcount
    linarith
  have htself : t ≤ 2 * s := by dsimp [t]; linarith
  have hpair := Shared.pairCountLimit U S P hP.toIsProfile hP.omits t (2 * s)
    (by linarith) htself (by linarith)
  rw [show 1 - t = 2 * s by dsimp [t]; ring, show 1 - 2 * s = t from rfl] at hpair
  have htbig : 2 / 5 * t - 1 / 20 < P t := by dsimp [t] at hpair ⊢; linarith
  have hshort : ∀ᶠ n in (U : Filter ℕ),
      (2 / 5 * t - 1 / 20) * ((n : ℕ) : ℝ) < (semigroupPrefixCard (S n) ⌊t * n⌋₊ : ℝ) - 1 := by
    filter_upwards [(hshift t).eventually (lt_mem_nhds htbig), hpos] with n hn hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    simp only [prefixDensity, ← sub_div] at hn
    exact (lt_div_iff₀ hnR).mp hn
  have hfinal : ∀ᶠ n in (U : Filter ℕ), prefixDensity (S n) n s ≤ s / 4 := by
    filter_upwards [hS, hP.omits, hshort, hpos] with n hn hmiss hlarge hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    let E := ⌊t * n⌋₊
    have ht0 : 0 ≤ t := by linarith
    have hE : (E : ℝ) ≤ t * n := Nat.floor_le (mul_nonneg ht0 hnR.le)
    have hceil : t * n < (E : ℝ) + 1 := Nat.lt_floor_add_one _
    have hquarter : n ≤ 4 * E + 3 := by
      have h : n < 4 * E + 4 := by
        exact_mod_cast (show (n : ℝ) < 4 * E + 4 by
          linarith [mul_le_mul_of_nonneg_right htlo hnR.le])
      omega
    have hthird : 3 * E ≤ n := by
      exact_mod_cast (show 3 * (E : ℝ) ≤ n by
        linarith [mul_le_mul_of_nonneg_right hthi hnR.le])
    have hpack : E + 5 < 5 * semigroupPrefixCard (S n) E := by
      have h : t / 5 * n ≤ (2 / 5 * t - 1 / 20) * n :=
        mul_le_mul_of_nonneg_right (by linarith) hnR.le
      exact_mod_cast (show (E : ℝ) + 5 < 5 * (semigroupPrefixCard (S n) E : ℝ) by
        change (2 / 5 * t - 1 / 20) * (n : ℝ) < (semigroupPrefixCard (S n) E : ℝ) - 1 at hlarge
        linarith)
    have haffine : 8 * E + 20 < 20 * semigroupPrefixCard (S n) E + n := by
      exact_mod_cast (show 8 * (E : ℝ) + 20 < 20 * (semigroupPrefixCard (S n) E : ℝ) + n by
        change (2 / 5 * t - 1 / 20) * (n : ℝ) < (semigroupPrefixCard (S n) E : ℝ) - 1 at hlarge
        linarith)
    have hdiv := all_dvd_four_of_dense_short_prefix hn.1 hmiss hquarter hthird
      (by omega : E < 5 * (semigroupPrefixCard (S n) E - 1))
      (by omega : 8 * E < 20 * (semigroupPrefixCard (S n) E - 1) + n)
    have hsE : (⌊s * n⌋₊ : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs0 hnR.le)
    have hsN : 8 * ⌊s * n⌋₊ ≤ 3 * n := by
      exact_mod_cast (show 8 * (⌊s * n⌋₊ : ℝ) ≤ 3 * n by
        linarith [mul_le_mul_of_nonneg_right hshi hnR.le])
    have hcap := prefix_card_le_of_dvd_four (E := ⌊s * n⌋₊) fun z hz hzE =>
      (hdiv z hz).resolve_right (by omega)
    have hcap' : 4 * (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) ≤ (⌊s * n⌋₊ : ℝ) := by
      exact_mod_cast hcap
    rw [prefixDensity, div_le_iff₀ hnR]
    linarith
  have hle := le_of_tendsto (hP.tendsto s) hfinal
  linarith

end Erdos361
