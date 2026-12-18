module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Reciprocal.Normalization
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The lower-fifths anchor on multiples of sixty -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361
namespace A9

/-- Every positive order below seven divides sixty. -/
theorem dvd_sixty {d : ℕ} (hd : 0 < d) (hd₆ : d ≤ 6) : d ∣ 60 := by
  interval_cases d <;> norm_num

/-- The inclusive Lev conductor gives the lower part of the anchor. -/
theorem profile_le_fifth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n : ℕ in U, 60 ∣ n)
    (hslo : 1 / 6 ≤ s) (hshi : s ≤ 1 / 5) : P s ≤ (2 * s - 1 / 6) / 7 := by
  refine profile_le_of_levConductors (D := 6) Shared.levLimitingBlock hP (by linarith) ?_ ?_
  · norm_num
    linarith
  intro d hd hd₆
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdn : ∀ᶠ n : ℕ in U, d ∣ n := h60.mono fun _ hn => (dvd_sixty hd hd₆).trans hn
  rcases hslo.eq_or_lt with rfl | hst
  · refine ⟨1, 6, by norm_num, by norm_num, ?_, Or.inl ⟨rfl, hdn⟩⟩
    norm_num
    exact div_le_self (by positivity) hdR
  · refine ⟨1, 5, by norm_num; linarith, by norm_num; linarith, ?_, Or.inl ⟨rfl, hdn⟩⟩
    norm_num
    exact div_le_self (by linarith) hdR

/-- Above the order-seven spacing threshold, omission forces unsaturated fourfold growth
at cutoffs at most one quarter of the target. -/
private theorem fourfold_prefix_card {S : AddSubmonoid ℕ} {E n : ℕ}
    (h60 : 60 ∣ n) (hmiss : n ∉ S) (hcut : 4 * E ≤ n)
    (hlarge : E < 7 * (semigroupPrefixCard S E - 1)) :
    10 * semigroupPrefixCard S E ≤ semigroupPrefixCard S (4 * E) + 6 := by
  classical
  let A := (Finset.Icc 1 E).filter (· ∈ S)
  change E < 7 * (A.card - 1) at hlarge
  have hcard : 2 ≤ A.card := by omega
  obtain ⟨d, L, B, hd, hpack, -, hLE, hzero, htop, hB, hgcd, hBcard, hscale⟩ :=
    Reciprocal.exists_gcd_normalization (A := A) (Finset.filter_subset _ _) hcard
  have hBmem (z : ℕ) (hz : z ∈ B) : d * z ∈ S := by
    by_cases hz₀ : z = 0
    · simp [hz₀]
    · exact (Finset.mem_filter.mp (hscale z hz hz₀)).2
  have hBcard' : 3 ≤ B.card := by omega
  have hpack' : A.card * d ≤ E := (Nat.le_div_iff_mul_le hd).mp hpack
  have hd₆ : d ≤ 6 := by
    by_contra! hd'
    have := Nat.mul_le_mul_left A.card hd'
    omega
  let k := levParameter L B.card
  have hk₅ : 5 ≤ k := by
    by_contra! hk
    apply hmiss
    apply mem_of_levEndpoint_le hd hBmem hzero htop hB hgcd hBcard' ((dvd_sixty hd hd₆).trans h60)
    calc
      d * levEndpoint L B.card ≤ d * (k * L) :=
        Nat.mul_le_mul_left _ (levEndpoint_le_parameter_mul_span _ _ hBcard')
      _ = k * (d * L) := by ring
      _ ≤ 4 * E := Nat.mul_le_mul (by omega) hLE
      _ ≤ n := hcut
  have hspan : 5 * (B.card - 2) ≤ L - 1 :=
    (Nat.mul_le_mul_right _ hk₅).trans (Nat.div_mul_le_self (L - 1) (B.card - 2))
  have hd₁ : d = 1 := by
    by_contra hne
    have := (Nat.mul_le_mul (show 2 ≤ d by omega) (hspan.trans (Nat.sub_le _ _))).trans hLE
    omega
  have hBmem' : ∀ z ∈ B, z ∈ S := by simpa [hd₁] using hBmem
  have hLE' : L ≤ E := by simpa [hd₁] using hLE
  have hgrow (j : ℕ) (hj : j ≤ 3) :
      (Reciprocal.repeatedSumset B j).card + ((j + 1) * (B.card - 2) + 1) ≤
        (Reciprocal.repeatedSumset B (j + 1)).card := by
    have hj' := (Nat.mul_le_mul_right (B.card - 2) (show j + 1 ≤ 5 by omega)).trans hspan
    have hmin : (j + 1) * (B.card - 2) + 1 ≤ L := by
      have hL : 0 < L := by omega
      omega
    simpa only [min_eq_right hmin] using Shared.levGrowth B L j hzero htop hB hgcd hBcard'
  have hg₁ := hgrow 1 (by omega)
  have hg₂ := hgrow 2 (by omega)
  have hg₃ := hgrow 3 (by omega)
  have hone : Reciprocal.repeatedSumset B 1 = B := one_nsmul B
  rw [hone] at hg₁
  change B.card + (2 * (B.card - 2) + 1) ≤ (Reciprocal.repeatedSumset B 2).card at hg₁
  change (Reciprocal.repeatedSumset B 2).card + (3 * (B.card - 2) + 1) ≤
    (Reciprocal.repeatedSumset B 3).card at hg₂
  change (Reciprocal.repeatedSumset B 3).card + (4 * (B.card - 2) + 1) ≤
    (Reciprocal.repeatedSumset B 4).card at hg₃
  let C := (Finset.Icc 1 (4 * E)).filter (· ∈ S)
  have hsub : Reciprocal.repeatedSumset B 4 ⊆ insert 0 C := by
    intro z hz
    by_cases hz₀ : z = 0
    · simp [hz₀]
    have hzL := (Finset.mem_Icc.mp (Reciprocal.repeatedSumset_subset_Icc hB 4 hz)).2
    obtain ⟨zs, -, hzs, rfl⟩ := Reciprocal.mem_repeatedSumset.mp hz
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hzL.trans (Nat.mul_le_mul_left _ hLE')⟩,
        S.list_sum_mem (fun w hw => hBmem' w (hzs w hw))⟩)
  have hcount := Finset.card_le_card hsub
  have hC₀ : 0 ∉ C := by simp [C]
  rw [Finset.card_insert_of_notMem hC₀] at hcount
  change 10 * A.card ≤ C.card + 6
  omega

/-- The upper part of the anchor follows by fourfold growth and reflection into the lower part. -/
theorem profile_le_upper {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n : ℕ in U, 60 ∣ n)
    (hslo : 1 / 5 ≤ s) (hshi : s ≤ 5 / 24) : P s ≤ (2 * s - 1 / 6) / 7 := by
  by_contra! hexcess
  have hs₀ : 0 ≤ s := by linarith
  have hm : s < 7 * P s := by linarith
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hmass : Tendsto (fun n => 7 * (prefixDensity (S n) n s - 1 / (n : ℝ))) U (𝓝 (7 * P s)) := by
    simpa only [sub_zero] using ((hP.tendsto s).sub hone).const_mul 7
  have herror := (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).mono_left hP.le_atTop
  have hgrowth : 10 * P s ≤ P (4 * s) := by
    have hlim : Tendsto (fun n => 10 * prefixDensity (S n) n s - 6 / (n : ℝ)) U (𝓝 (10 * P s)) := by
      simpa only [sub_zero] using ((hP.tendsto s).const_mul 10).sub herror
    refine le_of_tendsto_of_tendsto hlim (hP.tendsto (4 * s)) ?_
    filter_upwards [h60, hP.omits, hpos, hmass.eventually (lt_mem_nhds hm)] with n hn hmiss hn₀ hm'
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hE : (⌊s * n⌋₊ : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs₀ hnR.le)
    have hbound : (4 * s) * n ≤ n := mul_le_of_le_one_left hnR.le (by linarith)
    have hcut : 4 * ⌊s * n⌋₊ ≤ n := by
      exact_mod_cast (show 4 * (⌊s * n⌋₊ : ℝ) ≤ n by linarith only [hE, hbound])
    have hcut' : 4 * ⌊s * n⌋₊ ≤ ⌊(4 * s) * n⌋₊ := Nat.le_floor (by push_cast; linarith)
    simp only [prefixDensity, ← sub_div, ← mul_div_assoc, lt_div_iff₀ hnR] at hm'
    have hlarge : ⌊s * n⌋₊ + 7 < 7 * semigroupPrefixCard (S n) ⌊s * n⌋₊ := by
      exact_mod_cast (show (⌊s * n⌋₊ : ℝ) + 7 <
        7 * (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) by linarith only [hm', hE])
    have hcard := (fourfold_prefix_card hn hmiss hcut (by omega)).trans
      (Nat.add_le_add_right (Shared.semigroupPrefixCard_mono (S n) hcut') 6)
    have hcard' : 10 * (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) ≤
        (semigroupPrefixCard (S n) ⌊(4 * s) * n⌋₊ : ℝ) + 6 := by exact_mod_cast hcard
    simp only [prefixDensity, ← mul_div_assoc, ← sub_div, div_le_div_iff_of_pos_right hnR]
    linarith
  have hleft := profile_le_fifth hP h60 (s := 1 - 4 * s) (by linarith) (by linarith)
  have hpair := Shared.pairCountLimit U S P hP.toIsProfile hP.omits (1 - 4 * s) (4 * s)
    (by linarith) (by linarith) (by linarith)
  rw [show 1 - (1 - 4 * s) = 4 * s by ring] at hpair
  linarith

end A9

/-- A9: the order-seven ramp on `[1/6,5/24]` holds at every minimum scale on multiples of sixty. -/
theorem anchorA9 {s : ℝ} (hslo : 1 / 6 ≤ s) (hshi : s ≤ 5 / 24) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ _ _ hexcess
  have h60 : ∀ᶠ n : ℕ in U, 60 ∣ n := hS.mono fun _ hn => hn.1
  rcases le_total s (1 / 5) with h | h
  · exact hexcess.not_ge (A9.profile_le_fifth hP h60 hslo h)
  · exact hexcess.not_ge (A9.profile_le_upper hP h60 h hshi)

end Erdos361
