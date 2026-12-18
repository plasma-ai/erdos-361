module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Packing a window in the residue intervals left by the short donor -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row22

open Shared

/-- If a window is covered by finitely many intervals, each in one residue class modulo e, its
mass multiplied by e is at most the sum of those interval lengths. -/
theorem shell_le_of_residue_cover {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {e : ℕ} (he : 0 < e) (hP : IsProfile U S P) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    {ι : Type*} (I : Finset ι) (c : ι → ZMod e) (L R : ι → ℝ)
    (hR : ∀ i ∈ I, 0 ≤ R i) (hLR : ∀ i ∈ I, L i ≤ R i)
    (hcover : ∀ᶠ n in U, ∀ z ∈ S n, t * n < z → (z : ℝ) ≤ T * n →
      ∃ i ∈ I, (z : ZMod e) = c i ∧ L i * n ≤ z ∧ (z : ℝ) ≤ R i * n) :
    (e : ℝ) * (P T - P t) ≤ ∑ i ∈ I, (R i - L i) := by
  classical
  let W (n : ℕ) := (Finset.Ioc ⌊t * n⌋₊ ⌊T * n⌋₊).filter (· ∈ S n)
  let F (n : ℕ) (i : ι) :=
    (Finset.Icc ⌈L i * n⌉₊ ⌊R i * n⌋₊).filter fun z : ℕ => (z : ZMod e) = c i
  have hlim : Tendsto (fun n : ℕ => ((W n).card : ℝ) / n) U (𝓝 (P T - P t)) := by
    refine ((hP.tendsto T).sub (hP.tendsto t)).congr fun n => ?_
    have hf := Nat.floor_mono (mul_le_mul_of_nonneg_right htT (Nat.cast_nonneg (α := ℝ) n))
    simp only [prefixDensity, semigroupPrefixCard_eq_add (S n) hf, Nat.cast_add, add_div,
      add_sub_cancel_left, W]
  have hlim' : Tendsto (fun n : ℕ => (∑ i ∈ I, (R i - L i)) + ((I.card : ℝ) * e) / n) U
      (𝓝 (∑ i ∈ I, (R i - L i))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add
      ((tendsto_const_div_atTop_nhds_zero_nat ((I.card : ℝ) * e)).mono_left hP.le_atTop))
  refine le_of_tendsto_of_tendsto (hlim.const_mul (e : ℝ)) hlim' ?_
  filter_upwards [hcover, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hsub : W n ⊆ I.biUnion (F n) := by
    intro z hz
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzl, hzu⟩ := Finset.mem_Ioc.mp hzI
    have hzt : t * n < z := by
      have hz' : (⌊t * n⌋₊ : ℝ) + 1 ≤ z := by exact_mod_cast hzl
      linarith [Nat.lt_floor_add_one (t * (n : ℝ))]
    have hzT : (z : ℝ) ≤ T * n := (Nat.cast_le.mpr hzu).trans (Nat.floor_le (mul_nonneg (ht.trans htT) hn'.le))
    obtain ⟨i, hi, hzc, hzL, hzR⟩ := hn z hzS hzt hzT
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hzL, Nat.le_floor hzR⟩, hzc⟩⟩
  have hpack (i : ι) (hi : i ∈ I) : (e : ℝ) * (F n i).card ≤ (R i - L i) * n + e := by
    have hcount := card_mul_le_of_same_label he (F n i) (c i) (lo := ⌈L i * n⌉₊) (hi := ⌊R i * n⌋₊)
      (fun z hz => by
        obtain ⟨hzi, hzc⟩ := Finset.mem_filter.mp hz
        exact ⟨(Finset.mem_Icc.mp hzi).1, (Finset.mem_Icc.mp hzi).2, hzc⟩)
    have hcount' : (e : ℝ) * (F n i).card ≤ ((⌊R i * n⌋₊ - ⌈L i * n⌉₊ : ℕ) : ℝ) + e := by
      exact_mod_cast hcount
    have hlength : ((⌊R i * n⌋₊ - ⌈L i * n⌉₊ : ℕ) : ℝ) ≤ (R i - L i) * n := by
      refine (natSub_ceil_le _ _).trans (max_le ?_ ?_)
      · exact mul_nonneg (sub_nonneg.mpr (hLR i hi)) hn'.le
      · have := Nat.floor_le (mul_nonneg (hR i hi) hn'.le)
        linarith
    exact hcount'.trans (add_le_add_left hlength _)
  have hcount : (W n).card ≤ ∑ i ∈ I, (F n i).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcount' : ((W n).card : ℝ) ≤ ∑ i ∈ I, ((F n i).card : ℝ) := by exact_mod_cast hcount
  have hweighted := mul_le_mul_of_nonneg_left hcount' (Nat.cast_nonneg (α := ℝ) e)
  rw [Finset.mul_sum] at hweighted
  have htotal := hweighted.trans (Finset.sum_le_sum hpack)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at htotal
  rw [← mul_div_assoc, show (∑ i ∈ I, (R i - L i)) + ((I.card : ℝ) * e) / n =
      ((∑ i ∈ I, (R i - L i)) * n + (I.card : ℝ) * e) / n by
    rw [add_div, mul_div_cancel_right₀ _ hn'.ne'], div_le_div_iff_of_pos_right hn']
  exact htotal

/-- A residue partition bounds the receiver mass by the lengths of the pieces with no
donor exclusion. The excluded pieces can retain arbitrarily short endpoint intervals. -/
theorem shell_le_of_residue_partition {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {e : ℕ} (he : 0 < e) (hP : IsProfile U S P) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) {ι : Type*} (I : Finset ι) (c : ι → ZMod e)
    (L R : ι → ℝ) (excluded : ι → Bool) (hL : ∀ i ∈ I, 0 ≤ L i) (hLR : ∀ i ∈ I, L i ≤ R i)
    (hpartition : ∀ x ∈ Set.Ioc t T, ∀ r : ZMod e, ∃ i ∈ I, r = c i ∧ L i ≤ x ∧ x ≤ R i)
    (hforbid : ∀ i ∈ I, excluded i = true → ∀ δ > 0,
      ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod e) = c i →
        (L i + δ) * n ≤ z → (z : ℝ) ≤ (R i - δ) * n → False) :
    (e : ℝ) * (P T - P t) ≤ ∑ i ∈ I, if excluded i then 0 else R i - L i := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (2 * (I.card : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  let J := I.product (Finset.univ : Finset Bool)
  let lower : ι × Bool → ℝ := fun j =>
    if j.2 then (if excluded j.1 then R j.1 - δ else R j.1) else L j.1
  let upper : ι × Bool → ℝ := fun j =>
    if j.2 then R j.1 else (if excluded j.1 then L j.1 + δ else R j.1)
  have hupper : ∀ j ∈ J, 0 ≤ upper j := by
    rintro ⟨i, b⟩ hj
    have hi := (Finset.mem_product.mp hj).1
    have hRi := (hL i hi).trans (hLR i hi)
    cases b <;> by_cases hm : excluded i = true <;>
      simp [upper, hm, hRi, add_nonneg (hL i hi) hδ.le]
  have hends : ∀ j ∈ J, lower j ≤ upper j := by
    rintro ⟨i, b⟩ hj
    have hi := (Finset.mem_product.mp hj).1
    cases b <;> by_cases hm : excluded i = true <;>
      simp [lower, upper, hm, hLR i hi, hδ.le]
  have hblocked : ∀ᶠ n in U, ∀ i ∈ I, excluded i = true →
      ∀ z ∈ S n, (z : ZMod e) = c i → (L i + δ) * n ≤ z → (z : ℝ) ≤ (R i - δ) * n → False :=
    (eventually_all_finset _).mpr fun i hi => by
      by_cases h : excluded i = true
      · exact (hforbid i hi h δ hδ).mono fun _ hn _ => hn
      · exact Eventually.of_forall fun _ h' => (h h').elim
  have hcover : ∀ᶠ n in U, ∀ z ∈ S n, t * n < z → (z : ℝ) ≤ T * n →
      ∃ j ∈ J, (z : ZMod e) = c j.1 ∧ lower j * n ≤ z ∧ (z : ℝ) ≤ upper j * n := by
    filter_upwards [hblocked, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    intro z hz hzt hzT
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    obtain ⟨i, hi, hci, hzL, hzR⟩ := hpartition ((z : ℝ) / n)
      ⟨(lt_div_iff₀ hn').mpr hzt, (div_le_iff₀ hn').mpr hzT⟩ (z : ZMod e)
    have hLo := (le_div_iff₀ hn').mp hzL
    have hHi := (div_le_iff₀ hn').mp hzR
    by_cases hm : excluded i = true
    · by_cases hleft : (z : ℝ) ≤ (L i + δ) * n
      · exact ⟨(i, false), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, hci,
          by simpa [lower] using hLo,
          by simpa [upper, hm] using hleft⟩
      · have hright : (R i - δ) * n < z :=
          lt_of_not_ge fun hz' => hn i hi hm z hz hci (lt_of_not_ge hleft).le hz'
        exact ⟨(i, true), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, hci,
          by simpa [lower, hm] using hright.le, by simpa [upper] using hHi⟩
    · exact ⟨(i, false), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, hci,
        by simpa [lower] using hLo, by simpa [upper, hm] using hHi⟩
  have hmass := shell_le_of_residue_cover he hP ht htT J (fun j => c j.1) lower upper hupper hends hcover
  have hwidth : (∑ j ∈ J, (upper j - lower j)) ≤
      (∑ i ∈ I, if excluded i then 0 else R i - L i) + (I.card : ℝ) * (2 * δ) := by
    calc
      (∑ j ∈ J, (upper j - lower j)) =
          ∑ i ∈ I, ∑ b ∈ (Finset.univ : Finset Bool), (upper (i, b) - lower (i, b)) :=
        Finset.sum_product I (Finset.univ : Finset Bool) (fun j => upper j - lower j)
      _ ≤ ∑ i ∈ I, ((if excluded i then 0 else R i - L i) + 2 * δ) := by
        apply Finset.sum_le_sum
        intro i _
        have hbool : (Finset.univ : Finset Bool) = {false, true} := by decide
        rw [hbool, Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton]
        by_cases hm : excluded i = true <;> simp [upper, lower, hm] <;> linarith only [hδ]
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hε' : (I.card : ℝ) * (2 * δ) ≤ ε := by
    calc
      (I.card : ℝ) * (2 * δ) ≤ (2 * (I.card : ℝ) + 1) * δ := by nlinarith only [hδ]
      _ = ε := by
        have hden : (2 * (I.card : ℝ) + 1) ≠ 0 := by positivity
        unfold δ
        field_simp [hden]
  linarith only [hmass, hwidth, hε']

end Erdos361.Row22
