module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Primes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical interval bounds for the upper-middle branch of Row 17 -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row17

open Shared
open OpenMathAgents (sumFinset mem_sumFinset_iff)

private noncomputable def upperBandSites (S : AddSubmonoid ℕ) (n : ℕ) (lo hi : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioc ⌊lo * n⌋₊ ⌊hi * n⌋₊).filter (· ∈ S)

private theorem upperBandSites_mem {S : AddSubmonoid ℕ} {n z : ℕ} {lo hi : ℝ}
    (h : z ∈ upperBandSites S n lo hi) : z ∈ S ∧ lo * n ≤ z ∧ (z : ℝ) ≤ hi * n := by
  classical
  obtain ⟨hz, hmem⟩ := Finset.mem_filter.mp h
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hz
  have hpos : z ≠ 0 := by omega
  have hlo' : ((⌊lo * n⌋₊ + 1 : ℕ) : ℝ) ≤ z := by exact_mod_cast (show ⌊lo * n⌋₊ + 1 ≤ z by omega)
  exact ⟨hmem, (Nat.lt_floor_add_one (lo * n)).le.trans (by simpa using hlo'),
    (Nat.le_floor_iff' hpos).mp hhi⟩

private theorem upperBandSites_limit {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) {lo hi : ℝ} (hlo : lo ≤ hi) :
    Tendsto (fun n => ((upperBandSites (S n) n lo hi).card : ℝ) / n) l (𝓝 (P hi - P lo)) := by
  classical
  apply ((hP.tendsto hi).sub (hP.tendsto lo)).congr
  intro n
  have hn : ⌊lo * n⌋₊ ≤ ⌊hi * n⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg n))
  unfold prefixDensity
  change _ = ((upperBandSites (S n) n lo hi).card : ℝ) / n
  rw [semigroupPrefixCard_eq_add (S n) hn]
  unfold upperBandSites
  push_cast
  rw [add_div, add_sub_cancel_left]

/-- A physical interval supported on a fixed set of labels has at most that fraction of its width. -/
theorem upperBand_label_bound {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) {e : ℕ} (he : 0 < e) (C : Finset (ZMod e)) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hhi : lo ≤ hi)
    (hC : ∀ᶠ n in l, ∀ z ∈ S n, lo * n ≤ (z : ℝ) → (z : ℝ) ≤ hi * n → (z : ZMod e) ∈ C) :
    P hi - P lo ≤ (C.card : ℝ) / e * (hi - lo) := by
  classical
  let F (n : ℕ) := upperBandSites (S n) n lo hi
  have hnorm := upperBandSites_limit hP hhi
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    ((C.card : ℝ) * (1 + e) / e)).mono_left hP.le_atTop
  have hlim := (tendsto_const_nhds (x := (C.card : ℝ) / e * (hi - lo))).add hε
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto hnorm hlim ?_
  filter_upwards [hC, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  let χ : ℕ → ZMod e := Nat.cast
  have hMaps : (F n : Set ℕ).MapsTo χ C := fun z hz => by
    obtain ⟨hzS, hz₁, hz₂⟩ := upperBandSites_mem hz
    exact hn z hzS hz₁ hz₂
  have hwidth : ⌊lo * n⌋₊ ≤ ⌊hi * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg n))
  have hcount : e * (F n).card ≤ C.card * (⌊hi * n⌋₊ - ⌊lo * n⌋₊ + e) := by
    rw [Finset.card_eq_sum_card_fiberwise hMaps, Finset.mul_sum]
    refine (Finset.sum_le_sum (fun r hr => card_mul_le_of_same_label (lo := ⌊lo * n⌋₊)
      (hi := ⌊hi * n⌋₊) he ((F n).filter fun z => χ z = r) r (fun z hz => ?_))).trans ?_
    · obtain ⟨hz, hzχ⟩ := Finset.mem_filter.mp hz
      have hh : z ∈ Finset.Ioc ⌊lo * n⌋₊ ⌊hi * n⌋₊ := (Finset.mem_filter.mp hz).1
      exact ⟨(Finset.mem_Ioc.mp hh).1.le, (Finset.mem_Ioc.mp hh).2, hzχ⟩
    · simp
  have hcount' : (e : ℝ) * (F n).card ≤ (C.card : ℝ) * ((⌊hi * n⌋₊ - ⌊lo * n⌋₊ : ℕ) + (e : ℝ)) := by
    exact_mod_cast hcount
  rw [Nat.cast_sub hwidth] at hcount'
  have hupper : (⌊hi * n⌋₊ : ℝ) ≤ hi * n :=
    Nat.floor_le (mul_nonneg (hlo.trans hhi) (Nat.cast_nonneg _))
  have hlower := Nat.lt_floor_add_one (lo * (n : ℝ))
  have hr : (e : ℝ) * (F n).card ≤ (C.card : ℝ) * ((hi - lo) * n + (1 + e)) :=
    hcount'.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  change ((F n).card : ℝ) / n ≤ (C.card : ℝ) / e * (hi - lo) + ((C.card : ℝ) * (1 + e) / e) / n
  apply (div_le_iff₀ hnpos).mpr
  have hr' : ((F n).card : ℝ) ≤ (C.card : ℝ) * ((hi - lo) * n + (1 + e)) / e :=
    (le_div_iff₀ hepos).mpr (by simpa only [mul_comm] using hr)
  convert hr' using 1
  field_simp

/-- A clipped shell heavier than `s - τ - K` excludes the interior reflected interval. -/
theorem upper_shell_excluded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s τ K : ℝ} (hP : StandingProfile U S P a)
    (hτ : 0 ≤ τ) (hτs : τ ≤ s) (hmass : s - τ - K < P s - P τ) :
    (∀ c c' : ℝ, 1 - 2 * s + 2 * K < c → c' < 1 - 2 * τ - 2 * K →
      ∀ᶠ n in U, ∀ z ∈ S n, ¬ (c * n ≤ z ∧ (z : ℝ) ≤ c' * n)) ∧
      ∀ z w : ℝ, 1 - 2 * s + 2 * K < z → z < 1 - 2 * τ - 2 * K →
        1 - 2 * s + 2 * K < w → w < 1 - 2 * τ - 2 * K → P z = P w := by
  refine exclusion U S P _ _ hP.toIsProfile hP.omits ?_
  intro z ζ hζ₀ hζ₁ hz hζ
  let c := (1 - ζ) / 2
  let μ (n : ℕ) : ℤ := (n : ℤ) - z n
  have homit : ∀ᶠ n in U, ¬ MemInt (S n) (μ n) := by
    filter_upwards [hP.omits, hz] with n hn hzn
    exact not_memInt_sub hn hzn
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) (U : Filter ℕ) (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hμ : Tendsto (fun n => (μ n : ℝ) / n) (U : Filter ℕ) (𝓝 (2 * c)) := by
    rw [show 2 * c = 1 - ζ by dsimp [c]; ring]
    exact (hone.sub hζ).congr fun n => by push_cast [μ]; rw [sub_div]
  have hshell := reflectedShell hP.toIsProfile hτ hτs fun _ _ hlo hhi =>
    pairCountOmittedLimit hP.toIsProfile homit hμ hlo hhi
  have hcap : max (c - τ) (s - c) ≤ s - τ - K := by
    dsimp [c]
    exact max_le (by linarith) (by linarith)
  exact (hmass.not_ge (hshell.trans hcap)).elim

/-- The centered eightfold donor has mass at most the larger physical radius from `1/8`. -/
theorem centered_eightfold {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo hi : ℝ} (hP : StandingProfile l S P a) (hcut : lo ≤ hi) :
    P hi - P lo ≤ max (1 / 8 - lo) (hi - 1 / 8) := by
  classical
  let R := max (8 * hi - 1) (1 - 8 * lo)
  have hR₀ : 0 ≤ R := by
    dsimp [R]
    linarith [le_max_left (8 * hi - 1) (1 - 8 * lo), le_max_right (8 * hi - 1) (1 - 8 * lo)]
  have hR : R = 8 * max (1 / 8 - lo) (hi - 1 / 8) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8), max_comm]
    dsimp [R]
    congr 1 <;> ring
  by_contra! hbad
  have hmass : 0 < P hi - P lo := by linarith [hR₀, hR]
  let F (n : ℕ) := upperBandSites (S n) n lo hi
  have hsites := upperBandSites_limit hP.toIsProfile hcut
  have hF : ∀ᶠ n in l, (F n).Nonempty ∧ ∀ z ∈ F n, lo * n - 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ hi * n + 0 := by
    filter_upwards [hsites.eventually (lt_mem_nhds hmass)] with n hm
    refine ⟨Finset.card_pos.mp ?_, fun z hz => ?_⟩
    · by_contra! h
      have hc : (F n).card = 0 := by omega
      change 0 < ((F n).card : ℝ) / n at hm
      rw [hc, Nat.cast_zero, zero_div] at hm
      exact (lt_irrefl _ hm)
    · simpa using (upperBandSites_mem hz).2
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have homit : ∀ᶠ n in l, n ∉ sumFinset (fun _ : Fin 8 => F n) := by
    filter_upwards [hP.omits] with n hn
    intro hhit
    obtain ⟨f, hf, hfs⟩ := (mem_sumFinset_iff _ _).mp hhit
    have hsum : (∑ i, f i) ∈ S n := (S n).sum_mem fun i _ => (upperBandSites_mem (hf i)).1
    rw [hfs] at hsum
    exact hn hsum
  have hDiam : hi - lo ≤ R := by
    dsimp [R]
    linarith [le_max_left (8 * hi - 1) (1 - 8 * lo), le_max_right (8 * hi - 1) (1 - 8 * lo)]
  let ε := (8 * (P hi - P lo) - R) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcap := primeProjection l 8 (fun _ n => F n) (fun _ => lo) (fun _ => hi) (fun _ => 0)
    (fun n => n) 1 hP.le_atTop (by decide) (fun _ => hcut) (by simp)
    (fun _ => hF) hone homit (fun _ => by simpa [R, Finset.sum_const, nsmul_eq_mul, mul_comm] using hDiam) ε hε
  have hcap' : ∀ᶠ n in l, 8 * ((F n).card / (n : ℝ)) ≤ R + ε := by
    filter_upwards [hcap] with n hn
    simpa [R, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc] using hn
  have hlim := hsites.const_mul 8
  have hFinal : 8 * (P hi - P lo) ≤ R + ε := le_of_tendsto_of_tendsto hlim tendsto_const_nhds hcap'
  dsimp [ε] at hFinal
  linarith

end Erdos361.Row17
