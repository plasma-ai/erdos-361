module

public import Erdos361.UpperBound.Rows.Row20.Small
public import Erdos361.Certificates.Dense.Supports
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The dense-prefix conductor through three tenths -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T6

open Shared
open Erdos361.Certificates.Dense (conductor)

/-- The zero class is eventually filled from any fixed positive margin above the
conductor height up to the target. -/
def DenseConductor (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∀ z ≤ n, d ∣ z → (conductor d + ε) * n ≤ z → z ∈ S n

private theorem dense_arithmetic {d k : ℕ} {t m w : ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (ht₀ : 1 / 30 ≤ t) (ht₁ : t ≤ 3 / 10) (hm : Row20.sparseScore t < m)
    (hpack : (d : ℝ) * k * m ≤ w) (hw : w ≤ t) :
    d * k ≤ 30 ∧
    (d = 1 → 2 * k * w - k * (k + 1) * d * m < 1) ∧
    (2 ≤ d → 2 * k * w - k * (k + 1) * d * m < conductor d ∧ (conductor d : ℝ) < 1) := by
  have htpos : 0 < t := by linarith
  have ht₂ : t ^ 2 ≤ t := by nlinarith [mul_nonneg htpos.le (show 0 ≤ 1 - t by linarith)]
  have hden : 0 < 1 + t - t ^ 2 / 4 := by linarith
  have hmass := (div_lt_iff₀ hden).mp hm
  change t ^ 2 < m * (1 + t - t ^ 2 / 4) at hmass
  have hmpos : 0 < m := (div_pos (sq_pos_of_pos htpos) hden).trans hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdk : (1 : ℝ) ≤ d * k := by nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hk')]
  have hmt : m ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr hdk) hmpos.le]
  have hk30 : d * k ≤ 30 := by
    by_contra! h
    have h31 : (31 : ℝ) ≤ d * k := by exact_mod_cast (show 31 ≤ d * k by omega)
    have hm31 := mul_le_mul_of_nonneg_right h31 hmpos.le
    have hmul := mul_lt_mul_of_pos_left hmass (show 0 < (d : ℝ) * k by linarith)
    have hpack' := mul_le_mul_of_nonneg_right (hpack.trans hw) hden.le
    have hlin : (d : ℝ) * k * t < 1 + t - t ^ 2 / 4 := by
      apply lt_of_mul_lt_mul_right (a := t) _ htpos.le
      nlinarith only [hmul, hpack']
    have hmul' := mul_le_mul_of_nonneg_right h31 htpos.le
    nlinarith only [hlin, hmul', ht₀, sq_nonneg t]
  refine ⟨hk30, ?_, ?_⟩
  · rintro rfl
    have hcost : 2 * (k : ℝ) * w - k * (k + 1) * (1 : ℕ) * m ≤ 2 * k * t - k * (k + 1) * m := by
      have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * (k : ℝ) by positivity)
      norm_num
      linarith
    have hsquare := sq_nonneg ((k : ℝ) * m - (t - m / 2))
    have hquad : 2 * (k : ℝ) * t - k * (k + 1) * m ≤ t ^ 2 / m - t + m / 4 := by
      have h := (le_div_iff₀ hmpos).mpr
        (show (2 * (k : ℝ) * t - k * (k + 1) * m + t - m / 4) * m ≤ t ^ 2 by
          nlinarith only [hsquare])
      linarith
    have hlt : t ^ 2 / m - t + m / 4 < 1 := by
      have hh : t ^ 2 / m < 1 + t - t ^ 2 / 4 :=
        (div_lt_iff₀ hmpos).mpr (by simpa [mul_comm] using hmass)
      by_cases h : m ≤ t ^ 2
      · linarith
      · have h₁ : t ^ 2 / m < 1 := (div_lt_iff₀ hmpos).mpr (by linarith)
        linarith
    exact hcost.trans_lt (hquad.trans_lt hlt)
  · intro hd₂
    let D := ((k : ℝ) + 1) * d
    have hd₂' : (2 : ℝ) ≤ d := by exact_mod_cast hd₂
    have hD : 4 ≤ D := by dsimp [D]; nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hd₂')]
    have hA : 0 ≤ D - 2 := by linarith
    have hDden : 0 < 2 * D - 3 := by linarith
    have htden : 0 < 1 + t := by linarith
    have hm' : t ^ 2 / (1 + t) < m := by
      apply (div_lt_iff₀ htden).mpr
      nlinarith only [hmass, mul_nonneg hmpos.le (sq_nonneg t)]
    have hpoly : 2 * t - D * (t ^ 2 / (1 + t)) ≤ 2 / (2 * D - 3) := by
      have heq : 2 * t - D * (t ^ 2 / (1 + t)) = (2 * t * (1 + t) - D * t ^ 2) / (1 + t) := by
        field_simp
      rw [heq, div_le_div_iff₀ htden hDden]
      have hsq := sq_nonneg (1 - (D - 2) * t)
      have hprod := mul_nonneg hA (sq_nonneg t)
      nlinarith only [hsq, hprod]
    let K : ℕ := 30 / d
    have hkK : k ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hk30)
    have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
    have hKden : 0 < 2 * ((K : ℝ) + 1) * d - 3 := by
      have hK₁ : (1 : ℝ) ≤ K := hk'.trans hkK'
      nlinarith [mul_nonneg (sub_nonneg.mpr hK₁) (sub_nonneg.mpr hd₂')]
    have hcond : (conductor d : ℝ) = 2 * (K : ℝ) / (2 * ((K : ℝ) + 1) * d - 3) := by
      unfold conductor
      push_cast
      rfl
    have hmono : 2 * (k : ℝ) / (2 * D - 3) ≤ (conductor d : ℝ) := by
      rw [hcond, div_le_div_iff₀ hDden hKden]
      dsimp [D]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hkK') (show 0 ≤ 2 * (d : ℝ) - 3 by linarith)]
    constructor
    · have h₀ : 2 * (k : ℝ) * w - k * (k + 1) * d * m < k * (2 * t - D * (t ^ 2 / (1 + t))) := by
        have hlt := mul_lt_mul_of_pos_left hm' (show 0 < (k : ℝ) * D by positivity)
        have hle := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * (k : ℝ) by positivity)
        dsimp [D] at hlt ⊢
        nlinarith only [hlt, hle]
      refine h₀.trans_le ((mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg k)).trans ?_)
      rw [← mul_div_assoc, mul_comm (k : ℝ) 2]
      exact hmono
    · rw [hcond, div_lt_iff₀ hKden]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sub_nonneg.mpr hd₂')]

private theorem mem_submonoid_of_nsmul {S : AddSubmonoid ℕ} {X : Finset ℕ} (hX : ∀ z ∈ X, z ∈ S) :
    ∀ (k : ℕ) (z : ℕ), z ∈ k • X → z ∈ S := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro z hz
    rw [succ_nsmul] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    exact S.add_mem (ih x hx) (hX y hy)

/-- A dense prefix gives an eventual target-omitting conductor of order 8 through 30,
with the exact height used by the dense-prefix certificates. -/
theorem denseConductor_of_large_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n)
    (ht₀ : 1 / 30 ≤ t) (ht₁ : t ≤ 3 / 10) (hm : Row20.sparseScore t < P t) :
    ∃ d : ℕ, 8 ≤ d ∧ d ≤ 30 ∧ (∀ᶠ n in U, ¬ d ∣ n) ∧ DenseConductor U S d := by
  classical
  let X (n : ℕ) := (Finset.Icc 0 ⌊t * n⌋₊).filter (· ∈ S n)
  have hzero (n : ℕ) : 0 ∈ X n := by simp [X]
  let hi (n : ℕ) := (X n).max' ⟨0, hzero n⟩
  have hhi (n : ℕ) : hi n ∈ X n := Finset.max'_mem _ _
  have hX (n : ℕ) : X n ⊆ Finset.Icc 0 (hi n) :=
    fun z hz => Finset.mem_Icc.mpr ⟨Nat.zero_le z, Finset.le_max' _ _ hz⟩
  have hX₀ (n : ℕ) : X n = insert 0 ((Finset.Icc 1 ⌊t * n⌋₊).filter (· ∈ S n)) := by
    ext z
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp [X]
    · simp [X, hz.ne', show 1 ≤ z by omega]
  have hcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := by
    have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
    refine (by simpa using (hP.tendsto t).add hone :
      Tendsto (fun n => prefixDensity (S n) n t + 1 / n) U (𝓝 (P t))).congr' ?_
    filter_upwards with n
    rw [hX₀, Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one, add_div]
    rfl
  have htpos : 0 < t := by linarith
  have hPpos : 0 < P t := by
    apply lt_trans _ hm
    unfold Row20.sparseScore
    apply div_pos (sq_pos_of_pos htpos)
    nlinarith [mul_nonneg htpos.le (show 0 ≤ 1 - t by linarith)]
  obtain ⟨w, _, hwt, hw⟩ := boundedTendsto U (fun n => (hi n : ℝ) / n) 0 t (by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have htop : hi n ≤ ⌊t * n⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hhi n)).1).2
    refine ⟨by positivity, (div_le_iff₀ hn').mpr ?_⟩
    exact (Nat.cast_le.mpr htop).trans (Nat.floor_le (by positivity)))
  obtain ⟨d, k, ρ, hd, hk, -, -, hconst, hpack, -, hblock, hlim⟩ := levLimitingBlock U X (fun _ => 0)
    hi (P t) 0 w hP.le_atTop (Eventually.of_forall fun n => ⟨hzero n, hhi n, hX n⟩) hcard hPpos
    (by simp) (by simpa using hw)
  have hρ : ρ = 0 := by
    obtain ⟨n, hn⟩ := hconst.exists
    simpa using hn.2.2.symm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hwd : 0 < w := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    exact (mul_pos (mul_pos hd' (by linarith : 0 < (k : ℝ))) hPpos).trans_le hpack
  let L : ℝ := 2 * k * w - k * (k + 1) * d * P t
  have htail (v : ℝ) (hLv : L < v) : ∀ᶠ n in U, ∀ z ≤ n, d ∣ z → v * n ≤ z → z ∈ S n := by
    obtain ⟨h, hh⟩ := exists_nat_gt (1 / w + 2 * k)
    let j := max h (2 * k)
    have hj : 2 * k ≤ j := le_max_right _ _
    have hj' : (h : ℝ) ≤ j := by exact_mod_cast (le_max_left h (2 * k))
    have hU : 1 < ((j : ℝ) - 2 * k) * w + k * (k + 1) * d * P t := by
      have hh' : 1 / w < (j : ℝ) - 2 * k := by linarith
      have h := (div_lt_iff₀ hwd).mp hh'
      exact h.trans_le (le_add_of_nonneg_right (by positivity))
    have hLlim := (hlim j).1.eventually (gt_mem_nhds (by simpa [L] using hLv))
    have hUlim := (hlim j).2.eventually (lt_mem_nhds (by simpa using hU))
    filter_upwards [hLlim, hUlim, hblock j hj, hP.le_atTop (eventually_gt_atTop 0)] with n hnL hnU hnB hn₀
    intro z hz hdz hzv
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₀
    have hz' : (z : ℝ) ≤ n := by exact_mod_cast hz
    have hLo := (div_lt_iff₀ hn').mp hnL
    rw [← sub_div, lt_div_iff₀ hn', one_mul] at hnU
    apply mem_submonoid_of_nsmul (fun y hy => (Finset.mem_filter.mp hy).2) j z
    apply hnB z
    · rw [hρ, mul_zero]
      exact (ZMod.natCast_eq_zero_iff z d).mpr hdz
    · simp only [mul_zero, zero_add, Nat.sub_zero] at hLo ⊢
      exact_mod_cast (hLo.le.trans hzv)
    · exact_mod_cast (show (z : ℝ) + d * levEndpoint (hi n / d) (X n).card ≤ j * hi n by
        push_cast at hnU
        simp only [Nat.sub_zero] at hnU
        linarith)
  obtain ⟨hdk, hd₁, hd₂⟩ := dense_arithmetic hd hk ht₀ ht₁ hm hpack hwt
  have hle : d ≤ 30 := (Nat.le_mul_of_pos_right d (by omega : 0 < k)).trans hdk
  have hdne : d ≠ 1 := by
    intro heq
    have h := htail 1 (hd₁ heq)
    obtain ⟨n, hf, hn⟩ := (h.and hP.omits).exists
    exact hn (hf n le_rfl (heq ▸ one_dvd n) (by simp))
  obtain ⟨hL, hδ⟩ := hd₂ (by omega)
  have hnot : ∀ᶠ n in U, ¬ d ∣ n := by
    filter_upwards [htail 1 (hL.trans hδ), hP.omits] with n hn hno hdiv
    exact hno (hn n le_rfl hdiv (by simp))
  have hndvd : ¬ d ∣ 420 := by
    intro hdiv
    obtain ⟨n, hn, hdn⟩ := (hS.and hnot).exists
    exact hdn (hdiv.trans hn)
  have hlow : 8 ≤ d := by
    by_contra! h
    interval_cases d <;> contradiction
  exact ⟨d, hlow, hle, hnot, fun ε hε => htail _ (hL.trans (lt_add_of_pos_right _ hε))⟩

end Erdos361.T6
