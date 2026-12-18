module

public import Erdos361.UpperBound.Rows.Row2.Small
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The zero minimum scale of middle row 2

When the normalized minimum tends to zero, a bounded number of windows does not
cover a positive interval. The finite tripled-pair gate is applied uniformly to a
growing number of reverse pairs before taking the limit.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row2

open Shared

/-- The finite tripled-pair estimate uniform in the two cutoffs, including at scale zero. -/
def FiniteTripledGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → a ≤ shortEnd → bound < P cutoff →
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ u v : ℕ, u ≤ ⌊cutoff * n⌋₊ → v ≤ ⌊cutoff * n⌋₊ →
      3 * (u + v) + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) v).card : ℝ) ≤
        (3 / 8 + η) * leastPositive (S n)

private theorem sum_projected_prefix {S : AddSubmonoid ℕ} {y : ℕ} (hy : y ∈ S) (hy0 : 0 < y)
    (T k : ℕ) (h : k * y ≤ T) :
    (∑ i ∈ Finset.range k, (rowResidues S y (T - i * y)).card) +
      semigroupPrefixCard S (T - k * y) = semigroupPrefixCard S T := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' : k * y + y ≤ T := by simpa [Nat.succ_mul] using h
    have hwin := card_rowResidues_add (T := T - k * y) hy hy0
    simp only [ite_eq_right (show ¬ T - k * y < y by omega), Nat.add_zero] at hwin
    rw [Finset.sum_range_succ, Nat.succ_mul, ← Nat.sub_sub, add_assoc, hwin]
    exact ih (by omega)

/-- A bound on every reverse pair bounds the part of the finite prefix covered by the windows. -/
theorem finite_reverse {S : AddSubmonoid ℕ} {y T k : ℕ} {rate : ℝ} (hy : y ∈ S)
    (hy0 : 0 < y) (h : k * y ≤ T)
    (hpair : ∀ i < k,
      ((rowResidues S y (T - i * y)).card : ℝ) +
        ((rowResidues S y (T - (k - 1 - i) * y)).card : ℝ) ≤ rate * y) :
    (semigroupPrefixCard S T : ℝ) ≤ semigroupPrefixCard S (T - k * y) +
      (rate / 2) * ((k * y : ℕ) : ℝ) := by
  let f (i : ℕ) : ℝ := (rowResidues S y (T - i * y)).card
  have hs : ∑ i ∈ Finset.range k, (f i + f (k - 1 - i)) ≤
      ∑ _i ∈ Finset.range k, rate * y :=
    Finset.sum_le_sum fun i hi => hpair i (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hs
  have hmass : (∑ i ∈ Finset.range k, f i) + semigroupPrefixCard S (T - k * y) =
      (semigroupPrefixCard S T : ℝ) := by
    unfold f
    exact_mod_cast sum_projected_prefix hy hy0 T k h
  push_cast
  linarith

/-- The difference of two finite cutoffs converges to the strictly positive limiting difference. -/
theorem sub_cutoff_limit {l : Filter ℕ} (hl : l ≤ atTop) {f g : ℕ → ℕ} {α β : ℝ}
    (hf : Tendsto (fun n => (f n : ℝ) / n) l (𝓝 α))
    (hg : Tendsto (fun n => (g n : ℝ) / n) l (𝓝 β)) (hab : β < α) :
    (∀ᶠ n in l, g n ≤ f n) ∧
      Tendsto (fun n => ((f n - g n : ℕ) : ℝ) / n) l (𝓝 (α - β)) := by
  have hlim := hf.sub hg
  have hle : ∀ᶠ n in l, g n ≤ f n := by
    filter_upwards [hlim.eventually (lt_mem_nhds (sub_pos.mpr hab)),
      hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have hcast : (g n : ℝ) ≤ f n :=
      ((div_lt_div_iff_of_pos_right hn').mp (sub_pos.mp hn)).le
    exact_mod_cast hcast
  refine ⟨hle, hlim.congr' ?_⟩
  filter_upwards [hle] with n hn
  rw [Nat.cast_sub hn, sub_div]

/-- One finite reverse pairing suffices when the normalized minimum tends to zero. -/
theorem zeroScale_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hsparse : SparsePrefixGate) (htripled : FiniteTripledGate)
    (hP : StandingProfile U S P 0) (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) :
    P cutoff ≤ bound := by
  by_contra hn
  have hex := lt_of_not_ge hn
  let y (n : ℕ) := leastPositive (S n)
  let T (n : ℕ) := ⌊cutoff * n⌋₊
  let G (n : ℕ) := (n + y n - 1) / 3
  let A (n : ℕ) := 2 * T n - G n + y n
  let K (n : ℕ) := A n / y n + 1
  let W (n : ℕ) := K n * y n
  let q (n : ℕ) := T n - W n
  have hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 0) := hP.scale
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 cutoff) :=
    tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (by norm_num [cutoff])))
  have hG : Tendsto (fun n => (G n : ℝ) / n) U (𝓝 (1 / 3)) := by
    have h' : Tendsto (fun n => (3 * (G n : ℝ) - y n) / n) U (𝓝 1) := by
      refine tendsto_div_of_abs_sub_le (K := 3) hP.le_atTop ?_
      filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
      have hdiv := Nat.div_add_mod (n + y n - 1) 3
      have hrem := Nat.mod_lt (n + y n - 1) (by decide : 0 < 3)
      have hEq : 3 * G n + (n + y n - 1) % 3 + 1 = n + y n := by
        change 3 * G n + (n + y n - 1) % 3 = n + y n - 1 at hdiv
        omega
      have hreal : (3 : ℝ) * (G n : ℝ) + ((n + y n - 1) % 3 : ℕ) + 1 =
          (n : ℝ) + y n := by exact_mod_cast hEq
      have hrem' : (((n + y n - 1) % 3 : ℕ) : ℝ) ≤ 2 := by
        exact_mod_cast (show (n + y n - 1) % 3 ≤ 2 by omega)
      rw [one_mul, abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((n + y n - 1) % 3)]
    have hsum := (h'.add hy).const_mul (1 / 3 : ℝ)
    convert hsum using 1
    · ext n
      ring
    · norm_num
  have h2T : Tendsto (fun n => ((2 * T n : ℕ) : ℝ) / n) U (𝓝 (2 * cutoff)) := by
    simpa [Nat.cast_mul, mul_div_assoc] using hT.const_mul 2
  obtain ⟨-, hTG⟩ := sub_cutoff_limit hP.le_atTop h2T hG (by norm_num [cutoff])
  have hA : Tendsto (fun n => (A n : ℝ) / n) U (𝓝 (2 * cutoff - 1 / 3)) := by
    simpa [A, Nat.cast_add, add_div] using hTG.add hy
  have hclose : ∀ᶠ n in (U : Filter ℕ), A n < W n ∧ W n ≤ A n + y n := by
    filter_upwards [hS] with n hSn
    have hdiv := Nat.div_add_mod (A n) (y n)
    have hrem := Nat.mod_lt (A n) (show 0 < y n from hSn.2)
    have hEq : W n = y n * (A n / y n) + y n := by
      dsimp [W, K]
      ring
    omega
  have hW : Tendsto (fun n => (W n : ℝ) / n) U (𝓝 (2 * cutoff - 1 / 3)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA (by simpa using hA.add hy) ?_ ?_
    · filter_upwards [hclose] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn.1.le) (Nat.cast_nonneg n)
    · filter_upwards [hclose] with n hn
      rw [← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn.2) (Nat.cast_nonneg n)
  obtain ⟨hWT, hq⟩ := sub_cutoff_limit hP.le_atTop hT hW (by norm_num [cutoff])
  have hq' : Tendsto (fun n => (q n : ℝ) / n) U (𝓝 (1 / 3 - cutoff)) := by
    have heq : cutoff - (2 * cutoff - 1 / 3) = 1 / 3 - cutoff := by ring
    rwa [heq] at hq
  have hqP := profileAlongCutoffs U S P hP.toIsProfile q _ hq'
  have hTP := profileAlongCutoffs U S P hP.toIsProfile T _ hT
  have hgate := htripled U S P 0 hP hS le_rfl (by norm_num [shortEnd]) hex
    (1 / 1000) (by norm_num)
  have hsum := hqP.add (hW.const_mul ((3 / 8 + 1 / 1000) / 2))
  have hcount := le_of_tendsto_of_tendsto hTP hsum (by
    filter_upwards [hS, hWT, hclose, hgate] with n hSn hWTn hcloseN hgateN
    have hf := finite_reverse (rate := 3 / 8 + 1 / 1000) (leastPositive_mem hSn.2)
      hSn.2 hWTn ?_
    · rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hf (Nat.cast_nonneg n)
    · intro i hi
      have hKpos : 0 < K n := Nat.succ_pos _
      have hyN : 0 < y n := hSn.2
      have hleft := Nat.mul_le_mul_right (y n) hi.le
      have hright := Nat.mul_le_mul_right (y n) (show K n - 1 - i ≤ K n by omega)
      have hpair : i * y n + (K n - 1 - i) * y n + y n = W n := by
        rw [← Nat.add_mul, ← Nat.succ_mul]
        congr 1
        omega
      have hGn := Nat.div_add_mod (n + y n - 1) 3
      change 3 * G n + (n + y n - 1) % 3 = n + y n - 1 at hGn
      apply hgateN _ _ (Nat.sub_le _ _) (Nat.sub_le _ _)
      change 3 * (T n - i * y n + (T n - (K n - 1 - i) * y n)) + 1 ≤ n + y n
      have hstrict : 2 * T n - G n + y n < W n := hcloseN.1
      have hKW : K n * y n ≤ T n := hWTn
      omega)
  have hp := hsparse U S P 0 hP hS le_rfl (by norm_num [cutoff]) hex
    (1 / 3 - cutoff) (by norm_num [cutoff]) (by norm_num [cutoff])
  have hnum : sparseEnvelope (1 / 3 - cutoff) +
      ((3 / 8 + 1 / 1000) / 2) * (2 * cutoff - 1 / 3) ≤ bound := by
    norm_num [cutoff, bound, sparseEnvelope]
  linarith

/-- At positive scale the uniform finite cap implies the tripled-window cap after inward trim. -/
theorem tripledWindowGate_of_finite (htripled : FiniteTripledGate) :
    TripledWindowGate 0 shortEnd (3 / 8) := by
  intro U S P a hP hS ha hlo hhi hex t u ht hu htc huc hbud
  let y (n : ℕ) := leastPositive (S n)
  have hy : IsActualPeriod U S y a := minimumPeriod hP (hS.mono fun _ hn => hn.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let sample : Fin 6 → ℝ := ![t, u, t, u, t, u]
  have hsample (i : Fin 6) : 0 ≤ sample i := by
    fin_cases i <;> first | exact ht | exact hu
  have hsum : (∑ i, sample i) ≤ 1 + a := by
    simp [sample, Fin.sum_univ_succ]
    linarith
  obtain ⟨T, hTle, -, hbudget, horder, hcard⟩ := inwardTrim U S P y a (fun n => n) 1 6
    sample hP.toIsProfile hy hone (by linarith) hsample hsum
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : 0 < ε / a := div_pos hε ha
  have hfinite := htripled U S P a hP hS hlo hhi hex (ε / a) hη
  have hle : ∀ᶠ n in (U : Filter ℕ),
      ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) / n +
        ((rowResidues (S n) (y n) (T 1 n)).card : ℝ) / n ≤
        (3 / 8 + ε / a) * ((y n : ℝ) / n) := by
    filter_upwards [hbudget, hfinite] with n hn hfn
    have heq (i j : Fin 6) (h : sample i = sample j) : T i n = T j n :=
      le_antisymm (horder i j h.le n) (horder j i h.ge n)
    have hT₂ := heq 2 0 rfl
    have hT₃ := heq 3 1 rfl
    have hT₄ := heq 4 0 rfl
    have hT₅ := heq 5 1 rfl
    have hs : (∑ i, T i n) = 3 * (T 0 n + T 1 n) := by
      rw [Fin.sum_univ_six, hT₂, hT₃, hT₄, hT₅]
      omega
    rw [hs] at hn
    have hcut (i : Fin 6) (hi : sample i ≤ cutoff) : T i n ≤ ⌊cutoff * n⌋₊ :=
      Nat.le_floor ((hTle i n).trans (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg n)))
    have hcount := hfn (T 0 n) (T 1 n) (hcut 0 htc) (hcut 1 huc) hn
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcount (Nat.cast_nonneg n)
  have hlim := le_of_tendsto_of_tendsto ((hcard 0).add (hcard 1))
    (hy.tendsto.const_mul (3 / 8 + ε / a)) hle
  refine hlim.trans_eq ?_
  rw [add_mul, div_mul_cancel₀ ε ha.ne']

/-- The full first scale range, from its sparse-prefix and finite tripled-pair gates. -/
theorem smallRange (hsparse : SparsePrefixGate) (htripled : FiniteTripledGate) :
    ScaledPrefixBound 4620 cutoff bound 0 shortEnd := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS ha _ hhi hex
  have hpositive := tripledWindowGate_of_finite htripled
  apply (not_lt_of_ge ?_) hex
  rcases eq_or_lt_of_le ha with rfl | ha'
  · exact zeroScale_profile hsparse htripled hP hS
  rcases le_or_gt a smallMeshStart with h | h
  · exact smallPositive_profile hsparse hpositive hP hS ha' h
  · exact (smallMeshRange hsparse hpositive).profile_le hP hS h.le hhi

end Erdos361.Row2
