module

public import Erdos361.UpperBound.Outer.Rows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: range A from the finite tripled pair

The mesh on the scales `a ∈ [0, 11/500]`. With `x` the least member and `C = ⌊c n⌋`, the
windows of length `x` ending at `E - i x` for `i < C / x` are paired in reverse. The end
`E ≤ C` is the largest one whose pairs meet the tripled budget `3 (u + v) + 1 ≤ n + x`. The
finite tripled pair at rate `β + η`, with `β = 24/67`, bounds every pair, so the prefix
through `E` has at most `(β + η) E / 2` members. The shift `C - E` is paid by the slack of the
remainder `C - x ⌊C / x⌋` as long as `x ≤ (1 - 3c) n / (5 - 3β) = 1273 n / 57860`, so
`P(c) ≤ (β + η) c / 2 = μ + c η / 2`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row3

open Shared

/-- The finite tripled-pair estimate of row 3 at rate `24/67`, uniform in the two cutoffs and
including scale zero, on the scales of ranges A and B and of the gap of range C. -/
def FiniteTripledGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → a ≤ 19 / 440 → 3 / 55 < P (67 / 220) →
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ u v : ℕ, u ≤ ⌊67 / 220 * (n : ℝ)⌋₊ →
      v ≤ ⌊67 / 220 * (n : ℝ)⌋₊ →
      3 * (u + v) + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) v).card : ℝ) ≤
        (24 / 67 + η) * leastPositive (S n)

/-- The finite mesh: a cap on the tripled pairs below `C ≤ c N` at a rate `≥ 24/67` bounds the
prefix through `C` by half the rate, up to one, when the least member is at most `1273 N / 57860`. -/
theorem finite_mesh {S : AddSubmonoid ℕ} {N C : ℕ} {rate : ℝ} (hx : 0 < leastPositive S)
    (hrate : 24 / 67 ≤ rate) (hC : 220 * C ≤ 67 * N)
    (hsmall : 220 * (2 * leastPositive S + 3) ≤ 19 * N)
    (hscale : 57860 * leastPositive S ≤ 1273 * N)
    (hgate : ∀ u v : ℕ, u ≤ C → v ≤ C → 3 * (u + v) + 1 ≤ N + leastPositive S →
      ((rowResidues S (leastPositive S) u).card : ℝ) +
        ((rowResidues S (leastPositive S) v).card : ℝ) ≤ rate * leastPositive S) :
    (semigroupPrefixCard S C : ℝ) ≤ rate / 2 * C + 1 := by
  have hmem := Row2.leastPositive_mem hx
  have hzero (T : ℕ) (hT : T < leastPositive S) : semigroupPrefixCard S T = 0 := by
    by_contra h
    have := (leastPositive_le_of_semigroupPrefixCard_pos (Nat.pos_of_ne_zero h)).2
    omega
  generalize leastPositive S = x at hx hsmall hscale hgate hmem hzero
  let K := C / x
  let G := (N + x - 1) / 3
  let E := min C ((G + (K - 1) * x) / 2)
  have hKx : K * x ≤ C := Nat.div_mul_le_self C x
  have hrem : C < K * x + x := by
    have h₁ := Nat.div_add_mod C x
    have h₂ := Nat.mod_lt C hx
    have h₃ : K * x = x * (C / x) := Nat.mul_comm _ _
    omega
  have hrate0 : 0 ≤ rate := le_trans (by norm_num) hrate
  rcases Nat.eq_zero_or_pos K with hK | hK
  · rw [hzero C (by rw [hK, zero_mul, zero_add] at hrem; exact hrem), Nat.cast_zero]
    positivity
  have hK1 : (K - 1) * x + x = K * x := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hK]
  have hG := Nat.div_add_mod (N + x - 1) 3
  have hG' := Nat.mod_lt (N + x - 1) (by decide : 0 < 3)
  change 3 * G + (N + x - 1) % 3 = N + x - 1 at hG
  have hEC : E ≤ C := min_le_left _ _
  have hEG : 2 * E ≤ G + (K - 1) * x := by
    have := min_le_right C ((G + (K - 1) * x) / 2)
    omega
  have hWE : K * x ≤ E := by
    apply le_min hKx
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    omega
  have hreverse := Row2.finite_reverse (rate := rate) hmem hx hWE fun i hi => by
    have hsum : i * x + (K - 1 - i) * x = (K - 1) * x := by
      rw [← Nat.add_mul]
      congr 1
      omega
    apply hgate _ _ ((Nat.sub_le _ _).trans hEC) ((Nat.sub_le _ _).trans hEC)
    omega
  rw [hzero (E - K * x) (by omega), Nat.cast_zero, zero_add] at hreverse
  have hshift : 67 * (C - E) ≤ 12 * (C - K * x) + 67 := by
    rcases min_choice C ((G + (K - 1) * x) / 2) with h | h
    · change E = C at h
      omega
    · change E = (G + (K - 1) * x) / 2 at h
      omega
  have hshift' : (67 : ℝ) * ((C - E : ℕ) : ℝ) ≤ 12 * ((C - K * x : ℕ) : ℝ) + 67 := by
    exact_mod_cast hshift
  have hprefix : (semigroupPrefixCard S C : ℝ) ≤ semigroupPrefixCard S E + ((C - E : ℕ) : ℝ) := by
    exact_mod_cast semigroupPrefixCard_le_add S hEC
  have hW : ((C - K * x : ℕ) : ℝ) = C - ((K * x : ℕ) : ℝ) := Nat.cast_sub hKx
  have hW0 : ((K * x : ℕ) : ℝ) ≤ C := by exact_mod_cast hKx
  rw [hW] at hshift'
  have hslack : 12 / 67 * ((C : ℝ) - ((K * x : ℕ) : ℝ)) ≤ rate / 2 * ((C : ℝ) - ((K * x : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hsplit : rate / 2 * ((K * x : ℕ) : ℝ) + rate / 2 * ((C : ℝ) - ((K * x : ℕ) : ℝ)) =
      rate / 2 * C := by ring
  linarith

/-- Range A: the scales `a ≤ 11/500` give row 3's bound from the finite tripled pair. -/
theorem small_of_gate (htripled : FiniteTripledGate) :
    ScaledPrefixBound 60060 (67 / 220) (3 / 55) 0 (11 / 500) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS ha _ hhi hex
  set η := P (67 / 220) - 3 / 55 with hηdef
  have hη : 0 < η := sub_pos.mpr hex
  have hC : Tendsto (fun n : ℕ => (⌊67 / 220 * (n : ℝ)⌋₊ : ℝ) / n) U (𝓝 (67 / 220)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
  have hscale : ∀ᶠ n in (U : Filter ℕ), (leastPositive (S n) : ℝ) / n < 1273 / 57860 :=
    hP.scale.eventually (gt_mem_nhds (by linarith))
  have hcount : ∀ᶠ n in (U : Filter ℕ), prefixDensity (S n) n (67 / 220) ≤
      (24 / 67 + η) / 2 * ((⌊67 / 220 * (n : ℝ)⌋₊ : ℝ) / n) + 1 / n := by
    filter_upwards [hS, hscale, hP.le_atTop (eventually_ge_atTop 100),
      htripled U S P a hP hS ha (by linarith) hex η hη] with n hSn hsn hn hgate
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlt : 57860 * leastPositive (S n) < 1273 * n := by
      have h := (div_lt_iff₀ hn').mp hsn
      have h' : (57860 : ℝ) * leastPositive (S n) < 1273 * n := by linarith
      exact_mod_cast h'
    have hCn : 220 * ⌊67 / 220 * (n : ℝ)⌋₊ ≤ 67 * n := by
      have h := Nat.floor_le (show (0 : ℝ) ≤ 67 / 220 * n by positivity)
      have h' : (220 : ℝ) * (⌊67 / 220 * (n : ℝ)⌋₊ : ℝ) ≤ ((67 * n : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h'
    have hmesh := finite_mesh hSn.2 (by linarith) hCn (by omega) hlt.le hgate
    unfold prefixDensity
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right hmesh (Nat.cast_nonneg n)
  have hlim := le_of_tendsto_of_tendsto (hP.tendsto (67 / 220))
    ((hC.const_mul ((24 / 67 + η) / 2)).add hinv) hcount
  rw [add_zero] at hlim
  linarith

end Erdos361.Row3
