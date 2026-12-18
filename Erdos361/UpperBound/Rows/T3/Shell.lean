module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Shells in few classes and members of heavy bands

A shell `(τ, s]` whose members eventually lie in at most `k` classes modulo `m` carries at most
`k (s - τ)/m`: each class is an arithmetic progression of difference `m`. A band `(α, β]` of
positive mass contains members of a limiting scale `Y ∈ [α, β]`. Rows 18 and 24 argue from
both. -/

@[expose] public section

open Filter Topology

namespace Erdos361.T3

open Shared

/-- **A shell in few classes.** If eventually every member in `(τ n, s n]` lies in one of at
most `k` classes modulo `m`, the shell `(τ, s]` carries at most `k (s - τ)/m`. -/
theorem mul_shell_le_of_classes {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ s : ℝ} {m k : ℕ} (hP : StandingProfile U S P a) (hτ : 0 ≤ τ) (hτs : τ ≤ s)
    (C : ℕ → Finset (ZMod m)) (hC : ∀ᶠ n in U, (C n).card ≤ k)
    (hcls : ∀ᶠ n in U, ∀ z ∈ S n, ⌊τ * n⌋₊ < z → z ≤ ⌊s * n⌋₊ → (z : ZMod m) ∈ C n) :
    m * (P s - P τ) ≤ k * (s - τ) := by
  classical
  have hl := hP.le_atTop
  let A (n : ℕ) : Finset ℕ := (Finset.Ioc ⌊τ * n⌋₊ ⌊s * n⌋₊).filter (· ∈ S n)
  have hAcard (n : ℕ) :
      ((A n).card : ℝ) / n = prefixDensity (S n) n s - prefixDensity (S n) n τ := by
    have hfl : ⌊τ * n⌋₊ ≤ ⌊s * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hτs (Nat.cast_nonneg n))
    rw [prefixDensity, prefixDensity, ← sub_div, semigroupPrefixCard_eq_add (S n) hfl]
    push_cast
    ring
  have hA : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 (P s - P τ)) := by
    simp only [hAcard]
    exact (hP.tendsto s).sub (hP.tendsto τ)
  have hs0 : 0 ≤ s := hτ.trans hτs
  have hu : Tendsto (fun n : ℕ => ((⌊τ * n⌋₊ : ℝ) + 1) / n) U (𝓝 τ) :=
    tendsto_div_of_abs_sub_le (K := 3) hl (Eventually.of_forall fun n => by
      have := abs_floor_sub_le hτ n
      rw [abs_le] at this ⊢
      constructor <;> linarith)
  have hv : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hs0))
  have hm : Tendsto (fun n : ℕ => (m : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hl
  have hrhs : Tendsto (fun n : ℕ =>
      k * max 0 ((⌊s * n⌋₊ : ℝ) / n - ((⌊τ * n⌋₊ : ℝ) + 1) / n + m / n)) U
      (𝓝 (k * max 0 (s - τ))) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := (0 : ℝ))).max ((hv.sub hu).add hm)).const_mul (k : ℝ)
  have hev : ∀ᶠ n in U, (m : ℝ) * (((A n).card : ℝ) / n) ≤
      k * max 0 ((⌊s * n⌋₊ : ℝ) / n - ((⌊τ * n⌋₊ : ℝ) + 1) / n + m / n) := by
    filter_upwards [hcls, hC, hl (eventually_gt_atTop 0)] with n hn hCn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    -- Each class of the shell is an arithmetic progression.
    have hfiber (c : ZMod m) : (m : ℝ) * ((A n).filter fun z : ℕ => (z : ZMod m) = c).card ≤
        max 0 ((⌊s * n⌋₊ : ℝ) - ((⌊τ * n⌋₊ : ℝ) + 1) + m) := by
      have hcard := Shared.mul_card_le_of_modEq (F := (A n).filter fun z : ℕ => (z : ZMod m) = c)
        (A := (⌊τ * n⌋₊ : ℤ) + 1) (B := ⌊s * n⌋₊) (e := m)
        (fun z hz => by
          obtain ⟨hzA, -⟩ := Finset.mem_filter.mp hz
          obtain ⟨hzI, -⟩ := Finset.mem_filter.mp hzA
          obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hzI
          exact ⟨by omega, by exact_mod_cast h₂⟩)
        (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' m).mp (by
          rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hz').2]))
      exact_mod_cast hcard
    have hsplit := Finset.card_eq_sum_card_fiberwise (s := A n) (t := C n)
      (f := fun z : ℕ => (z : ZMod m)) fun z hz => by
        obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
        exact hn z hzS (Finset.mem_Ioc.mp hzI).1 (Finset.mem_Ioc.mp hzI).2
    have hsum : (m : ℝ) * (A n).card ≤
        k * max 0 ((⌊s * n⌋₊ : ℝ) - ((⌊τ * n⌋₊ : ℝ) + 1) + m) := by
      rw [hsplit, Nat.cast_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun c _ => hfiber c).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCn) (le_max_left _ _)
    rw [show max 0 ((⌊s * n⌋₊ : ℝ) / n - ((⌊τ * n⌋₊ : ℝ) + 1) / n + m / n) =
        max 0 ((⌊s * n⌋₊ : ℝ) - ((⌊τ * n⌋₊ : ℝ) + 1) + m) / n by
      rw [← max_div_div_right hn'.le, zero_div]
      congr 1
      ring, mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right hsum hn'.le
  have hlim := le_of_tendsto_of_tendsto (hA.const_mul (m : ℝ)) hrhs hev
  rwa [max_eq_right (by linarith)] at hlim

/-- **A shell in one class.** If eventually every member in `(τ n, s n]` lies in one class
modulo `m`, the shell `(τ, s]` carries at most `(s - τ)/m`. -/
theorem mul_shell_le_of_class {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ s : ℝ} {m : ℕ} (hP : StandingProfile U S P a) (hτ : 0 ≤ τ) (hτs : τ ≤ s)
    (c : ℕ → ZMod m)
    (hcls : ∀ᶠ n in U, ∀ z ∈ S n, ⌊τ * n⌋₊ < z → z ≤ ⌊s * n⌋₊ → (z : ZMod m) = c n) :
    m * (P s - P τ) ≤ s - τ := by
  classical
  have := mul_shell_le_of_classes (k := 1) hP hτ hτs (fun n => {c n})
    (Eventually.of_forall fun n => by simp)
    (hcls.mono fun n hn z hz h₁ h₂ => Finset.mem_singleton.mpr (hn z hz h₁ h₂))
  simpa using this

/-- **A member of a heavy band.** If `P(α) < P(β)` with `0 ≤ α ≤ β`, some members `y n` have a
limiting scale `Y ∈ [α, β]`. -/
theorem exists_member_of_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a α β : ℝ} (hP : StandingProfile U S P a) (hα : 0 ≤ α) (hαβ : α ≤ β) (hlt : P α < P β) :
    ∃ (y : ℕ → ℕ) (Y : ℝ), α ≤ Y ∧ Y ≤ β ∧ (∀ᶠ n in U, y n ∈ S n) ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y) := by
  classical
  have hl := hP.le_atTop
  let A (n : ℕ) : Finset ℕ := (Finset.Ioc ⌊α * n⌋₊ ⌊β * n⌋₊).filter (· ∈ S n)
  have hAcard (n : ℕ) :
      ((A n).card : ℝ) / n = prefixDensity (S n) n β - prefixDensity (S n) n α := by
    have hfl : ⌊α * n⌋₊ ≤ ⌊β * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg n))
    rw [prefixDensity, prefixDensity, ← sub_div, semigroupPrefixCard_eq_add (S n) hfl]
    push_cast
    ring
  have hA : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 (P β - P α)) := by
    simp only [hAcard]
    exact (hP.tendsto β).sub (hP.tendsto α)
  have hne : ∀ᶠ n in U, (A n).Nonempty := by
    filter_upwards [hA.eventually (lt_mem_nhds (sub_pos.mpr hlt))] with n hn
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty] at hn
    simp at hn
  let y (n : ℕ) : ℕ := if h : (A n).Nonempty then (A n).min' h else 0
  have hyA : ∀ᶠ n in U, y n ∈ A n := by
    filter_upwards [hne] with n hn
    simp only [y, hn, ↓reduceDIte]
    exact (A n).min'_mem hn
  obtain ⟨Y, hαY, hYβ, hY⟩ := Shared.boundedTendsto U (fun n => (y n : ℝ) / n) α β (by
    filter_upwards [hyA, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    obtain ⟨hI, -⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hI
    have h₁' : α * n < y n := (Nat.lt_floor_add_one (α * n)).trans_le (by exact_mod_cast h₁)
    have h₂' : (y n : ℝ) ≤ β * n :=
      (Nat.cast_le.mpr h₂).trans (Nat.floor_le (mul_nonneg (hα.trans hαβ) hn'.le))
    exact ⟨(le_div_iff₀ hn').mpr h₁'.le, (div_le_iff₀ hn').mpr h₂'⟩)
  exact ⟨y, Y, hαY, hYβ, hyA.mono fun n hn => (Finset.mem_filter.mp hn).2, hY⟩

end Erdos361.T3
