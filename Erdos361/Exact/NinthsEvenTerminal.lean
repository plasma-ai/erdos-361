module

public import Erdos361.Exact.NinthsData
import Erdos361.UpperBound.Rows.T3.Shell
import Mathlib.Tactic.Linarith

/-! # The terminal interval at four ninths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Four reversed windows leave at least `1/9 - a` in the terminal interval. -/
theorem ninths_terminal_count (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (ha : 2 / 21 ≤ a) (hu : a < 1 / 9) :
    1 / 9 - a ≤ P (4 / 9) - P ((1 + 7 * a) / 4) := by
  have hpair : WindowPairCap P a := fun u v hu hv huv =>
    hc (leastPositive_actualPeriod D.hP (by linarith)) u v hu hv huv (by linarith)
  have ht := windowBound D.hP D.ha hpair ((1 + 7 * a) / 4) 4
    (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at ht
  linarith [D.hm]

/-- If a translate of a filled parity interval covered the reflection of the terminal
interval, all its members would have the same parity. Its mass exceeds half its length. -/
theorem ninths_even_terminal {L R M : ℝ} {m : ℕ → ℕ} {k : ℕ} {ρ : ZMod 2}
    (D : NinthsData U S P a) (hu : a < 1 / 9)
    (hfill : ∀ lo hi : ℝ, L < lo → hi < R → ∀ᶠ n : ℕ in U, ∀ z : ℕ,
      (z : ZMod 2) = k * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n)
    (hm : ∀ᶠ n in U, m n ∈ S n) (hM : Tendsto (fun n => (m n : ℝ) / n) U (𝓝 M))
    (hM1 : M < 5 / 9) (hsh : 1 / 9 - a ≤ P (4 / 9) - P ((1 + 7 * a) / 4))
    (hlo : L + M < 5 / 9) : R + M ≤ 1 - (1 + 7 * a) / 4 := by
  by_contra! hhi
  obtain ⟨lo, hL, hlo'⟩ := exists_between (show L < 5 / 9 - M by linarith)
  obtain ⟨hi, hhi', hR⟩ := exists_between (show 1 - (1 + 7 * a) / 4 - M < R by linarith)
  have hwin := hM.eventually (Ioo_mem_nhds (show 1 - (1 + 7 * a) / 4 - hi < M by linarith)
    (show M < 5 / 9 - lo by linarith))
  have hcls : ∀ᶠ n in U, ∀ z ∈ S n, ⌊(1 + 7 * a) / 4 * n⌋₊ < z →
      z ≤ ⌊(4 / 9 : ℝ) * n⌋₊ → (z : ZMod 2) = n - (m n : ZMod 2) - k * ρ + 1 := by
    filter_upwards [hfill lo hi hL hR, hm, hwin, hM.eventually (gt_mem_nhds hM1),
      D.hP.omits, D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hm' hw hmn hnS hn0
    intro z hz hz₁ hz₂
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h₁ := (lt_div_iff₀ hn').mp hw.1
    have h₂ := (div_lt_iff₀ hn').mp hw.2
    have h₃ := (div_lt_iff₀ hn').mp hmn
    have hzlo : (1 + 7 * a) / 4 * n < z := (Nat.floor_lt (by nlinarith [D.ha])).mp hz₁
    have hzhi : (z : ℝ) ≤ 4 / 9 * n := (Nat.le_floor_iff (by positivity)).mp hz₂
    have hle : m n + z ≤ n := by exact_mod_cast (show (m n : ℝ) + z ≤ n by linarith)
    have hpar : ∀ x y t r : ZMod 2, x ≠ y - t - r + 1 → y - (t + x) = r := by decide
    by_contra hne
    have hmem := hn (n - (m n + z)) (by rw [Nat.cast_sub hle, Nat.cast_add]; exact hpar _ _ _ _ hne)
      (by rw [Nat.cast_sub hle, Nat.cast_add]; linarith)
      (by rw [Nat.cast_sub hle, Nat.cast_add]; linarith)
    have hsum := (S n).add_mem hmem ((S n).add_mem hm' hz)
    rw [Nat.sub_add_cancel hle] at hsum
    exact hnS hsum
  have h := T3.mul_shell_le_of_class D.hP (by linarith [D.ha] : 0 ≤ (1 + 7 * a) / 4)
    (show (1 + 7 * a) / 4 ≤ 4 / 9 by linarith)
    (fun n => (n : ZMod 2) - (m n : ZMod 2) - (k : ZMod 2) * ρ + 1) hcls
  push_cast at h
  linarith

end Erdos361.Reciprocal
