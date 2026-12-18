module

public import Erdos361.Exact.NinthsData
import Erdos361.Exact.SevenRampImage
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Rows.T3.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding a half-full initial interval at four ninths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Increasing the period from twice the minimum leaves the pure triple
bound unchanged. Tripling an initial interval forces a strict increase. -/
theorem ninths_parity (h : NinthsData U S P a) (ha : 2 / 15 ≤ a) (ha' : a < 1 / 7)
    (hline : ∀ t, a ≤ t → t ≤ (1 - 4 * a) / 3 → P t = (t - a) / 2)
    (hp : P ((1 + 2 * a) / 3) = ((1 - 4 * a) / 3 - a) / 2 + 2 * a / 3) : False := by
  set T := (1 + 2 * a) / 3 with hT
  have hl := hline (T / 3) (by linarith) (by linarith)
  have hr := hline ((1 - 4 * a) / 3) (by linarith) le_rfl
  obtain ⟨z, Z, hZl, hZr, hz, hZ⟩ := T3.exists_member_of_lt h.hP
    (by linarith : 0 ≤ T / 3) (by linarith : T / 3 ≤ (1 - 4 * a) / 3) (by linarith)
  have hx := leastPositive_actualPeriod h.hP (by linarith)
  have hy : IsActualPeriod U S (fun n => leastPositive (S n) + z n) (a + Z) := by
    refine ⟨(hx.mem.and hz).mono fun n hn => (S n).add_mem hn.1 hn.2, ?_, by linarith⟩
    simpa only [Nat.cast_add, add_div] using hx.tendsto.add hZ
  set t := (1 + (a + Z)) / 3 with ht
  have htri : P t - P (t - (a + Z)) ≤ (a + Z) / 3 :=
    T3.pureTriple (by norm_num : 10 ∣ 210) U S P a _ _ t h.hP
      (h.hS.mono fun _ hn => hn.1) hy (by linarith) (by linarith) (by linarith)
  have hflat : P t ≤ P T := by linarith [hline (t - (a + Z)) (by linarith) (by linarith)]
  have hzero : ∀ᶠ n in U, 0 ∈ S n := Eventually.of_forall fun n => (S n).zero_mem
  have h₀ : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) U (𝓝 0) := by simp
  have him := seven_ramp_image (x := fun _ => 0) h.hP hzero h₀ (by norm_num : 0 < 3)
    (by linarith) (show T / 3 ≤ t / 3 by linarith)
  simp only [Nat.cast_ofNat, add_zero] at him
  rw [show 3 * (t / 3) = t by linarith, show 3 * (T / 3) = T by linarith] at him
  linarith [hline (t / 3) (by linarith) (by linarith)]

end Erdos361.Reciprocal
