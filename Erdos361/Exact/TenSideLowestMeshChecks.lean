module

public import Erdos361.Certificates.Row3Lower.Data
public import Erdos361.Certificates.Row3Lower.Sound
import all Erdos361.Certificates.Row3Lower.Sound
import Erdos361.Certificates.T7Windows.Sound
import Mathlib.Tactic.Linarith

/-! # Strict leaf costs for the lower mesh of row 3 -/

@[expose] public section

namespace Erdos361.Certificates.Row3Lower

/-- Column coverage and row validity come from the mesh certificate.
Check the strict endpoint costs at every leaf. -/
def strictTree (L : Cell) : Tree → Bool
  | .leaf den rows =>
    decide (cost L rows L.lo < den * goal) && decide (cost L rows L.hi < den * goal)
  | .split _ low high => strictTree L low && strictTree L high

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem strict_records : records.all (fun r => strictTree r.1 r.2) = true := by
  decide +kernel

/-- The weighted rows cost strictly less than the benchmark throughout
the closed cell, including either endpoint. -/
theorem strict_leaf {L : Cell} {choices : List (Power × Bool)} {den : ℕ} {rows : List (Row × ℕ)}
    {G : ℕ → ℝ} {a : ℝ} (h : leafOK L choices den rows = true)
    (hs : strictTree L (.leaf den rows) = true)
    (hlo : (L.lo : ℝ) ≤ a) (hhi : a ≤ (L.hi : ℝ)) (hG : G L.size = 0)
    (hbin : ∀ x < L.size, 0 ≤ binMass G x)
    (hrow : ∀ r ∈ rows, rowOK L choices r.1 = true → rowValue L G r.1 ≤ realBound L r.1 a) :
    G 0 < (goal : ℝ) := by
  simp only [leafOK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hden, hrows⟩, hloads⟩, -⟩, -⟩ := h
  have hden' : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have hsum := mul_sum_le_of_dual_finset rows (Finset.range L.size)
    (fun r => (r.2 : ℝ)) (fun r x => (coeff L x r.1 : ℝ)) (fun r => realBound L r.1 a)
    (binMass G) (den : ℝ) (fun x hx => hbin x (Finset.mem_range.mp hx))
    (fun r _ => Nat.cast_nonneg r.2)
    (fun r hr => by rw [rowSum_eq L G (hrows r hr)]; exact hrow r hr (hrows r hr))
    (fun x hx => by
      rw [← load_cast]
      exact_mod_cast hloads x (Finset.mem_range.mp hx))
  rw [sum_bins, hG, sub_zero] at hsum
  obtain ⟨θ, hθ₀, hθ₁, ha⟩ := T7Windows.exists_mix hlo hhi
  simp only [strictTree, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hcost₀ : (cost L rows L.lo : ℝ) < (den : ℝ) * (goal : ℝ) := by exact_mod_cast hs.1
  have hcost₁ : (cost L rows L.hi : ℝ) < (den : ℝ) * (goal : ℝ) := by exact_mod_cast hs.2
  rw [ha, cost_mix, ← cost_cast, ← cost_cast] at hsum
  refine lt_of_mul_lt_mul_left (hsum.trans_lt ?_) hden'.le
  rcases le_total (cost L rows L.lo : ℝ) (cost L rows L.hi : ℝ) with h | h
  · nlinarith only [hcost₁, mul_le_mul_of_nonneg_left h hθ₀]
  · nlinarith only [hcost₀, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hθ₁)]

end Erdos361.Certificates.Row3Lower
