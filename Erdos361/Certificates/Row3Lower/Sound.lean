module

public import Erdos361.Certificates.Row3Lower.Checker
public import Erdos361.Certificates.Dual
import Erdos361.Certificates.T7Windows.Sound
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of the lower scale certificate of Row 3 -/

@[expose] public section

namespace Erdos361.Certificates.Row3Lower

def binMass (G : ℕ → ℝ) (i : ℕ) : ℝ := G i - G (i + 1)

def windowValue (L : Cell) (G : ℕ → ℝ) (i p : ℕ) : ℝ :=
  G i - G (min L.size (i + p * L.mesh))

def rowValue (L : Cell) (G : ℕ → ℝ) : Row → ℝ
  | .width i | .short i | .finite _ i | .finiteShort _ i => binMass G i
  | .translate i => binMass G i - binMass G (i - L.mesh)
  | .pair _ p i j => windowValue L G i p + windowValue L G j p
  | .pure w | .physical w | .infinite w => windowValue L G w.index w.period

noncomputable def realBound (L : Cell) (r : Row) (a : ℝ) : ℝ :=
  constant L r + (slope L r : ℝ) * a

theorem sum_bins (G : ℕ → ℝ) (n : ℕ) :
    ∑ x ∈ Finset.range n, binMass G x = G 0 - G n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, binMass]
    ring

private theorem sum_point (L : Cell) (G : ℕ → ℝ) {i : ℕ} (hi : i < L.size) :
    ∑ x ∈ Finset.range L.size, (pointCoeff i x : ℝ) * binMass G x = binMass G i := by
  classical
  simp [pointCoeff, Int.cast_ite, ite_mul, Finset.mem_range, hi]

private theorem sum_window (L : Cell) (G : ℕ → ℝ) {i : ℕ} (hi : i < L.size) (p : ℕ) :
    ∑ x ∈ Finset.range L.size, (windowCoeff L i p x : ℝ) * binMass G x = windowValue L G i p := by
  classical
  have hf : (Finset.range L.size).filter (fun x => i ≤ x ∧ x < i + p * L.mesh) =
      Finset.Ico i (min L.size (i + p * L.mesh)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  calc
    _ = ∑ x ∈ Finset.range L.size, if i ≤ x ∧ x < i + p * L.mesh then binMass G x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : i ≤ x ∧ x < i + p * L.mesh <;> simp [windowCoeff, hx]
    _ = _ := by
      rw [← Finset.sum_filter, hf, Finset.sum_Ico_eq_sub _ (by omega), sum_bins, sum_bins]
      unfold windowValue
      ring

private theorem rowSum_eq (L : Cell) (G : ℕ → ℝ) {choices : List (Power × Bool)}
    {r : Row} (hr : rowOK L choices r = true) :
    ∑ x ∈ Finset.range L.size, (coeff L x r : ℝ) * binMass G x = rowValue L G r := by
  cases r with
  | width i | short i =>
    simp only [rowOK, Nat.blt_eq] at hr
    exact sum_point L G hr
  | translate i =>
    simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
    simp only [coeff, rowValue, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [sum_point L G hr.2, sum_point L G (show i - L.mesh < L.size by omega)]
  | pair q p i j =>
    simp only [rowOK, Bool.and_eq_true, Nat.blt_eq] at hr
    simp only [coeff, rowValue, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [sum_window L G hr.1.1.1 p, sum_window L G hr.1.1.2 p]
  | pure w | physical w | infinite w =>
    simp only [rowOK, powerOK, Bool.and_eq_true, Nat.blt_eq] at hr
    exact sum_window L G (by omega : w.index < L.size) w.period
  | finite w j | finiteShort w j =>
    simp only [rowOK, Bool.and_eq_true, Nat.blt_eq] at hr
    simpa only [coeff, rowValue] using sum_point L G hr.2

private theorem load_cast (L : Cell) (x : ℕ) (rows : List (Row × ℕ)) :
    (load L rows x : ℝ) = (rows.map fun r => (r.2 : ℝ) * (coeff L x r.1 : ℝ)).sum := by
  induction rows with
  | nil => simp [load]
  | cons r rows ih =>
    change ((Int.mul r.2 (coeff L x r.1) + load L rows x : ℤ) : ℝ) =
      (r.2 : ℝ) * (coeff L x r.1 : ℝ) + (rows.map fun s => (s.2 : ℝ) * (coeff L x s.1 : ℝ)).sum
    rw [Int.mul_def, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih]

private theorem cost_cast (L : Cell) (a : ℚ) (rows : List (Row × ℕ)) :
    (cost L rows a : ℝ) = (rows.map fun r => (r.2 : ℝ) * realBound L r.1 (a : ℝ)).sum := by
  induction rows with
  | nil => simp [cost]
  | cons r rows ih =>
    change ((r.2 * bound L r.1 a + cost L rows a : ℚ) : ℝ) =
      (r.2 : ℝ) * realBound L r.1 a + (rows.map fun s => (s.2 : ℝ) * realBound L s.1 a).sum
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, ih]
    simp only [bound, realBound, Rat.cast_add, Rat.cast_mul]

private theorem cost_mix (L : Cell) (lo hi θ : ℝ) (rows : List (Row × ℕ)) :
    (rows.map fun r => (r.2 : ℝ) * realBound L r.1 (θ * lo + (1 - θ) * hi)).sum =
      θ * (rows.map fun r => (r.2 : ℝ) * realBound L r.1 lo).sum +
        (1 - θ) * (rows.map fun r => (r.2 : ℝ) * realBound L r.1 hi).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold realBound
    ring

/-- A checked leaf bounds the prefix for any masses satisfying its weighted rows. -/
theorem leaf_sound {L : Cell} {choices : List (Power × Bool)} {den : ℕ} {rows : List (Row × ℕ)}
    {G : ℕ → ℝ} {a : ℝ} (h : leafOK L choices den rows = true)
    (hlo : (L.lo : ℝ) ≤ a) (hhi : a ≤ (L.hi : ℝ)) (hG : G L.size = 0)
    (hbin : ∀ x < L.size, 0 ≤ binMass G x)
    (hrow : ∀ r ∈ rows, rowOK L choices r.1 = true → rowValue L G r.1 ≤ realBound L r.1 a) :
    G 0 ≤ (goal : ℝ) := by
  simp only [leafOK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hden, hrows⟩, hloads⟩, hcostLo⟩, hcostHi⟩ := h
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
  have hcost₀ : (cost L rows L.lo : ℝ) ≤ (den : ℝ) * (goal : ℝ) := by exact_mod_cast hcostLo
  have hcost₁ : (cost L rows L.hi : ℝ) ≤ (den : ℝ) * (goal : ℝ) := by exact_mod_cast hcostHi
  rw [ha, cost_mix, ← cost_cast, ← cost_cast] at hsum
  exact le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left hcost₀ hθ₀,
      mul_le_mul_of_nonneg_left hcost₁ (sub_nonneg.mpr hθ₁)]) hden'

end Erdos361.Certificates.Row3Lower
