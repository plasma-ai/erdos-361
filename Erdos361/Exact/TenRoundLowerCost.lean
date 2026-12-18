module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Distinct sums in lists of bands

The first band in a list of length j has endpoints ju + s and
jv - t, where (s,t) is the first pair in the list. For a fixed
label total, test which budgets suffice for the displacement from
either set of unshifted endpoints. All budgets are doubled.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal.TenBands

def sites (u v : ℕ) : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | p :: ps => Icc ((ps.length + 1) * u + p.1) ((ps.length + 1) * v - p.2) ∪ sites u v ps

/-- Twice the minimum total offset of m distinct sites starting at s. -/
def cost (s m : ℕ) : ℕ := 2 * m * s + m * (m - 1)

/-- Split off the multiplicity of the largest label. -/
def fits (f : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], k, _ => k == 0
  | p :: ps, k, d =>
    let j := ps.length + 1
    (List.range (k / j + 1)).any fun m =>
      decide (cost (f p) m ≤ d) && fits f ps (k - m * j) (d - cost (f p) m)

private theorem fits_cons {f : ℕ × ℕ → ℕ} {p : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    {k m d : ℕ} (h : cost (f p) m ≤ d) (h' : fits f ps k (d - cost (f p) m)) :
    fits f (p :: ps) (m * (ps.length + 1) + k) d := by
  rw [fits, List.any_eq_true]
  refine ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
  · apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    exact Nat.le_add_right _ _
  · simpa [h] using h'

private theorem sum_low {B : Finset ℕ} {a : ℕ} (h : ∀ x ∈ B, a ≤ x) :
    2 * (B.card * a) + B.card * (B.card - 1) ≤ 2 * ∑ x ∈ B, x := by
  induction B using Finset.induction_on_min generalizing a with
  | empty => simp
  | insert x B hmin ih =>
    have hx : x ∉ B := fun h => (Nat.lt_irrefl x) (hmin x h)
    have ha := h x (mem_insert_self x B)
    have hb := ih (a := x + 1) hmin
    rw [card_insert_of_notMem hx, sum_insert hx, Nat.add_sub_cancel]
    nlinarith only [hb, ha, Nat.mul_le_mul_left B.card ha,
      Nat.mul_le_mul_left B.card (show B.card ≤ B.card - 1 + 1 by omega)]

private theorem sum_high {B : Finset ℕ} {a b : ℕ} (h : ∀ x ∈ B, x + b ≤ a) :
    2 * (∑ x ∈ B, x) + cost b B.card ≤ 2 * (B.card * a) := by
  induction B using Finset.induction_on_max generalizing b with
  | empty => simp [cost]
  | insert x B hmax ih =>
    have hx : x ∉ B := fun h => (Nat.lt_irrefl x) (hmax x h)
    have ha := h x (mem_insert_self x B)
    have hb := ih (b := b + 1) (fun y hy => by have := hmax y hy; omega)
    rw [card_insert_of_notMem hx, sum_insert hx]
    unfold cost at hb ⊢
    rw [Nat.add_sub_cancel]
    nlinarith only [hb, ha,
      Nat.mul_le_mul_left B.card (show B.card ≤ B.card - 1 + 1 by omega)]

/-- Any selected subset has a total label k. Its distances from ku
and kv are at least the corresponding costs in the finite test. -/
theorem bounds {ps : List (ℕ × ℕ)} {u v : ℕ} {B : Finset ℕ}
    (hB : B ⊆ sites u v ps) (hv : ∀ p ∈ ps, p.2 ≤ v) :
    ∃ k, k * u ≤ ∑ x ∈ B, x ∧ (∑ x ∈ B, x) ≤ k * v ∧
      (∀ d : ℕ, 2 * (∑ x ∈ B, x) ≤ 2 * (k * u) + d → fits Prod.fst ps k d) ∧
      (∀ d : ℕ, 2 * (k * v) ≤ 2 * (∑ x ∈ B, x) + d → fits Prod.snd ps k d) := by
  induction ps generalizing B with
  | nil =>
    have h : B = ∅ := by simpa [sites] using hB
    exact ⟨0, by simp [h, fits]⟩
  | cons p ps ih =>
    let j := ps.length + 1
    let A := Icc (j * u + p.1) (j * v - p.2)
    let X := B ∩ A
    let Y := B \ A
    have hs : (∑ x ∈ X, x) + (∑ x ∈ Y, x) = ∑ x ∈ B, x :=
      sum_inter_add_sum_sdiff B A (fun x => x)
    have hY : Y ⊆ sites u v ps := by
      intro y hy
      obtain ⟨hyB, hyA⟩ := mem_sdiff.mp hy
      exact (mem_union.mp (hB hyB)).resolve_left hyA
    obtain ⟨k, hkl, hku, hl, hu⟩ := ih hY (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    have hx (x : ℕ) (h : x ∈ X) := mem_Icc.mp (mem_inter.mp h).2
    have hp : p.2 ≤ j * v := (hv p (by simp)).trans (Nat.le_mul_of_pos_left v (Nat.succ_pos ps.length))
    have hbot : 2 * ((X.card * j) * u) + cost p.1 X.card ≤ 2 * ∑ x ∈ X, x := by
      unfold cost
      nlinarith only [sum_low (fun x h => (hx x h).1)]
    have htop : 2 * (∑ x ∈ X, x) + cost p.2 X.card ≤ 2 * ((X.card * j) * v) := by
      rw [Nat.mul_assoc]
      exact sum_high (fun x h => by have := (hx x h).2; omega)
    refine ⟨X.card * (ps.length + 1) + k, ?_, ?_, ?_, ?_⟩
    · rw [Nat.add_mul]
      unfold j at hbot
      omega
    · rw [Nat.add_mul]
      unfold j at htop
      omega
    · intro d hd
      rw [Nat.add_mul] at hd
      unfold j at hbot
      exact fits_cons (by omega) (hl _ (by omega))
    · intro d hd
      rw [Nat.add_mul] at hd
      unfold j at htop
      exact fits_cons (by omega) (hu _ (by omega))

end Erdos361.Reciprocal.TenBands
