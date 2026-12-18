module

public import Erdos361.Exact.TenRoundLowerRows
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Order-ten witnesses at every residue modulo eleven

For n divisible by ten the offset table gives disjoint intervals
and the exact lower bounds at 3n/10 and 7n/10. The argument does
not require a characterization of near-maximal sets.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

namespace TenBands

private theorem count {u v : ℕ} {ps : List (ℕ × ℕ)} (hu : u + 4 ≤ v)
    (hv : 6 * (v - u) < u) (hk : ps.length ≤ 7) (hs : small ps) :
    sites u v ps ⊆ Icc u (ps.length * v) ∧
      (sites u v ps).card + offsets ps = weights ps * (v - u) + ps.length := by
  induction ps with
  | nil => simp [sites, offsets, weights]
  | cons p ps ih =>
    simp only [small, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [List.length_cons] at hk
    obtain ⟨hsub, hc⟩ := ih (by omega) hs.2
    have hgap : ps.length * v < (ps.length + 1) * u := by
      have h := Nat.mul_le_mul_right (v - u) (show ps.length ≤ 6 by omega)
      rw [Nat.mul_sub] at h
      rw [Nat.add_mul, one_mul]
      omega
    have hwidth := hs.1.trans (Nat.mul_le_mul_left (ps.length + 1)
      (show 4 ≤ v - u by omega))
    rw [Nat.mul_sub] at hwidth
    have hbase : u ≤ (ps.length + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
    have hm := Nat.mul_le_mul_left (ps.length + 1) (show u ≤ v by omega)
    have hd : Disjoint (Icc ((ps.length + 1) * u + p.1) ((ps.length + 1) * v - p.2))
        (sites u v ps) := by
      apply disjoint_left.mpr
      intro x hx hy
      have := mem_Icc.mp hx
      have := mem_Icc.mp (hsub hy)
      omega
    constructor
    · rw [sites, List.length_cons]
      intro x hx
      apply mem_Icc.mpr
      rcases mem_union.mp hx with h | h
      · have := mem_Icc.mp h
        omega
      · have := mem_Icc.mp (hsub h)
        rw [Nat.add_mul, one_mul]
        omega
    · rw [sites, card_union_of_disjoint hd, Nat.card_Icc, offsets, weights, List.length_cons,
        Nat.add_mul (ps.length + 1) (weights ps), Nat.mul_sub (ps.length + 1)]
      omega

private theorem small_top {ps : List (ℕ × ℕ)} (hs : small ps) (hk : ps.length ≤ 7) :
    ∀ p ∈ ps, p.2 ≤ 28 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [small, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [List.length_cons] at hk
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h
    · omega
    · exact ih hs.2 (by omega) _ h

/-- Label totals outside 10 and 11 miss by a linear margin. The
table checks precisely the remaining two budget tests. -/
private theorem avoids {u v n r e : ℕ} {ps : List (ℕ × ℕ)} (hu : 11 * u + (r + 11) = n)
    (hv : 10 * v = n) (hn : 440 ≤ n) (hr : r < 11) (he : e ≤ 1)
    (hk : ps.length ≤ 7) (h : check ps r e) :
    Avoids (Icc 1 e ∪ sites u v ps) n := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro B hB hsum
  let X := B \ Icc 1 e
  have hX : X ⊆ sites u v ps := by
    intro x hx
    obtain ⟨hxB, hxE⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (mem_powerset.mp hB hxB)).resolve_left hxE
  have hsplit : (∑ x ∈ B ∩ Icc 1 e, x) + (∑ x ∈ X, x) = n :=
    (sum_inter_add_sum_sdiff B (Icc 1 e) (fun x => x)).trans hsum
  have hsmall : (∑ x ∈ B ∩ Icc 1 e, x) ≤ e := by
    apply (sum_le_sum_of_subset (f := fun x => x) inter_subset_right).trans
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> decide
  obtain ⟨k, hlo, hhi, hl, hh⟩ := bounds hX (fun p hp =>
    (small_top h.1.1 hk p hp).trans (by omega))
  have hlab : 10 ≤ k := by
    by_contra! hlt
    have := Nat.mul_le_mul_right v (show k ≤ 9 by omega)
    omega
  have hcap : k ≤ 11 := by
    by_contra! hgt
    have := Nat.mul_le_mul_right u (show 12 ≤ k by omega)
    omega
  rcases (show k = 10 ∨ k = 11 by omega) with rfl | rfl
  · have := hh (2 * e) (by omega)
    simp [h.2] at this
  · have := hl (2 * (r + 11)) (by omega)
    simp [h.1.2] at this

private theorem lower {u v n r e : ℕ} {ps : List (ℕ × ℕ)} (hu : 11 * u + (r + 11) = n)
    (hv : 10 * v = n) (hn : 440 ≤ n) (hr : r < 11) (he : e ≤ 1)
    (hk : 0 < ps.length) (hk' : ps.length ≤ 7) (h : check ps r e) :
    weights ps * (v - u) + ps.length + e ≤
      intervalMaximumSize (ps.length * v) n + offsets ps := by
  have hs : small ps := by
    simp only [check, Bool.and_eq_true] at h
    exact h.1.1
  obtain ⟨hsub, hc⟩ := count (u := u) (v := v) (by omega) (by omega) hk' hs
  have ht := Nat.le_mul_of_pos_left v hk
  have ha : Icc 1 e ∪ sites u v ps ⊆ Icc 1 (ps.length * v) := by
    apply union_subset
    · exact Icc_subset_Icc_right (by omega)
    · exact hsub.trans (Icc_subset_Icc_left (by omega))
  have hd : Disjoint (Icc 1 e) (sites u v ps) :=
    disjoint_left.mpr fun _ hx hy =>
      (show e < u by omega).not_ge ((mem_Icc.mp (hsub hy)).1.trans (mem_Icc.mp hx).2)
  have hsize := le_intervalMaximumSize ha (avoids hu hv hn hr he hk' h)
  rw [card_union_of_disjoint hd, Nat.card_Icc] at hsize
  omega

end TenBands

open TenBands

/-- The three bands and the singleton at the lower cutoff. -/
theorem ten_round_lower {n : ℕ} (hd : 10 ∣ n) (hn : 440 ≤ n) :
    (3 * n + 280) / 55 ≤ intervalMaximumSize (3 * n / 10) n := by
  have hr : n % 11 < 11 := by omega
  obtain ⟨h, hk, hw, hleft, hright⟩ := low_check hr
  have hc := lower (u := n / 11 - 1) (v := n / 10) (by omega) (by omega) hn hr
    (by decide) (by omega) (by omega) h
  rw [hw, hk, show 3 * (n / 10) = 3 * n / 10 by omega] at hc
  omega

/-- Seven bands at the complementary cutoff, including the reflections
of the two gaps below the midpoint. -/
theorem ten_round_high_lower {n : ℕ} (hd : 10 ∣ n) (hn : 440 ≤ n) :
    n / 5 + (3 * n + 85) / 55 ≤ intervalMaximumSize (7 * n / 10) n := by
  have hr : n % 11 < 11 := by omega
  obtain ⟨h, hk, hw, hleft, hright⟩ := high_check hr
  have hc := lower (u := n / 11 - 1) (v := n / 10) (by omega) (by omega) hn hr
    (by decide) (by omega) (by omega) h
  rw [hw, hk, show 7 * (n / 10) = 7 * n / 10 by omega] at hc
  omega

end Erdos361.Reciprocal
