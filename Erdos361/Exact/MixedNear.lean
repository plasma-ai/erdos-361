module

public import Erdos361.Reciprocal.Definitions

/-!
# Members of the mixed progression near its lower endpoint

Take the first H + k + 1 representatives of residue −n above
n / (k + 1). At most H are missing, and the size condition keeps the
whole block in the short interval used by the mixed sum argument.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A bound on the holes in the upper progression supplies enough terms
of residue −n modulo k + 2 near the lower endpoint. -/
theorem mixed_near {A : Finset ℕ} {k N n H : ℕ} (_hk : 3 ≤ k) (hn : n = k * N)
    (hH : H = (((Finset.Ioc (n / (k + 1)) N).filter (fun x => (k + 2) ∣ x + n)) \ A).card)
    (hsize : 8 * (k + 1) * (k + 1) * (k + 2) * (H + k + 2) ≤ N) :
    k + 1 ≤ (A.filter (fun x => (k + 2) ∣ x + n ∧
      8 * (k + 1) * (k + 1) * x ≤ 8 * (k + 1) * n + N)).card := by
  let u := n / (k + 1)
  let d := k + 2
  let r := d - (u + n) % d
  let B := (Finset.range (H + k + 1)).image (fun i => u + r + d * i)
  let E := ((Finset.Ioc u N).filter (fun x => d ∣ x + n)) \ A
  let C := A.filter (fun x => d ∣ x + n ∧
    8 * (k + 1) * (k + 1) * x ≤ 8 * (k + 1) * n + N)
  have hd : 0 < d := by unfold d; omega
  have hr : 0 < r := Nat.sub_pos_of_lt (Nat.mod_lt _ hd)
  have hr' : r ≤ d := Nat.sub_le _ _
  have hB : B.card = H + k + 1 := by
    unfold B
    rw [Finset.card_image_of_injective _ (show Function.Injective
      (fun i : ℕ => u + r + d * i) from fun _ _ h =>
        Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)), Finset.card_range]
  have hsub : B ⊆ E ∪ C := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hdiv : d ∣ u + r + d * i + n := by
      refine ⟨(u + n) / d + 1 + i, ?_⟩
      rw [Nat.mul_add, Nat.mul_succ]
      have := Nat.mod_add_div (u + n) d
      unfold r at *
      omega
    have hi' : i + 1 ≤ H + k + 2 := (Finset.mem_range.mp hi).trans_le (by omega)
    have hx : u + r + d * i ≤ u + d * (H + k + 2) := by
      have h := Nat.mul_le_mul_left d hi'
      rw [Nat.mul_succ] at h
      omega
    have hu : (k + 1) * u ≤ n := Nat.mul_div_le _ _
    have hshort : 8 * (k + 1) * (k + 1) * (u + r + d * i) ≤
        8 * (k + 1) * n + N := by
      apply (Nat.mul_le_mul_left _ hx).trans
      rw [Nat.mul_add, Nat.mul_assoc _ (k + 1) u, ← Nat.mul_assoc _ d]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hu) hsize
    by_cases hmem : u + r + d * i ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hdiv, hshort⟩)
    have hle : u + r + d * i ≤ N := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < k + 1 by omega)
      have h : (k + 1) * (u + r + d * i) ≤ n + N := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 * (k + 1) by omega)
        rw [Nat.mul_add _ n N, ← Nat.mul_assoc]
        exact hshort.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _)
      rw [hn, ← Nat.succ_mul] at h
      exact h
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega, hle⟩, hdiv⟩, hmem⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le E C)
  change H = E.card at hH
  change k + 1 ≤ C.card
  omega

end Erdos361.Reciprocal
