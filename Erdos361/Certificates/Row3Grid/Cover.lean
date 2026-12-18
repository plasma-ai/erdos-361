module

public import Erdos361.Certificates.Row3Grid.Leaves
public import Erdos361.Certificates.Row3Grid.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The physical mesh of range C of row 3: the cover

The checked leaves chain through `[1/25, 2921/70400]` and `[4283/100000, 1099/20000]`, so every
least scale of these ranges lies in a checked leaf. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Grid

/-- A chain from `prev` to `high` places every scale above `prev` and through `high` in a leaf. -/
theorem chainOK_sound : ∀ (leaves : List Leaf) (prev high : NQ), chainOK prev high leaves = true →
    ∀ a : ℝ, (prev.val : ℝ) < a → a ≤ high.val → ∃ L ∈ leaves, (L.lo.val : ℝ) ≤ a ∧ a ≤ L.hi.val
  | [], prev, high, h, a, hp, hh => by
    simp only [chainOK, Bool.and_eq_true, NQ.le_iff] at h
    have : (high.val : ℝ) ≤ prev.val := by exact_mod_cast h.2
    linarith
  | L :: rest, prev, high, h, a, hp, hh => by
    simp only [chainOK, Bool.and_eq_true, NQ.le_iff] at h
    obtain ⟨⟨⟨-, h₂⟩, -⟩, h₄⟩ := h
    by_cases ha : a ≤ L.hi.val
    · refine ⟨L, List.mem_cons_self, ?_, ha⟩
      have : (L.lo.val : ℝ) ≤ prev.val := by exact_mod_cast h₂
      linarith
    · obtain ⟨L', hL', h'⟩ := chainOK_sound rest _ _ h₄ a (lt_of_not_ge ha) hh
      exact ⟨L', List.mem_cons_of_mem _ hL', h'⟩

/-- A chain of at least one leaf places every scale of `[prev, high]` in a leaf. -/
theorem chainOK_cover {leaves : List Leaf} {prev high : NQ} (h : chainOK prev high leaves = true)
    (hne : leaves ≠ []) {a : ℝ} (hp : (prev.val : ℝ) ≤ a) (hh : a ≤ high.val) :
    ∃ L ∈ leaves, (L.lo.val : ℝ) ≤ a ∧ a ≤ L.hi.val := by
  rcases hp.lt_or_eq with hp | rfl
  · exact chainOK_sound _ _ _ h a hp hh
  obtain ⟨L, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h' := h
  simp only [chainOK, Bool.and_eq_true, NQ.le_iff] at h'
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩ := h'
  refine ⟨L, List.mem_cons_self, ?_, ?_⟩
  · exact_mod_cast h₂
  · exact_mod_cast h₁.trans h₃

/-- **The cover.** Every least scale in `[1/25, 2921/70400]` or `[4283/100000, 1099/20000]` lies in
a checked leaf. -/
theorem mesh_cover {a : ℝ}
    (ha : 1 / 25 ≤ a ∧ a ≤ 2921 / 70400 ∨ 4283 / 100000 ≤ a ∧ a ≤ 1099 / 20000) :
    ∃ L : Leaf, leafOK L = true ∧ (L.lo.val : ℝ) ≤ a ∧ a ≤ L.hi.val := by
  have hval (n d : ℕ) : (((⟨n, d⟩ : NQ).val : ℚ) : ℝ) = n / (d + 1) := by
    rw [val_frac]
    push_cast
    ring
  rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨L, hL, hlo, hhi⟩ := chainOK_cover lowerLeaves_chain (by simp [lowerLeaves])
      (a := a) (by rw [hval]; norm_num; linarith) (by rw [hval]; norm_num; linarith)
    exact ⟨L, List.all_eq_true.mp lowerLeaves_ok L hL, hlo, hhi⟩
  · obtain ⟨L, hL, hlo, hhi⟩ := chainOK_cover centralLeaves_chain (by simp [centralLeaves])
      (a := a) (by rw [hval]; norm_num; linarith) (by rw [hval]; norm_num; linarith)
    exact ⟨L, List.all_eq_true.mp centralLeaves_ok L hL, hlo, hhi⟩

end Erdos361.Certificates.Row3Grid
