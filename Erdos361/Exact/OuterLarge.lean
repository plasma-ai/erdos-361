module

public import Erdos361.Exact.OuterProfileData
import Erdos361.Exact.OuterLargeArithmetic
import Erdos361.Exact.OuterLargeGeometry
import Erdos361.Exact.OuterLargeLoss
import Erdos361.Exact.OuterLargeShapes
import Erdos361.Exact.OuterLargeTrim
import Mathlib.Tactic.Linarith

/-! # Profiles with a large least element on the open bands below one sixth -/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b s : ℝ} {k d κ j : ℕ}

/-- The low bands use the span directly. On the higher bands the
trim estimate gives the strict arity inequality, since a full interval
wider than the least member would let us reach the target. -/
private theorem outer_large_arity (D : OuterProfileData U S P a s k)
    (G : OuterLargeGeometry U S P a s k d κ j b) (ha : OuterLargeScale k a s) :
    2 * (κ + 1) < j ∨
      (2 * (κ + 1) = j ∧ 1 < κ ∧ b - a < ((κ : ℝ) + 1) * (d * P s)) := by
  rcases le_or_gt k 9 with hk | hk
  · rcases ha with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact G.low D h
    · omega
    · omega
  rcases outer_large_trim (by omega : 10 ≤ k) D.hl D.hu D.ha G.hb D.hm G.hd G.hκ
    G.hlo G.hhi ha with h | ⟨hd, H, hH, hleft, hwidth⟩
  · have hpos : 0 ≤ a + b + d * P s := by
      by_contra! hneg
      linarith only [G.hj, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) hneg.le]
    have hj : 2 * ((κ : ℝ) + 1) < j := lt_of_mul_lt_mul_right (by linarith only [h, G.hj]) hpos
    exact Or.inl (by exact_mod_cast hj)
  · exact (hwidth.not_ge (G.hreserve hd H hH hleft)).elim

/-- For a coprime prefix with large minimum, equality in the two gap
bounds leaves the active interval, plateau, or odd progression. -/
theorem outer_large (D : OuterProfileData U S P a s k) (hg : OuterGcd U S s)
    (ha : OuterLargeScale k a s) : OuterProfileShape U S P s k := by
  obtain ⟨d, κ, j, b, G⟩ := outer_large_geometry D hg
  obtain ⟨hq, hcases⟩ := outer_large_arithmetic D.hk D.hl D.hu D.ha G.hb D.hm G.hd
    (G.step D).2 G.hj G.hprev
  obtain ⟨hw, heq⟩ := G.saturated D (outer_large_arity D G ha) hq
  rcases hcases hw heq with ⟨_, hs, hm, hmin⟩ | ⟨_, hs, hm, hmin, hmax⟩ |
      ⟨hd, hj, hs, hm, hmin⟩
  · exact outer_large_active D hs hm hmin
  · obtain ⟨y, hb, hy⟩ := G.hy
    rw [hmax] at hb
    exact outer_large_plateau D hs hm hmin hb hy
  · obtain ⟨heven, hodd⟩ := G.hodd hd
    exact outer_large_odd D hs hm hmin (by omega) hodd

end Erdos361.Reciprocal
