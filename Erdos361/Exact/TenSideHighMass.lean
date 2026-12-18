module

public import Erdos361.Exact.TenSideHighBlock
import Erdos361.UpperBound.Anchors.A2.Z2
import Erdos361.UpperBound.Rows.Row4.LargeTripleClasses
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counting residue classes of the shortest prefix

Measure lengths and counts in units of n/220. Label r denotes the
class of r times the minimum. A member of this class taken k times
cannot leave a remainder in a filled interval of the opposite class.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

theorem ten_side_high_mass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {d h : ℕ} [Fact d.Prime] (hd : d ∣ 4620)
    (D : TenSideHighData U S P a) (R : TenSideHighResidue U S P a d h) :
    let p := P (43 / 220 - 3 * a / 2)
    ∃ Q : ZMod d → ℝ → ℝ, (∑ r : ZMod d, Q r 67) = 12 ∧
      (∀ t : ℝ, t ≤ 220 * a → ∀ r, Q r t ≤ 0) ∧
      (∀ r l u, l ≤ u → d * (Q r u - Q r l) ≤ u - l) ∧
      ∀ (r : ZMod d) (i k : ℕ) (l u : ℝ), 2 ≤ i → 0 < k → (k : ZMod d) * r + i = 0 →
        220 * (1 - (i * a + (i - 2 : ℝ) * R.w + 2 * d * p)) ≤ k * l →
        k * u ≤ 220 * (1 - (i * a + 2 * R.w - 2 * d * p)) → k * u ≤ 220 →
        Q r u ≤ Q r l := by
  classical
  have hd' : 0 < d := (Fact.out : d.Prime).pos
  obtain ⟨Q, hQ, hsum⟩ := Row4.exists_classMass D.hP.toIsProfile (d := d)
  refine ⟨fun r t => 220 * Q (r * R.ρ) (t / 220), ?_, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.mulRight₀ R.ρ R.hρ)
      (fun r => Q (r * R.ρ) (67 / 220)) (fun r => Q r (67 / 220)) (fun _ => rfl), ← hsum, D.hm]
    norm_num
  · intro t ht r
    have h0 := Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t / 220)
      (by linarith)
    have hnonneg (b : ZMod d) (_ : b ∈ Finset.univ) : 0 ≤ Q b (t / 220) :=
      ge_of_tendsto' (hQ b _) fun _ => by positivity
    have hh := Finset.single_le_sum hnonneg (Finset.mem_univ (r * R.ρ))
    rw [← hsum, h0] at hh
    linarith
  · intro r l u hlu
    have := A2.classMass_len hd' (hQ (r * R.ρ)) D.hP.le_atTop (l / 220) (u / 220)
      (by linarith)
    linarith
  · intro r i k l u hi hk hr hl hu hu'
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * (r * R.ρ) + i * R.ρ := by
      filter_upwards [D.hS] with n hn
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd.trans hn.1)]
      linear_combination -R.ρ * hr
    exact mul_le_mul_of_nonneg_left (Row4.classMass_le_of_block D.hP hd' (hQ _)
      (R.hfill i hi) hres hk (by linarith) (by linarith) (by linarith)) (by norm_num)

end Erdos361.Reciprocal
