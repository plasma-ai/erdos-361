module

public import Erdos361.Exact.RigidZeroLimit
import Erdos361.Exact.RigidZeroRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two residue classes at a vanishing minimum scale -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A finite criterion for a prefix of a submonoid to lie in two classes
modulo a divisor of its least positive member. There is no divisibility
condition on the target. -/
theorem zero_rigidity_finite {k n N : ℕ} {S : AddSubmonoid ℕ}
    (hk : 2 ≤ k) (hn : n ∉ S) (hN : k*N ≤ n)
    (hx : 0 < leastPositive S) (hsize : leastPositive S * 500 ≤ N)
    (hm : (1 / ((k : ℝ) + 1) - (1 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 1))) / 100) * N +
      100 * leastPositive S < (semigroupPrefixCard S N : ℝ)) :
    ∃ d : ℕ, d ∣ leastPositive S ∧ ¬ d ∣ n ∧
      ∃ u : ℕ, ∀ m ∈ S, m ≤ N → d ∣ m ∨ m ≡ u [MOD d] := by
  by_contra hno
  have hmem : leastPositive S ∈ S := by
    rcases Set.eq_empty_or_nonempty {x | 0 < x ∧ x ∈ S} with h | h
    · simp [leastPositive, h]
    · exact (Nat.sInf_mem h).2
  have hmin : ∀ y ∈ S, 0 < y → leastPositive S ≤ y :=
    fun _ hy hy0 => Nat.sInf_le ⟨hy0, hy⟩
  have hcap := zero_rows hk hN hx hmem hn hno
  have hg : 1 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  exact hm.not_ge (zero_average hmem hx hmin hsize (by positivity) hg
    (by rw [div_le_iff₀ (by positivity)]; simp) (fun Y Z hs => (hcap Y Z hs).1)
    (fun Y Z hs => (hcap Y Z hs).2))

/-- At the limiting mass of the reciprocal construction, a vanishing
least positive scale forces a two-class projection eventually. -/
theorem zero_rigidity_of_pos {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k) (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n))
    (hm : 1 / ((k : ℝ) * (k + 1)) ≤ P (1 / (k : ℝ))) :
    ∀ᶠ n in (U : Filter ℕ), ∃ d : ℕ, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      ∃ u : ℕ, ∀ m ∈ S n, m ≤ n/k → d ∣ m ∨ m ≡ u [MOD d] := by
  filter_upwards [hP.omits, hS, zero_limit hk hP hm] with n hn hx hm'
  exact zero_rigidity_finite hk hn (Nat.mul_div_le n k) hx hm'.1 hm'.2

/-- The two-class projection for the remaining reciprocal branch. -/
theorem zero_rigidity {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k) (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n ∧ 0 < leastPositive (S n))
    (hm : 1 / ((k : ℝ) * (k + 1)) ≤ P (1 / (k : ℝ))) :
    ∀ᶠ n in (U : Filter ℕ), ∃ d : ℕ, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      ∃ u : ℕ, ∀ m ∈ S n, m ≤ n/k → d ∣ m ∨ m ≡ u [MOD d] :=
  zero_rigidity_of_pos hk hP (hS.mono fun _ h => h.2) hm

end Erdos361.Reciprocal
