module

public import Erdos361.Exact.OuterTwoReturn
import Erdos361.Exact.OuterTwoPrime
import Erdos361.Exact.OuterTwoPower
import Erdos361.Exact.OuterTwoCount
import Erdos361.Exact.OuterTwoFill
import Mathlib.Tactic.Positivity

/-! # Classification of the two-class case below one sixth -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A two-class support with a unit in the second class gives the
prime row. For composite orders, equality in the count would fill
the upper half of that class and a short sum would reach the target. -/
theorem outer_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {k : ℕ} (D : OuterProfileData U S P a s k) (_hg : OuterGcd U S s)
    (h : OuterProfileTwo U S s k) : OuterProfileShape U S P s k := by
  obtain ⟨e, u, he, he', hu, hrow⟩ := h
  by_cases hp : e.Prime
  · exact outer_two_prime D hp he he' hu hrow
  let : NeZero e := ⟨by omega⟩
  obtain ⟨l, hl, hl', hb⟩ := outer_two_multiplier hu (hrow.mono fun _ h => h.2.1)
  obtain ⟨hl₃, hpower⟩ := outer_two_power D hp he he' hu hrow hl hl' hb
  have hs : 0 < s := lt_trans (by positivity) D.hl
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs.le e
  obtain ⟨hcount, hfill⟩ := outer_two_count D he hu hrow hL hl₃ hb
  obtain ⟨hls, hm⟩ := hpower hcount
  exact (outer_two_fill D he hu hrow hL hl₃ hb hls (hfill hls hm)).elim

end Erdos361.Reciprocal
