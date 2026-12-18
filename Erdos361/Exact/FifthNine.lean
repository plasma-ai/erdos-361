module

public import Erdos361.Exact.FifthLower
public import Erdos361.Reciprocal.Lower
public import Mathlib.Data.Nat.ModEq
import Erdos361.Exact.FifthNineClass
import Erdos361.Exact.FifthNineFew
import Erdos361.Exact.FifthNineExclude
import Erdos361.Exact.FifthNineLow
import Erdos361.Exact.FifthNineHigh
import Erdos361.Exact.OuterPairs

/-!
# The modulo-nine tie at four twenty-firsts

Six terms of the second class near the threshold and sufficiently
many multiples of nine suffice. On the reflected side a large set
leaves few empty pairs, ruling out both exceptional classes.
-/

@[expose] public section

namespace Erdos361.Reciprocal

def FifthNineDense (A : Finset ℕ) (N n : ℕ) : Prop :=
  ¬ 9 ∣ n ∧ 100000000 * ((multiplesInInterval N 9 \ A).card + 1) ≤ n ∧
    ∃ u : ℕ, n ≡ 6 * u [MOD 9] ∧
      6 ≤ (A.filter fun x => x ≡ u [MOD 9] ∧ x ≤ n / 6 + n / 10000).card

/-- The gain in the active count absorbs the exceptional terms. -/
theorem fifth_nine_tie {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (hN : N = 8 * (n / 42)) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hs : FifthNineDense A N n) : A.card ≤ fifthLow N n := by
  obtain ⟨h9, hh, u, hu, ht⟩ := hs
  have hc := fifth_nine_classes hd h9 hn (Or.inl hN) hu ha hh ht
  have hf := fifth_nine_few hd h9 hn (Or.inl hN) hu ha hh ht
  have hb := fifth_nine_trim hd h9 hn (Or.inl hN) hu ha hf hc
  rw [Finset.inter_eq_left.mpr hA] at hb
  let L := triangularInverse (n - 5 * N + 9)
  have hL : 5 ≤ L := by
    by_contra! h
    have htri : n - 5 * N + 9 < (L + 1) * (L + 2) / 2 := (triangularInverse_spec _).2
    have := Nat.mul_le_mul (show L + 1 ≤ 5 by omega) (show L + 2 ≤ 6 by omega)
    omega
  unfold fifthLow
  apply le_max_of_le_left
  apply le_max_of_le_left
  change A.card ≤ N - n / 6 + 3 + L
  omega

/-- The reflected tie is bounded by the plateau row. -/
theorem fifth_nine_tie_high {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (hN : N = 8 * (n / 42) - 1) (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hs : FifthNineDense A N n) : A.card ≤ fifthHigh N n := by
  obtain ⟨h9, hh, u, hu, ht⟩ := hs
  have hc := fifth_nine_classes hd h9 hn (Or.inr hN) hu ha hh ht
  have hf := fifth_nine_few hd h9 hn (Or.inr hN) hu ha hh ht
  have hb := fifth_nine_trim hd h9 hn (Or.inr hN) hu ha hf hc
  have hp := outer_pairs (N := N) (by omega) hA ha
  unfold fifthHigh
  apply le_max_of_le_left
  apply le_max_of_le_right
  by_contra! h
  have he := fifth_nine_exclude hd h9 hn hN hu ha hh hf (by omega)
  apply h.not_ge
  apply fifth_nine_upper_high hd h9 hn hN hu hA ha
  intro x hx
  exact (hc x hx).imp_right (fun h => h.resolve_right (he x hx))

end Erdos361.Reciprocal
