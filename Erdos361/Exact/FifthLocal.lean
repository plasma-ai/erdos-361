module

public import Erdos361.Exact.FifthLower
public import Erdos361.Reciprocal.Lower
import Erdos361.Exact.FifthActive
import Erdos361.Exact.FifthActiveHigh
import Erdos361.Exact.FifthPlateau
import Erdos361.Exact.FifthPlateauHigh
import Erdos361.Exact.FifthEightHigh
import Erdos361.Exact.FifthEleven
import Erdos361.Exact.FifthElevenClass
import Erdos361.Exact.FifthElevenHigh

/-!
# Local interval and single-progression bounds in the fifth band

The four alternatives here concern only the prefix through N, even
for a set reaching n - N - 1. The order-thirteen case uses a separate
argument with two nonzero progressions.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The active interval, the plateau, the multiples of eight, or
the two classes modulo eleven. -/
def FifthSimple (A : Finset ℕ) (N n : ℕ) : Prop :=
  (4 * n ≤ 21 * (N + 1) ∧
    100000000 * ((Finset.Ioc (n / 6) N \ A).card + 1) ≤ n ∧
    100000000 * (A ∩ Finset.Icc 1 (n / 6)).card ≤ n) ∨
  100000000 * ((Finset.Ioc (n / 7) (n / 6) \ A).card + 1) ≤ n ∨
  (¬ 8 ∣ n ∧ 100000000 * ((multiplesInInterval N 8 \ A).card + 1) ≤ n) ∨
  (¬ 11 ∣ n ∧ 100000000 * (((multiplesInInterval N 11 ∪
    ((Finset.Ioc (n / 10) N).filter fun x => 11 ∣ x + n)) \ A).card + 1) ≤ n - 5 * N)

theorem fifth_simple_upper {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n) (hs : FifthSimple A N n) :
    A.card ≤ fifthLow N n := by
  unfold fifthLow
  rcases hs with ⟨hj, hh, _⟩ | hh | ⟨h8, hh⟩ | ⟨h11, hh⟩
  · exact le_max_of_le_left (le_max_of_le_left
      (fifth_active_upper hd hn hj (by omega) hA ha hh))
  · exact le_max_of_le_left (le_max_of_le_right
      (fifth_plateau_upper hd hn (by omega) (by omega) hA ha hh))
  · rw [ite_eq_right h8]
    exact le_max_of_le_right (le_max_of_le_left
      (fifth_eight_upper hd h8 hn (by omega) (by omega) hA ha hh))
  · rw [ite_eq_right h11]
    have hc := fifth_eleven_class hd h11 hn hl hu ha hh
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (fifth_eleven_upper hd h11 hn hl hu hA ha fun x hx =>
        hc x (Finset.mem_inter.mpr ⟨hx, hA hx⟩))))

theorem fifth_simple_upper_high {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n) (hs : FifthSimple A N n) :
    A.card ≤ fifthHigh N n := by
  unfold fifthHigh
  rcases hs with ⟨hj, hh, he⟩ | hh | ⟨h8, hh⟩ | ⟨h11, hh⟩
  · exact le_max_of_le_left (le_max_of_le_left
      (fifth_active_upper_high hd hj (by omega) hA ha hh he))
  · exact le_max_of_le_left (le_max_of_le_right
      (fifth_plateau_upper_high hd hn (by omega) (by omega) hA ha hh))
  · rw [ite_eq_right h8]
    exact le_max_of_le_right (le_max_of_le_left
      (fifth_eight_upper_high hd h8 hn (by omega) (by omega) hA ha hh))
  · rw [ite_eq_right h11]
    have hc := fifth_eleven_class hd h11 hn hl hu ha hh
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (fifth_eleven_upper_high hd h11 hn hl hu hA ha hc)))

end Erdos361.Reciprocal
