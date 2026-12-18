module

public import Erdos361.Certificates.Row0Doubled.BoundedSound
public import Erdos361.Certificates.Row0Doubled.LargeSound
public import Erdos361.Certificates.Row0Doubled.NineSound
import Erdos361.Certificates.Row0Doubled.BoundedData
import Erdos361.Certificates.Row0Doubled.LargeData
import Erdos361.Certificates.Row0Doubled.NineData
import Mathlib.Tactic.NormNum

/-!
# The doubled-prefix cap tables

The three tables of the doubled cap at the cutoff `7/15`, at minimum scale `0` and tail height
`7/15`: the rank receiver at the bounded orders, the integral envelope at the large orders, and
the dual certificates at order nine.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos361.Certificates.Row0Doubled

/-- Every bounded order outside the divisors of `60060` has a checked rank index. -/
theorem boundedIndex {e : ℕ} (he₀ : 17 ≤ e) (he₁ : e ≤ 199) (hodd : Odd e)
    (hmiss : ¬ e ∣ 60060) : ∃ i : Index, i.e = e ∧ IndexValid 0 (7 / 15) i := by
  have he : e ∈ indices.map Index.e := indices_e ▸ mem_indexRange he₀ he₁ hodd hmiss
  obtain ⟨i, hi, he⟩ := List.mem_map.mp he
  have hvalid := indexOK_sound (List.all_eq_true.mp indices_ok _ hi)
  norm_num [NQ.val, NQ.den] at hvalid
  exact ⟨i, he, hvalid⟩

/-- The large-order integral envelope stays below `56/459` on the whole rank interval. -/
theorem largeEnvelope {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 18) :
    (7 / 15 - (0 : ℝ)) / 201 +
      (∫ t in (0 : ℝ)..z, (7 / 15 - classRankStep 105 201 399 40 0 (1 - 7 / 15) t)) +
      (5 / 9 - 2 * z) * (7 / 15 - (1 - 7 / 15) / 2) ≤ 56 / 459 := by
  simpa [NQ.val, NQ.den] using bandsOK_sound rankBands_ok
    (by norm_num [NQ.val, NQ.den]) (by norm_num [NQ.val, NQ.den])
    (by norm_num [NQ.val, NQ.den]) hz hz'

/-- **The order-nine doubled cap.** Every branch `(C, Π)` at order `9` and target `3` has
objective at most `16/135`. -/
theorem nine_bound {C Q : Finset (ZMod 9)} {μ : ZMod 9 → ℝ}
    (h0 : (0 : ZMod 9) ∈ C) (hcard : 2 * C.card + 1 = 9)
    (hC : Disjoint C (C.image fun c => 3 - c)) (hQ : Disjoint Q (C.image fun c => 3 - c))
    (h0Q : (0 : ZMod 9) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ 7 / 15)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod 9), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      3 - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * (7 / 15) - 1 + 7 / 15)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod 9), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = 3 → μ 0 + ∑ i, μ (w i) ≤ 7 / 15 + max 0 ((k : ℝ) * (7 / 15) - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / 9 ≤ 16 / 135 :=
  bound_of_blocks blocks_cores blocks_ok h0 hcard hC hQ h0Q hμ hP hii hiii

end Erdos361.Certificates.Row0Doubled
