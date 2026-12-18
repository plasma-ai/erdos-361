module

public import Erdos361.Certificates.Row0LargePrimes.Cover
public import Erdos361.Certificates.SmallScale.Rows
public import Erdos361.UpperBound.General.PrimeConductor
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row0.PrimeConductor
import Erdos361.UpperBound.Rows.Row0.SmallConductors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The conductor table of the small-scale cells

A tail of multiples of `e` from the ceiling `C_e` of `SmallScale.conductorTable`, up to a
sublinear error, forces mass at most `1/30` through `7/30` on multiples of `60060`
(`conductor_le`). The orders up to `31` are the steps of `Row0.rayCeiling_le`, whose ceilings
are those of the table. The primes `37, 41, 43, 47` use the prime conductor reduction
`Row0.profile_le_of_primeConductorOnsets` with the rank duals of `Row0LargePrimes`
(`largePrimeConductor_le`). -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row0Ranges

/-- The certified rank duals bound every sorted onset vector below the three-slot cap. -/
private theorem primeRankLower_large {p J : ℕ} (hp : p ∈ ({37, 41, 43, 47} : Finset ℕ))
    (hJ : 3 * J + 2 ≤ p) : PrimeRankLower p J (Certificates.Row0LargePrimes.lower p J) := by
  classical
  intro v _ hv₀ hword
  let w (j : ℕ) := if hj : j < J then v ⟨j, hj⟩ else 0
  have hw (j : ℕ) (hj : j < J) : w j = v ⟨j, hj⟩ := dite_eq_left hj
  have hrows : Certificates.Row0PrimeConductors.WordRows p J w := by
    refine ⟨fun j hj => (hw j hj).symm ▸ hv₀ ⟨j, hj⟩, ?_⟩
    intro rs hne hrs hsum
    let r (i : Fin rs.length) : Fin J := ⟨rs.get i, hrs _ (List.get_mem rs i)⟩
    have hmap₁ : (List.ofFn fun i => (r i).val + 1) = rs.map Nat.succ := by
      rw [show (fun i => (r i).val + 1) = Nat.succ ∘ rs.get from rfl, ← List.map_ofFn,
        List.ofFn_get]
    have hmap₂ : (List.ofFn fun i => v (r i)) = rs.map w := by
      rw [show (fun i => v (r i)) = w ∘ rs.get from funext (fun i => (hw _ (r i).isLt).symm),
        ← List.map_ofFn, List.ofFn_get]
    have hlen : 1 ≤ rs.length := List.length_pos_iff.mpr hne
    have hn := hword rs.length hlen r (by simpa only [← List.sum_ofFn, hmap₁] using hsum)
    simpa only [← List.sum_ofFn, hmap₂] using hn
  have hsum := Certificates.Row0LargePrimes.rankLower hp hJ hrows
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  simpa only [hw _ (Fin.isLt _)] using hsum

/-- **The prime conductors at 37, 41, 43 and 47.** A tail of multiples of `p` from the ceiling
`7/37, 13/69, 18/95, 16/85`, up to a sublinear error, forces mass at most `1/30` through
`7/30`. -/
theorem largePrimeConductor_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a δ : ℝ} {p : ℕ} (hP : StandingProfile U S P a)
    (hp : p ∈ ({37, 41, 43, 47} : Finset ℕ))
    (hδ : δ ≤ (Certificates.Row0LargePrimes.ceiling p : ℝ)) {θ : ℕ → ℝ}
    (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, p ∣ z → δ * n + θ n ≤ z → z ∈ S n) :
    P (7 / 30) ≤ 1 / 30 := by
  have hcases := hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
  have hprime : p.Prime := by
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have : Fact p.Prime := ⟨hprime⟩
  have : NeZero p := ⟨hprime.ne_zero⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (s := 7 / 30) (by norm_num) p
  set C : ℝ := (Certificates.Row0LargePrimes.ceiling p : ℝ) with hCdef
  have hC : 0 ≤ C ∧ C < 7 / 30 ∧ 3 * (7 / 30) + C < 1 := by
    rcases hcases with rfl | rfl | rfl | rfl <;>
      norm_num [hCdef, Certificates.Row0LargePrimes.ceiling]
  have hlabel : LabelTail U S p 0 C := by
    refine labelTail_of_error hP.le_atTop hθ ?_
    filter_upwards [htail] with n hn z hz hzC
    refine hn z ((ZMod.natCast_eq_zero_iff z p).mp hz) ?_
    nlinarith [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) n)]
  exact Row0.profile_le_of_primeConductorOnsets hP hL hb hC.1 hC.2.1 hC.2.2 hlabel
    (Certificates.Row0LargePrimes.lower p) (fun _ hJ => primeRankLower_large hp hJ)
    (fun _ hJ => Certificates.Row0LargePrimes.endpoints hp hJ)

/-- An entry found by `List.lookup` belongs to the list. -/
private theorem mem_of_lookup {e : ℕ} {c : ℚ} :
    ∀ {L : List (ℕ × ℚ)}, L.lookup e = some c → (e, c) ∈ L
  | [], h => by simp [List.lookup] at h
  | (k, b) :: L, h => by
    unfold List.lookup at h
    split at h
    · rename_i hek
      cases h
      rw [beq_iff_eq.mp hek]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- **The conductor table**. At every order `e` of `SmallScale.conductorTable`, a tail of
multiples of `e` from its ceiling, up to a sublinear error, forces mass at most `1/30` through
`7/30` on multiples of `60060`. -/
theorem conductor_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n) {e : ℕ} {c : ℚ}
    (hc : Certificates.SmallScale.conductor e = some c) {δ : ℝ} (hδ : δ ≤ c) {θ : ℕ → ℝ}
    (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, e ∣ z → δ * n + θ n ≤ z → z ∈ S n) :
    P (7 / 30) ≤ 1 / 30 := by
  have hray (he : e ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ))
      (hceil : (c : ℝ) ≤ ((Certificates.Row0Planes.rayCeiling e).val : ℝ)) :
      P (7 / 30) ≤ 1 / 30 :=
    Row0.rayCeiling_le hP hdiv he (hδ.trans hceil) hθ htail
  have hlarge (he : e ∈ ({37, 41, 43, 47} : Finset ℕ))
      (hceil : (c : ℝ) ≤ (Certificates.Row0LargePrimes.ceiling e : ℝ)) :
      P (7 / 30) ≤ 1 / 30 :=
    largePrimeConductor_le hP he (hδ.trans hceil) hθ htail
  have hmem := mem_of_lookup hc
  simp only [Certificates.SmallScale.conductorTable, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact hray (by decide) (by norm_num [Certificates.Row0Planes.rayCeiling,
        Certificates.NQ.val, Certificates.NQ.den])
    | exact hlarge (by decide) (by norm_num [Certificates.Row0LargePrimes.ceiling])

end Erdos361.Row0Ranges
