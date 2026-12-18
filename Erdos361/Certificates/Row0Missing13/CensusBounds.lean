module

public import Erdos361.Certificates.Row0Missing13.CensusMasks
public import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.Certificates.Kernel
import Mathlib.Tactic.NormNum

/-! # Rank bounds for a fourfold sumset that omits the target -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row0Missing13.CensusKernel

/-- The second power is the sum of two copies of the support. -/
theorem power_two {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    power 2 A = A + A := by
  change power 1 A + A = A + A
  rw [power_one]

/-- The fourth power is the sum of two copies of the second power. -/
theorem power_four {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    power 4 A = (A + A) + (A + A) := by
  change ((power 2 A) + A) + A = _
  rw [power_two, add_assoc]

/-- The double sumset and support satisfy the two cardinal bounds used by the search. -/
theorem rank_bounds {e b : ℕ} [NeZero e] {A : Finset (ZMod e)}
    (hb : Nat.gcd e 60060 ∣ b) (hA : A.Nonempty)
    (hmiss : (b : ZMod e) ∉ power 4 A) (haper : Aperiodic (power 4 A)) :
    (A + A).card ≤ doubleCap e ∧ A.card ≤ rankCap e := by
  rw [power_four] at hmiss haper
  have hreflect := Shared.halfWordZMod e b (A + A) hmiss
  have hap2 : Aperiodic (A + A) := Shared.Aperiodic.of_add haper
  have hk := Shared.kneser A A hA hA
  rw [(Shared.aperiodic_iff_addStab_eq_bot _).mp hap2] at hk
  have hbot : OpenMathAgents.subFin (⊥ : AddSubgroup (ZMod e)) = {0} := by
    ext z
    simp [OpenMathAgents.mem_subFin]
  have hadd : A + ({0} : Finset (ZMod e)) = A := add_zero A
  rw [hbot, hadd, Finset.card_singleton] at hk
  have hd : (A + A).card ≤ doubleCap e := by
    simp only [doubleCap, nat_div, Nat.sub_eq, nat_mod]
    by_cases hEven : Even e
    · have h2b : 2 ∣ b := (Nat.dvd_gcd (even_iff_two_dvd.mp hEven) (by decide)).trans hb
      have h := hreflect.2 hEven (even_iff_two_dvd.mpr h2b)
      have he : e % 2 = 0 := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp hEven)
      omega
    · have hOdd : Odd e := Nat.not_even_iff_odd.mp hEven
      have h := hreflect.1 hOdd
      have he : e % 2 = 1 := Nat.odd_iff.mp hOdd
      omega
  refine ⟨hd, ?_⟩
  simp only [rankCap, nat_div, Nat.succ_eq_add_one]
  omega

/-- All normalized targets of order at most 63 are among the checked pairs. -/
theorem mem_pairs {e b : ℕ} (he : e ≤ 63) (hb : 0 < b) (hbe : b < e)
    (hdvd : b ∣ e) (hgcd : Nat.gcd e 60060 ∣ b) : (e, b) ∈ pairs := by
  unfold pairs
  refine List.mem_flatMap.mpr ⟨e, List.mem_range'_1.mpr (by omega), ?_⟩
  refine List.mem_filterMap.mpr ⟨b, List.mem_range'_1.mpr (by rw [Nat.sub_eq]; omega), ?_⟩
  simp [nat_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_zero_of_dvd hgcd]

end Erdos361.Certificates.Row0Missing13.CensusKernel
