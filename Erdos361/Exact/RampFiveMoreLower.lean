module

public import Erdos361.Reciprocal.Lower
import Erdos361.Exact.GreedyOptimal
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Data.Nat.Prime.Basic

/-!
# Prime ramp witnesses for even targets not divisible by four

Write n = 4u + 2. The progression of residue -n modulo five begins
strictly above n / 4 at u + 3. Alongside the multiples of five it
avoids n even with repetitions. For the prefix alone, distinctness
permits one extra term u - 2.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Track the number of terms taken from the progression. -/
private def rampFiveMoreMonoid (n : ℕ) : AddSubmonoid ℕ where
  carrier := {x | ∃ k : ℕ, k * (n / 4 + 3) ≤ x ∧ 5 ∣ x + k * n}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨i, hi, hi5⟩ ⟨j, hj, hj5⟩
    refine ⟨i + j, ?_, ?_⟩
    · rw [Nat.add_mul]
      exact Nat.add_le_add hi hj
    · rw [Nat.add_mul, add_add_add_comm]
      exact dvd_add hi5 hj5

/-- Four progression terms exceed the target. Even three exceed
the deficit remaining after a single copy of u - 2. -/
private theorem ramp_five_more_avoids {n : ℕ} (h6 : 6 ∣ n) (h4 : ¬ 4 ∣ n)
    (h5 : ¬ 5 ∣ n) (hn : 3 ≤ n / 4) :
    n ∉ rampFiveMoreMonoid n ∧ n - (n / 4 - 2) ∉ rampFiveMoreMonoid n := by
  constructor
  · rintro ⟨k, hk, hk5⟩
    have hd : 5 ∣ (k + 1) * n := by rw [Nat.succ_mul, Nat.add_comm]; exact hk5
    have := ((by decide : Nat.Prime 5).dvd_mul.mp hd).resolve_right h5
    have := Nat.mul_le_mul_right (n / 4 + 3) (show 4 ≤ k by omega)
    omega
  · rintro ⟨k, hk, hk5⟩
    have hd : 5 ∣ (k + 2) * n := by
      rw [Nat.add_mul]
      omega
    have := ((by decide : Nat.Prime 5).dvd_mul.mp hd).resolve_right h5
    have := Nat.mul_le_mul_right (n / 4 + 3) (show 3 ≤ k by omega)
    omega

/-- The prefix shared by the two constructions. -/
private theorem ramp_five_more_prefix {n N : ℕ} (h6 : 6 ∣ n) (h4 : ¬ 4 ∣ n)
    (h5 : ¬ 5 ∣ n) (hl : n / 4 + 20 ≤ N) (hu : 2 * N < n) :
    ∃ R ⊆ Finset.Icc 1 N, R.card = N / 5 + ((N + n) / 5 - n / 4) ∧
      n / 4 - 2 ∉ R ∧ ∀ x ∈ R, x ∈ rampFiveMoreMonoid n := by
  let M := multiplesInInterval N 5
  let P := (Finset.range ((N + n) / 5 - n / 4)).image fun i => n / 4 + 3 + 5 * i
  have hm (x : ℕ) (hx : x ∈ M) : 5 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 5 i
  have hp (x : ℕ) (hx : x ∈ P) : x ∈ Finset.Icc 1 N ∧ 5 ∣ x + n ∧ n / 4 + 3 ≤ x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
  have hd : Disjoint M P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := hm x hx
    have h2 := (hp x hy).2.1
    omega
  refine ⟨M ∪ P, Finset.union_subset (multiplesInInterval_subset N (by decide))
    (fun _ hx => (hp _ hx).1), ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun i : ℕ => n / 4 + 3 + 5 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hd, show M.card = N / 5 from
      multiplesInInterval_card N (by decide), Finset.card_image_of_injective _ hinj,
      Finset.card_range]
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have := hm _ hx
      omega
    · have := (hp _ hx).2.2
      omega
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨0, by simp, by simpa using hm x hx⟩
    · exact ⟨1, by simpa using (hp x hx).2.2, by simpa using (hp x hx).2.1⟩

/-- The distinct prefix can also contain the preceding progression term. -/
theorem ramp_five_more_lower {n N : ℕ} (h6 : 6 ∣ n) (h4 : ¬ 4 ∣ n) (h5 : ¬ 5 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hu : 2 * N < n) :
    N / 5 + ((N + n) / 5 - n / 4) + 1 ≤ intervalMaximumSize N n := by
  obtain ⟨R, hR, hcard, hnot, hS⟩ := ramp_five_more_prefix h6 h4 h5 hl hu
  obtain ⟨hn, hdef⟩ := ramp_five_more_avoids h6 h4 h5 (by omega)
  let a := n / 4 - 2
  rw [← hcard, ← Finset.card_insert_of_notMem hnot]
  apply le_intervalMaximumSize (Finset.insert_subset (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hR)
  intro B hB hsum
  have hsub : B ⊆ insert a R := Finset.mem_powerset.mp hB
  by_cases ha : a ∈ B
  · apply hdef
    have hrest : (∑ x ∈ B.erase a, x) = n - a := by
      have := (Finset.sum_erase_add _ (fun x => x) ha).trans hsum
      omega
    rw [← hrest]
    apply (rampFiveMoreMonoid n).sum_mem
    intro x hx
    obtain ⟨hxa, hxB⟩ := Finset.mem_erase.mp hx
    exact hS x ((Finset.mem_insert.mp (hsub hxB)).resolve_left hxa)
  · have hmem : (∑ x ∈ B, x) ∈ rampFiveMoreMonoid n := by
      apply (rampFiveMoreMonoid n).sum_mem
      intro x hx
      exact hS x ((Finset.mem_insert.mp (hsub hx)).resolve_left (fun he => ha (he ▸ hx)))
    rw [hsum] at hmem
    exact hn hmem

/-- Greedy completion fills every complementary pair and the midpoint. -/
theorem ramp_five_more_lower_high {n N : ℕ} (h6 : 6 ∣ n) (h4 : ¬ 4 ∣ n) (h5 : ¬ 5 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hu : 2 * N < n) :
    n / 2 - N + (N / 5 + ((N + n) / 5 - n / 4)) ≤ intervalMaximumSize (n - N - 1) n := by
  classical
  obtain ⟨R, hR, hcard, _, hS⟩ := ramp_five_more_prefix h6 h4 h5 hl hu
  have hav : n ∉ AddSubmonoid.closure (R : Set ℕ) := by
    have hcl : AddSubmonoid.closure (R : Set ℕ) ≤ rampFiveMoreMonoid n :=
      AddSubmonoid.closure_le.mpr (fun x hx => hS x hx)
    exact fun hx => (ramp_five_more_avoids h6 h4 h5 (by omega)).1 (hcl hx)
  have hsize : R.card ≤ repetitionMaximum N n :=
    Finset.le_sup (s := ((Finset.Icc 1 N).powerset.filter
      (fun A : Finset ℕ => n ∉ AddSubmonoid.closure (A : Set ℕ)))) (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hR, hav⟩)
  have hle := repetitionMaximum_add_slots_le (n := n) (M := n - N - 1) (E := N)
    (by omega) (by omega)
  rw [Nat.card_Ioc] at hle
  omega

end Erdos361.Reciprocal
