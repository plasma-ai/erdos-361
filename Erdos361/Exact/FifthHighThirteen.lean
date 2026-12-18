module

public import Erdos361.Exact.FifthHighBase

/-! # The complementary construction for the prime ramp modulo thirteen -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Take the multiples and both strict progression classes through N,
then add n / 12. Each pair beyond N contributes one further term. -/
theorem fifth_thirteen_lower_high {n N : ℕ} (hd : 420 ∣ n) (hp : ¬ 13 ∣ n)
    (hn : 100000000 ≤ n) (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n) :
    n / 2 - N + (N / 13 + (N - n / 12) / 13 + (N - 2 * (n / 12)) / 13) + 1 ≤
      intervalMaximumSize (n - N - 1) n := by
  let M := multiplesInInterval N 13
  let R := (Finset.range ((N - n / 12) / 13 + 1)).image fun i => n / 12 + 13 * i
  let T := (Finset.Icc 1 ((N - 2 * (n / 12)) / 13)).image fun i => 2 * (n / 12) + 13 * i
  have hm (x : ℕ) (hx : x ∈ M) : 13 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 13 i
  have hpos : 0 < n / 12 := Nat.div_pos ((show 12 ≤ 100000000 by decide).trans hn) (by decide)
  have hr (x : ℕ) (hx : x ∈ R) : x ∈ Finset.Icc 1 N ∧ 13 ∣ x + n ∧ n / 12 ≤ x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨hpos.trans_le (Nat.le_add_right _ _), by omega⟩, by omega, by omega⟩
  have ht (x : ℕ) (hx : x ∈ T) :
      x ∈ Finset.Icc 1 N ∧ 13 ∣ x + 2 * n ∧ 2 * (n / 12) < x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
  have hsub : M ∪ R ∪ T ⊆ Finset.Icc 1 N :=
    Finset.union_subset (Finset.union_subset (multiplesInInterval_subset N (by decide))
      (fun _ hx => (hr _ hx).1)) (fun _ hx => (ht _ hx).1)
  have hdt : Disjoint (M ∪ R) T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h2 := (ht x hy).2.1
    rcases Finset.mem_union.mp hx with hm' | hr'
    · have h1 := hm x hm'
      omega
    · have h1 := (hr x hr').2.1
      omega
  have hdr : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := hm x hx
    have h2 := (hr x hy).2.1
    omega
  have hsize : (M ∪ R ∪ T).card = (N / 13 + (N - n / 12) / 13 +
      (N - 2 * (n / 12)) / 13) + 1 := by
    have hinj' (u : ℕ) : Function.Injective (fun i : ℕ => u + 13 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hdt, Finset.card_union_of_disjoint hdr,
      show M.card = N / 13 from multiplesInInterval_card N (by decide),
      Finset.card_image_of_injective _ (hinj' (n / 12)), Finset.card_range,
      Finset.card_image_of_injective _ (hinj' (2 * (n / 12))), Nat.card_Icc]
    omega
  rw [Nat.add_assoc, ← hsize]
  apply strict_ramp_lower_high (u := n / 12) (by decide : Nat.Prime 13) hp
    (by omega) (by omega) (by omega) hsub
  intro x h
  rcases Finset.mem_union.mp h with h | ht'
  · rcases Finset.mem_union.mp h with hm' | hr'
    · have hpos := (Finset.mem_Icc.mp (multiplesInInterval_subset N (by decide) hm')).1
      exact Or.inr ⟨0, by rw [zero_mul]; exact hpos, by simpa using hm x hm'⟩
    · obtain ⟨_, hx13, hxu⟩ := hr x hr'
      rcases hxu.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨1, by simpa using h, by simpa using hx13⟩
  · obtain ⟨_, hx13, hxu⟩ := ht x ht'
    exact Or.inr ⟨2, hxu, hx13⟩

end Erdos361.Reciprocal
