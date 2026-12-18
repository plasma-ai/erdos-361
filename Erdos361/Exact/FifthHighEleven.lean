module

public import Erdos361.Exact.FifthHighBase

/-! # The complementary construction for the prime ramp modulo eleven -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The prefix and one choice from each complementary pair, including
the midpoint, attain the reflected count. -/
theorem fifth_eleven_lower_high {n N : ℕ} (hd : 420 ∣ n) (hp : ¬ 11 ∣ n)
    (hn : 100000000 ≤ n) (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n) :
    n / 2 - N + (N / 11 + ((N + n) / 11 - n / 10)) + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  let M := multiplesInInterval N 11
  let R := (Finset.range ((N + n) / 11 - n / 10 + 1)).image fun i => n / 10 + 11 * i
  have hm (x : ℕ) (hx : x ∈ M) : 11 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 11 i
  have hr (x : ℕ) (hx : x ∈ R) : x ∈ Finset.Icc 1 N ∧ 11 ∣ x + n ∧ n / 10 ≤ x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    have hpos : 1 ≤ n / 10 := Nat.le_div_iff_mul_le (by decide) |>.mpr
      (le_trans (by decide) hn)
    exact ⟨Finset.mem_Icc.mpr ⟨hpos.trans (Nat.le_add_right _ _), by omega⟩, by omega, by omega⟩
  have hsub : M ∪ R ⊆ Finset.Icc 1 N :=
    Finset.union_subset (multiplesInInterval_subset N (by decide)) (fun _ hx => (hr _ hx).1)
  have hMR : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := hm x hx
    have h2 := (hr x hy).2.1
    omega
  have hsize : (M ∪ R).card = (N / 11 + ((N + n) / 11 - n / 10)) + 1 := by
    have hinj' : Function.Injective (fun i : ℕ => n / 10 + 11 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hMR, show M.card = N / 11 from
      multiplesInInterval_card N (by decide), Finset.card_image_of_injective _ hinj',
      Finset.card_range, Nat.add_assoc]
  rw [Nat.add_assoc, ← hsize]
  apply strict_ramp_lower_high (u := n / 10) (by decide : Nat.Prime 11) hp
    (by omega) (by omega) (by omega) hsub
  intro x h
  rcases Finset.mem_union.mp h with hm' | hr'
  · have hpos := (Finset.mem_Icc.mp (multiplesInInterval_subset N (by decide) hm')).1
    exact Or.inr ⟨0, by rw [zero_mul]; exact hpos, by simpa using hm x hm'⟩
  · obtain ⟨_, hx11, hxu⟩ := hr x hr'
    rcases hxu.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨1, by simpa using h, by simpa using hx11⟩

end Erdos361.Reciprocal
