module

public import Erdos361.Exact.SevenFinite
import all Erdos361.Exact.SevenLower
import all Erdos361.Exact.SevenLowerHigh

/-!
# Lower counts on the first order-seven ramp

On the short side the nonzero class starts two steps below n / 6.
For the reflection it starts at n / 6, and the strict monoid picks
one term from every complementary pair above the prefix.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Moving the start of the nonzero class down by d steps adds d sites. -/
private theorem fifth_seven_prefix {n N d : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hlo : n / 6 + 1000 ≤ N) (hn : 100000000 ≤ n) (hd : d ≤ 2) :
    ∃ A ⊆ Finset.Icc 1 N, A.card = sevenCount N n + (d + 1) ∧
      ∀ x ∈ A, ¬ 7 ∣ x → 7 ∣ x + n ∧ ∃ i : ℕ, x + 7 * d = n / 6 + 7 * i := by
  let M := multiplesInInterval N 7
  let R := (Finset.range ((N + n) / 7 - n / 6 + (d + 1))).image fun i => n / 6 - 7 * d + 7 * i
  have hm (x : ℕ) (hx : x ∈ M) : 7 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 7 i
  have hr (x : ℕ) (hx : x ∈ R) :
      x ∈ Finset.Icc 1 N ∧ 7 ∣ x + n ∧ ∃ i : ℕ, x + 7 * d = n / 6 + 7 * i := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, i, by omega⟩
  have hdisj : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := hm x hx
    have h2 := (hr x hy).2.1
    omega
  refine ⟨M ∪ R, Finset.union_subset (multiplesInInterval_subset N (by decide))
    (fun _ hx => (hr _ hx).1), ?_, ?_⟩
  · have hinj : Function.Injective (fun i : ℕ => n / 6 - 7 * d + 7 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hdisj, show M.card = N / 7 from
      multiplesInInterval_card N (by decide), Finset.card_image_of_injective _ hinj,
      Finset.card_range, sevenCount, Nat.add_assoc]
  · intro x hx hx7
    exact (hr x ((Finset.mem_union.mp hx).resolve_left (fun h => hx7 (hm x h)))).2

/-- The short prefix and the complementary construction give both counts. -/
theorem fifth_seven_lower {n N : ℕ} (h60 : 60 ∣ n) (h7 : ¬ 7 ∣ n)
    (hlo : n / 6 + 1000 ≤ N) (hhi : 5 * N ≤ n) (hn : 100000000 ≤ n) :
    sevenCount N n + 3 ≤ intervalMaximumSize N n ∧
      n / 2 - N + sevenCount N n + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  classical
  constructor
  · obtain ⟨A, hA, hc, hr⟩ := fifth_seven_prefix h60 h7 hlo hn (by decide : 2 ≤ 2)
    rw [← hc]
    exact le_intervalMaximumSize hA (seven_avoids h60 h7 hr)
  obtain ⟨P, hP, hc, hr⟩ := fifth_seven_prefix h60 h7 hlo hn (by decide : 0 ≤ 2)
  let Y := Finset.Ioc N (n / 2)
  let pick (y : ℕ) := if y ∈ sevenMonoid n then y else n - y
  let A := Y.image pick ∪ P
  have hpick (y : ℕ) (hy : y ∈ Y) : N < pick y ∧ pick y ≤ n - N - 1 ∧
      min (pick y) (n - pick y) = y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hy
    unfold pick
    split <;> omega
  have hinj : Set.InjOn pick Y := by
    intro x hx y hy he
    rw [← (hpick x hx).2.2, ← (hpick y hy).2.2, he]
  have hd : Disjoint (Y.image pick) P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick y hyY).1.not_ge (Finset.mem_Icc.mp (hP hy)).2
  have hsize : A.card = n / 2 - N + sevenCount N n + 1 := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hinj, Nat.card_Ioc,
      hc, Nat.add_assoc]
  have hA : A ⊆ Finset.Icc 1 (n - N - 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hlo, hhi, _⟩ := hpick y hy
      exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hP h)
      exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  rw [← hsize]
  apply le_intervalMaximumSize hA
  apply seven_high_avoids h60 h7
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hylo, hyhi⟩ := Finset.mem_Ioc.mp hy
    unfold pick
    split
    · rename_i hmem
      exact Or.inr (Or.inl hmem)
    · rename_i hmem
      right
      right
      rw [Nat.sub_sub_self (by omega : y ≤ n)]
      exact ⟨by omega, by omega, hmem⟩
  · by_cases hx7 : 7 ∣ x
    · have hpos := (Finset.mem_Icc.mp (hP h)).1
      exact Or.inr (Or.inl (Or.inr ⟨0, by rw [zero_mul]; exact hpos, by simpa using hx7⟩))
    obtain ⟨hx7', i, hi⟩ := hr x h hx7
    rcases (show n / 6 ≤ x by omega).eq_or_lt with he | he
    · exact Or.inl he.symm
    · exact Or.inr (Or.inl (Or.inr ⟨1, by simpa using he, by simpa using hx7'⟩))

end Erdos361.Reciprocal
