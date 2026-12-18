module

public import Erdos361.Exact.SevenMore

/-!
# Counting the order-seven progressions past one third

After fixing a few terms, every label-one site either gives a
distinct missing multiple or lies past the resulting threshold.
The fixed terms have total label five.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- All nonmultiples must be in the active classes and above the
indicated lower bounds. Only the reflected cutoff uses label three. -/
def SevenMoreShape (M n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, 7 ∣ x ∨ (7 ∣ x + n ∧ 1000 * (n / 6) ≤ 1000 * x + n) ∨
    (7 ∣ x + 2 * n ∧ 1000 * (n / 3) ≤ 1000 * x + n) ∨
    (n / 2 ≤ M ∧ 7 ∣ x + 3 * n ∧ 1000 * (n / 2) ≤ 1000 * x + n)

def sevenMoreClass (A : Finset ℕ) (n j : ℕ) : Finset ℕ :=
  A.filter fun x => 7 ∣ x + j * n

/-- Using the last available site retains the integer rounding
of the progression, even if its first terms lie below the threshold. -/
def sevenMoreTop (M t : ℕ) : ℕ := t + 7 * ((M - t) / 7)

theorem seven_more_rank {X : Finset ℕ} {M t x : ℕ} (ht : t ≤ M)
    (hX : ∀ y ∈ X, x ≤ y ∧ y ≤ M ∧ y % 7 = t % 7) (hx : x ≤ sevenMoreTop M t + 7) :
    7 * X.card + x ≤ sevenMoreTop M t + 7 := by
  let f (y : ℕ) := (sevenMoreTop M t - y) / 7
  have hmap : Set.MapsTo f X (range ((sevenMoreTop M t + 7 - x) / 7)) := by
    intro y hy
    obtain ⟨_, _, _⟩ := hX y hy
    apply mem_range.mpr
    unfold f sevenMoreTop
    omega
  have hinj : Set.InjOn f X := by
    intro y hy z hz he
    obtain ⟨_, _, _⟩ := hX y hy
    obtain ⟨_, _, _⟩ := hX z hz
    unfold f sevenMoreTop at he
    omega
  have := card_le_card_of_injOn f hmap hinj
  rw [card_range] at this
  omega

/-- Terms combined with B either exceed n or force a missing multiple
of seven. B and X need contain only nonmultiples. -/
theorem seven_more_charge {A B X : Finset ℕ} {M n : ℕ} (h6 : 6 ∣ n)
    (ha : Avoids A n) (hB : B ⊆ A) (hb : ∀ y ∈ B, ¬ 7 ∣ y)
    (hd : 7 ∣ (∑ b ∈ B, b) + 5 * n) (hu : n / 6 ≤ M)
    (hroom : n ≤ sevenMoreTop M (n / 6) + ∑ b ∈ B, b)
    (hX : ∀ x ∈ X, x ∈ A ∧ x ∉ B ∧ ¬ 7 ∣ x ∧ 7 ∣ x + n ∧
      x ≤ M ∧ n ≤ M + x + ∑ b ∈ B, b) :
    7 * X.card + n ≤ sevenMoreTop M (n / 6) + (∑ b ∈ B, b) +
      7 * (multiplesInInterval M 7 \ A).card := by
  let s := ∑ b ∈ B, b
  let Y := X.filter fun x => x + s ≤ n
  let Z := X.filter fun x => ¬ x + s ≤ n
  change 7 ∣ s + 5 * n at hd
  have hdef (x : ℕ) (hx : x ∈ Y) : x + s < n ∧ n - (x + s) ∈ multiplesInInterval M 7 \ A := by
    obtain ⟨hxX, hsum⟩ := mem_filter.mp hx
    obtain ⟨hxA, hxB, hx7, hdiv, _, hlow⟩ := hX x hxX
    change n ≤ M + x + s at hlow
    have hsub := insert_subset hxA hB
    have hlt : x + s < n := lt_of_le_of_ne hsum (by
      simpa only [sum_insert hxB] using ha _ (mem_powerset.mpr hsub))
    let y := n - (x + s)
    have hy : 7 ∣ y := by unfold y; omega
    refine ⟨hlt, mem_sdiff.mpr ⟨mem_image.mpr ⟨y / 7, mem_Icc.mpr ⟨?_, ?_⟩,
      Nat.mul_div_cancel' hy⟩, ?_⟩⟩
    · unfold y at *
      omega
    · unfold y
      omega
    · intro hyA
      have hne : y ∉ insert x B := by
        intro h
        rcases mem_insert.mp h with h | h
        · exact hx7 (h ▸ hy)
        · exact hb _ h hy
      apply ha _ (mem_powerset.mpr (insert_subset hyA hsub))
      rw [sum_insert hne, sum_insert hxB, Nat.sub_add_cancel hsum]
  have hY : Y.card ≤ (multiplesInInterval M 7 \ A).card := by
    apply card_le_card_of_injOn (fun x => n - (x + s)) (fun x hx => (hdef x hx).2)
    intro x hx y hy he
    have := (hdef x hx).1
    have := (hdef y hy).1
    dsimp at he
    omega
  have hZ : 7 * Z.card + n ≤ sevenMoreTop M (n / 6) + s := by
    let f (x : ℕ) := (x + s - n) / 7
    have hm : Set.MapsTo f Z (Icc 1 ((sevenMoreTop M (n / 6) + s - n) / 7)) := by
      intro x hx
      obtain ⟨hxX, hsum⟩ := mem_filter.mp hx
      obtain ⟨_, _, _, hdiv, hxM, _⟩ := hX x hxX
      apply mem_Icc.mpr
      unfold f sevenMoreTop
      omega
    have hi : Set.InjOn f Z := by
      intro x hx y hy he
      obtain ⟨hxX, hxs⟩ := mem_filter.mp hx
      obtain ⟨hyX, hys⟩ := mem_filter.mp hy
      have := (hX x hxX).2.2.2.1
      have := (hX y hyX).2.2.2.1
      unfold f at he
      omega
    have := card_le_card_of_injOn f hm hi
    rw [Nat.card_Icc] at this
    change n ≤ sevenMoreTop M (n / 6) + s at hroom
    omega
  have hsplit : Y.card + Z.card = X.card := X.card_filter_add_card_filter_not _
  unfold s at hZ
  omega

end Erdos361.Reciprocal
