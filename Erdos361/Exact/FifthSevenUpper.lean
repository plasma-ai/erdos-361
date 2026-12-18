module

public import Erdos361.Exact.SevenFinite
import all Erdos361.Exact.SevenUpper
import all Erdos361.Exact.SevenUpperHigh
import Erdos361.Exact.OuterPairs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Upper counts on the first order-seven ramp

Six low nonmultiples leave a deficit at most n / 25. The missing
multiple therefore lies in the prefix even for cutoffs just above n / 6.
For the reflected cutoff the same estimate puts each selected site
sufficiently close to the midpoint.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Restrict the missing multiple from six summands to the short prefix. -/
private theorem fifth_seven_deficit {n N : ℕ} {A B : Finset ℕ} (h60 : 60 ∣ n)
    (hlo : n / 6 + 1000 ≤ N) (ha : Avoids A n) (hb : B ⊆ A) (hcard : B.card = 6)
    (hB : ∀ x ∈ B, ¬ 7 ∣ x ∧ 7 ∣ x + n ∧ 4 * n ≤ 25 * x ∧ x ≤ n / 6 + 14) :
    (∑ b ∈ B, b) < n ∧ n - (∑ b ∈ B, b) ∈ multiplesInInterval N 7 \ A := by
  obtain ⟨hlt, hmiss⟩ := seven_deficit (N := n) h60 (by omega) ha hb hcard hB
  have hlow := Finset.sum_le_sum (fun x hx => (hB x hx).2.2.1)
  rw [Finset.sum_const, ← Finset.mul_sum, smul_eq_mul, hcard] at hlow
  obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hmiss
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
  obtain ⟨hi, _⟩ := Finset.mem_Icc.mp hi
  change 7 * i = n - ∑ b ∈ B, b at heq
  exact ⟨hlt, Finset.mem_sdiff.mpr
    ⟨Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, by omega⟩, heq⟩, hnot⟩⟩

/-- Each term past the first five gives a distinct hole. -/
private theorem fifth_seven_low {n N : ℕ} {A E : Finset ℕ} (h60 : 60 ∣ n)
    (hlo : n / 6 + 1000 ≤ N) (ha : Avoids A n) (he : E ⊆ A)
    (hE : ∀ x ∈ E, ¬ 7 ∣ x ∧ 7 ∣ x + n ∧ 4 * n ≤ 25 * x ∧ x ≤ n / 6 + 14) :
    E.card ≤ (multiplesInInterval N 7 \ A).card + 5 := by
  by_cases h5 : 5 ≤ E.card
  · obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq h5
    have hstep (x : ℕ) (hx : x ∈ E \ C) :
        x + (∑ c ∈ C, c) < n ∧ n - (x + ∑ c ∈ C, c) ∈ multiplesInInterval N 7 \ A := by
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
      have hsub := Finset.insert_subset hmem hC
      have hcount : (insert x C).card = 6 := by
        rw [Finset.card_insert_of_notMem hnot, hc]
      simpa only [Finset.sum_insert hnot] using
        fifth_seven_deficit h60 hlo ha (hsub.trans he) hcount (fun y hy => hE y (hsub hy))
    let f (x : ℕ) := n - (x + ∑ c ∈ C, c)
    have hmaps : Set.MapsTo f (E \ C : Finset ℕ) (multiplesInInterval N 7 \ A : Finset ℕ) :=
      fun x hx => (hstep x hx).2
    have hinj : Set.InjOn f (E \ C : Finset ℕ) := by
      intro x hx y hy heq
      have hxlt := (hstep x hx).1
      have hylt := (hstep y hy).1
      dsimp [f] at heq
      omega
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_sdiff_of_subset hC] at hle
    omega
  · omega

/-- Counting the tail above the second site past n / 6 leaves room
for three extra terms beyond the strict model. -/
theorem fifth_seven_upper {n N : ℕ} {A : Finset ℕ} (h60 : 60 ∣ n) (_h7 : ¬ 7 ∣ n)
    (hlo : n / 6 + 1000 ≤ N) (_hhi : 5 * N ≤ n) (_hn : 100000000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hclass : ∀ x ∈ A, 7 ∣ x ∨ (7 ∣ x + n ∧ 4 * n ≤ 25 * x)) :
    A.card ≤ sevenCount N n + 3 := by
  let T := A.filter (fun x => ¬ 7 ∣ x)
  let E := T.filter (· ≤ n / 6 + 14)
  have hE : E.card ≤ (multiplesInInterval N 7 \ A).card + 5 := by
    apply fifth_seven_low h60 hlo ha ((Finset.filter_subset _ T).trans (Finset.filter_subset _ A))
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hx7⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hdiv, hlow⟩ := (hclass x hxA).resolve_left hx7
    exact ⟨hx7, hdiv, hlow, htop⟩
  have hcount : A.card + (multiplesInInterval N 7 \ A).card ≤
      N / 7 + ((N + n) / 7 - (n / 6 + 14 + n) / 7) + E.card :=
    seven_accounting_at (n / 6 + 14) hA fun x hx => (hclass x hx).imp_right And.left
  have hfloor : (n / 6 + 14 + n) / 7 = n / 6 + 2 := by omega
  unfold sevenCount
  omega

/-- The first site of a chain lies near n / 3, the second just below
n / 2. Assigning the midpoint itself to x accounts for its possible
absence without a separate case in the final count. -/
private theorem fifth_seven_low_high {n N : ℕ} {A E : Finset ℕ} (h60 : 60 ∣ n)
    (hlo : n / 6 + 1000 ≤ N) (hhi : 5 * N ≤ n) (hn : 100000000 ≤ n) (ha : Avoids A n)
    (hE : ∀ z ∈ E, z ∈ A ∧ 7 ∣ z + n ∧ 4 * n ≤ 25 * z ∧ z ≤ n / 6) :
    E.card ≤ ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card +
      (multiplesInInterval N 7 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases he : E.Nonempty
  · let x := E.min' he
    have hx : x ∈ E := E.min'_mem he
    obtain ⟨hxA, hx7, hxlo, hxhi⟩ := hE x hx
    let f (z : ℕ) := if z = x then n / 2 else if x + z ∈ A then x + (x + z) else x + z
    have hsite (z : ℕ) (hz : z ∈ E) :
        N < f z ∧ f z ≤ n / 2 ∧
          (f z ∈ A → n ≤ 2 * f z + N ∧ 7 ∣ f z + 3 * n) ∧
          (f z ∉ A → n - f z ∉ A) := by
      obtain ⟨hzA, hz7, hzlo, hzhi⟩ := hE z hz
      have hmin : x ≤ z := E.min'_le z hz
      unfold f
      split_ifs with heq hmem
      · exact ⟨by omega, le_rfl, fun _ => ⟨by omega, by omega⟩,
          fun h => by rwa [show n - n / 2 = n / 2 by omega]⟩
      · exact ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩,
          fun _ => seven_partner ha hxA hmem (by omega) (by omega)⟩
      · exact ⟨by omega, by omega, fun h => (hmem h).elim,
          fun _ => seven_partner ha hxA hzA (Ne.symm heq) (by omega)⟩
    have hinj : Set.InjOn f E := by
      intro z hz w hw heq
      obtain ⟨_, _, hzlo, hzhi⟩ := hE z hz
      obtain ⟨_, _, hwlo, hwhi⟩ := hE w hw
      have hzmin : x ≤ z := E.min'_le z hz
      have hwmin : x ≤ w := E.min'_le w hw
      unfold f at heq
      split_ifs at heq <;> omega
    let Y := E.image f
    have hcard : Y.card = E.card := Finset.card_image_of_injOn hinj
    have hempty : Y \ A ⊆ (Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
      intro y hy
      obtain ⟨hyY, hnot⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyY
      obtain ⟨hlo, hhi, _, hmiss⟩ := hsite z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hnot, hmiss hnot⟩
    have hsel : (Y ∩ A).card ≤ (multiplesInInterval N 7 \ (A ∩ Finset.Icc 1 N)).card + 1 := by
      apply seven_selected ha
      intro y hy
      obtain ⟨hyY, hyA⟩ := Finset.mem_inter.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyY
      obtain ⟨hlo, hhi, hsel, _⟩ := hsite z hz
      exact ⟨hyA, hlo, hhi, hsel hyA⟩
    have := Finset.card_le_card hempty
    have := Finset.card_sdiff_add_card_inter Y A
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- The mixed prefix and complementary pairs permit only one extra
element above the strict ramp count. -/
theorem fifth_seven_upper_high {n N : ℕ} {A : Finset ℕ} (h60 : 60 ∣ n) (_h7 : ¬ 7 ∣ n)
    (hlo : n / 6 + 1000 ≤ N) (hhi : 5 * N ≤ n) (hn : 100000000 ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hclass : ∀ x ∈ A ∩ Finset.Icc 1 N, 7 ∣ x ∨ (7 ∣ x + n ∧ 4 * n ≤ 25 * x)) :
    A.card ≤ n / 2 - N + sevenCount N n + 1 := by
  let C := A ∩ Finset.Icc 1 N
  let E := (C.filter (fun x => ¬ 7 ∣ x)).filter (· ≤ n / 6)
  have hE : ∀ x ∈ E, x ∈ A ∧ 7 ∣ x + n ∧ 4 * n ≤ 25 * x ∧ x ≤ n / 6 := by
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxC, hx7⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hdiv, hlo⟩ := (hclass x hxC).resolve_left hx7
    exact ⟨(Finset.mem_inter.mp hxC).1, hdiv, hlo, htop⟩
  have hlow := fifth_seven_low_high h60 hlo hhi hn ha hE
  have hcount : C.card + (multiplesInInterval N 7 \ C).card ≤
      N / 7 + ((N + n) / 7 - (n / 6 + n) / 7) + E.card :=
    seven_accounting_at (n / 6) Finset.inter_subset_right
      fun x hx => (hclass x hx).imp_right And.left
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have hfloor : (n / 6 + n) / 7 = n / 6 := by omega
  unfold C at hcount
  unfold sevenCount
  omega

end Erdos361.Reciprocal
