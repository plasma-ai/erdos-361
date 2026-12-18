module

public import Erdos361.Exact.HalfLower
import Erdos361.Exact.Prefix
import Erdos361.Exact.RestrictedSum
import Erdos361.Exact.Separation

/-!
# Exact upper bound near one half from a bound on missing terms

The endpoint P of the dense interval may lie below the endpoint M of the
whole set. This allows the same count on both sides of the midpoint.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A sum of terms at most B cannot cross B when dense pairs fill the next B deficits. -/
private theorem small_sum_le {A S : Finset ℕ} {n u P H B : ℕ} (ha : Avoids A n)
    (hH : H = P - u - (A ∩ Finset.Ioc u P).card) (hB : B = n - 2 * P + 2 * H)
    (hroom : 2 * B + 2 * (u + 1) + 2 * H + 1 ≤ n) (hBu : B ≤ u)
    (hS : S ⊆ A) (hs : ∀ x ∈ S, x ≤ B) : (∑ x ∈ S, x) ≤ B := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hprev := ih ((Finset.subset_insert x S).trans hS)
      (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    have hle := hs x (Finset.mem_insert_self x S)
    by_contra! h
    apply no_intermediate_sum ha hS (fun y hy => (hs y hy).trans hBu) hH
    · rw [Finset.sum_insert hx]
      omega
    · omega

/-- The smallest two possible middle terms leave room for the third. -/
private theorem middle_card_le {A C : Finset ℕ} {n v : ℕ} (ha : Avoids A n)
    (hv : n / 3 < v) (hC : C ⊆ A) (hcv : C ⊆ Finset.Icc 1 v)
    (hlo : ∀ x ∈ C, n ≤ v + 2 * x) : C.card ≤ v - n / 3 + 1 := by
  by_contra! h
  have hsize := Finset.card_le_card hcv
  rw [Nat.card_Icc] at hsize
  have hupper (B : Finset ℕ) (hB : B ⊆ C) (hc : B.card = 3 - 1) :
      n ≤ v + ∑ x ∈ B, x := by
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
    have heq := Finset.eq_of_subset_of_card_le
      (show {x, y} ⊆ B from Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by simp [hne, hc])
    rw [← heq]
    simp only [Finset.sum_pair hne]
    have := hlo x (hB hx)
    have := hlo y (hB hy)
    omega
  obtain ⟨B, hB, _, hsum⟩ := exists_restricted_sum (s := n) (j := 3) hcv
    (by omega) (by omega) (by omega) hupper
  exact ha B (Finset.mem_powerset.mpr (hB.trans hC)) hsum

/-- Reflect the high terms into the lower member of each pair summing to n minus
the chosen prefix. The midpoint, if present, counts once. -/
theorem top_card_le {A S T : Finset ℕ} {n v M : ℕ} (ha : Avoids A n)
    (hS : S ⊆ A) (hsmall : ∀ x ∈ S, x ≤ v) (hT : T ⊆ A)
    (htop : ∀ x ∈ T, v < x ∧ x ≤ M) (hv : v ≤ M)
    (hroom : M + v + (∑ x ∈ S, x) < n) :
    T.card + v ≤ min M ((n - ∑ x ∈ S, x) / 2) := by
  let w := n - ∑ x ∈ S, x
  let slot (x : ℕ) := min x (w - x)
  have hmaps : Set.MapsTo slot T (Finset.Ioc v (min M (w / 2))) := by
    intro x hx
    have := htop x hx
    change slot x ∈ Finset.Ioc _ _
    rw [Finset.mem_Ioc]
    dsimp [slot, w]
    omega
  have hinj : (T : Set ℕ).InjOn slot := by
    intro x hx y hy heq
    by_contra hne
    have hxy := htop x hx
    have hyv := htop y hy
    have hxS : x ∉ S := fun h => (Nat.not_le.mpr hxy.1) (hsmall x h)
    have hyS : y ∉ S := fun h => (Nat.not_le.mpr hyv.1) (hsmall y h)
    apply ha (insert x (insert y S))
      (Finset.mem_powerset.mpr (Finset.insert_subset (hT hx) (Finset.insert_subset (hT hy) hS)))
    rw [Finset.sum_insert (by simp [hne, hxS]), Finset.sum_insert hyS]
    dsimp [slot, w] at heq
    omega
  have hbound := Finset.card_le_card_of_injOn slot hmaps hinj
  rw [Nat.card_Ioc] at hbound
  dsimp [w] at hbound
  omega

/-- A finite form of the upper bound in the half-interval argument. H counts
holes above n / 3 through P. B is the largest possible small term, and v is
the end of the middle interval. The two room conditions hold eventually
when H = o(n), P / n tends to min(c, 1-c) and 4/9 < c < 5/9. -/
theorem half_interval_upper {A : Finset ℕ} {n M P H B v L : ℕ}
    (hn : 6 ∣ n) (hP : 2 * P ≤ n) (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A n)
    (hH : H = P - n / 3 - (A ∩ Finset.Ioc (n / 3) P).card)
    (hB : B = n - 2 * P + 2 * H) (hv : v = n / 3 + 4 * H + 4)
    (hroom : 2 * B + 2 * H + 3 ≤ n / 3) (htop : M + v + B < n) (hvm : v ≤ M)
    (hL : n - 2 * M < (L + 1) * (L + 2) / 2) :
    A.card ≤ min M (n / 2) - n / 3 + 1 + L := by
  let E := A.filter (· ≤ B)
  let U := A.filter (fun x => ¬ x ≤ B)
  let C := U.filter (· ≤ v)
  let T := U.filter (fun x => ¬ x ≤ v)
  have hsplit : E.card + U.card = A.card := A.card_filter_add_card_filter_not (· ≤ B)
  have hsplit' : C.card + T.card = U.card := U.card_filter_add_card_filter_not (· ≤ v)
  have hEA : E ⊆ A := Finset.filter_subset _ _
  have hUA : U ⊆ A := Finset.filter_subset _ _
  have hCA : C ⊆ A := (Finset.filter_subset _ _).trans hUA
  have hTA : T ⊆ A := (Finset.filter_subset _ _).trans hUA
  have hE : E ⊆ Finset.Icc 1 B := fun _ hx =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA (hEA hx))).1, (Finset.mem_filter.mp hx).2⟩
  have hC : C ⊆ Finset.Icc 1 v := fun _ hx =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA (hCA hx))).1, (Finset.mem_filter.mp hx).2⟩
  have hT (x : ℕ) (hx : x ∈ T) : v < x ∧ x ≤ M :=
    ⟨Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2, (Finset.mem_Icc.mp (hA (hTA hx))).2⟩
  have hmiddle := middle_card_le ha (show n / 3 < v by omega) hCA hC (by
    intro x hx
    have hxB := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    by_contra! hex
    exact no_intermediate ha (hCA hx) (by omega) hH (by omega) (by omega))
  have hpair (S : Finset ℕ) (hS : S ⊆ E) :
      T.card + v ≤ min M ((n - ∑ x ∈ S, x) / 2) := by
    have hs (x : ℕ) (hx : x ∈ S) := (Finset.mem_Icc.mp (hE (hS hx))).2
    have hsum := small_sum_le ha hH hB (by omega) (by omega) (hS.trans hEA) hs
    exact top_card_le ha (hS.trans hEA) (fun x hx => (hs x hx).trans (by omega))
      hTA hT hvm (by omega)
  by_cases he : E.card ≤ L
  · have h := hpair ∅ (Finset.empty_subset E)
    rw [Finset.sum_empty] at h
    omega
  obtain ⟨S, hS, hlo, _⟩ := exists_prefix_sum hE hL (Nat.lt_of_not_ge he)
  have h := hpair S hS
  have hsum := small_sum_le ha hH hB (by omega) (by omega) (hS.trans hEA)
    (fun _ hx => (Finset.mem_Icc.mp (hE (hS hx))).2)
  omega

/-- On the closed numerical band, the exact count follows if every competitive
set misses fewer than n / 72 - 1 sites in the specified interval. The written
stability proof only supplies this hypothesis in the open band, eventually. -/
theorem half_interval_eq_of_stability {n M L : ℕ} (hn : 6 ∣ n)
    (hleft : 17 * n ≤ 36 * M) (hright : 36 * M ≤ 19 * n)
    (hsmall : L < n / 3) (hlo : L * (L + 1) / 2 ≤ n - 2 * M)
    (hhi : n - 2 * M < (L + 1) * (L + 2) / 2)
    (hstable : ∀ A ⊆ Finset.Icc 1 M, Avoids A n →
      min M (n / 2) - n / 3 + 1 ≤ A.card →
      let P := min M (n - M - 1)
      72 * (P - n / 3 - (A ∩ Finset.Ioc (n / 3) P).card + 1) < n) :
    intervalMaximumSize M n = min M (n / 2) - n / 3 + 1 + L := by
  refine le_antisymm (intervalMaximumSize_le ?_) (half_interval_lower hn (by omega) hsmall hlo)
  intro A hA ha
  by_cases hsize : min M (n / 2) - n / 3 + 1 ≤ A.card
  · let P := min M (n - M - 1)
    let H := P - n / 3 - (A ∩ Finset.Ioc (n / 3) P).card
    have hbound : 72 * (H + 1) < n := hstable A hA ha hsize
    have hP : 2 * P ≤ n := by unfold P; omega
    have hwidth : n - 2 * P ≤ n / 18 + 2 := by unfold P; omega
    exact half_interval_upper (H := H) hn hP hA ha rfl rfl rfl
      (by omega) (by omega) (by omega) hhi
  · omega

end Erdos361.Reciprocal
