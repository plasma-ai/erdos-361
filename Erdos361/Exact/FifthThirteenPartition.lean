module

public import Erdos361.Exact.FifthThirteenDefs
import Erdos361.Exact.FifthThirteenPartitionRank
import Erdos361.Exact.FifthThirteenPartitionPair
import Erdos361.Exact.FifthThirteenEdgeLabels

/-!
# Partitions of twelve with two free terms

Fix the least available term in each prescribed class, leaving two
active classes for the final adjustment. The terminal segment bounds
track the cost of the remaining selection at every step.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private def fifthThirteenCost (i j : ℕ) : List ℕ → (ℕ → ℤ) → ℤ
  | [], e => 2 + (if i = j then 1 else 0) - e i - e j
  | l :: L, e => 1 - e l + fifthThirteenCost i j L (fun u => e u - if u = l then 1 else 0)

private theorem fifth_thirteen_pair_finish {A : Finset ℕ} {v m M g i j Y : ℕ}
    (h13 : ¬ 13 ∣ 12 * v) (hm : m ≤ 12) (hmargin : m * v + g ≤ M)
    (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 12 → y ≡ l * v [MOD 13] → l * v ≤ y + g / 1000)
    (hi : i ≤ m) (hj : j ≤ m) (hci : 0 < (fifthThirteenClass A v i).card)
    (hcj : 0 < (fifthThirteenClass A v j).card)
    (hmod : Y + (i + j) * v ≡ 12 * v [MOD 13])
    (hlo : (Y : ℤ) + ((i + j) * v : ℕ) +
      13 * fifthThirteenCost i j [] (fifthThirteenExcess A v M) ≤ (12 * v : ℕ))
    (hhi : 12 * v ≤ Y + (i + j) * v + 10 * (g / 1000)) :
    ∃ B ⊆ A, Y + (∑ b ∈ B, b) = 12 * v := by
  obtain ⟨x, a, hx, hX, ha, hxa, he⟩ :=
    fifth_thirteen_rank hA ((Nat.mul_le_mul_right v hi).trans (by omega)) hci
  obtain ⟨y, b, hy, hZ, hb, hyb, hf⟩ :=
    fifth_thirteen_rank hA ((Nat.mul_le_mul_right v hj).trans (by omega)) hcj
  obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyA, hymod⟩ := Finset.mem_filter.mp hy
  have hxlo := hedge x hxA i (by omega) hxmod
  have hylo := hedge y hyA j (by omega) hymod
  have hroom : 12 * v - Y ≤ M + x ∧ 12 * v - Y ≤ M + y := by
    have h₁ := Nat.mul_le_mul_right v hi
    have h₂ := Nat.mul_le_mul_right v hj
    rw [Nat.add_mul] at hhi
    omega
  rw [Nat.add_mul] at hmod hlo
  have hlow : Y + a + b ≤ 12 * v := by
    unfold fifthThirteenCost at hlo
    split at hlo <;> omega
  have hres : 12 * v - Y ≡ x + y [MOD 13] := by
    apply Nat.ModEq.add_left_cancel' Y
    rw [Nat.add_sub_of_le (by omega : Y ≤ 12 * v)]
    exact hmod.symm.trans ((hxmod.add hymod).symm.add_left Y)
  have hfinish (u z : ℕ) (hu : u ∈ A) (hz : z ∈ A) (hne : u ≠ z)
      (hs : u + z = 12 * v - Y) : ∃ B ⊆ A, Y + (∑ b ∈ B, b) = 12 * v := by
    refine ⟨{u, z}, Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hz), ?_⟩
    rw [Finset.sum_pair hne]
    omega
  by_cases hij : i = j
  · subst j
    have hd : 2 * a + 13 ≤ 12 * v - Y := by
      simp only [fifthThirteenCost, ite_true] at hlo
      omega
    have hh : 12 * v - Y ≡ 2 * x [MOD 13] := by
      rw [two_mul]
      apply Nat.ModEq.add_left_cancel' Y
      rw [Nat.add_sub_of_le (by omega : Y ≤ 12 * v)]
      exact hmod.symm.trans ((hxmod.add hxmod).symm.add_left Y)
    obtain ⟨u, hu, z, hz, hne, hs⟩ := fifth_thirteen_double hx hX ha hh hd hroom.1
    exact hfinish u z (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hz).1 hne hs
  · obtain ⟨u, hu, z, hz, hs⟩ := fifth_thirteen_pair hx hy hX hZ ha hb hres (by omega) hroom
    obtain ⟨huA, hum⟩ := Finset.mem_filter.mp hu
    obtain ⟨hzA, hzm⟩ := Finset.mem_filter.mp hz
    refine hfinish u z huA hzA ?_ hs
    rintro rfl
    exact hij (fifth_thirteen_unique h13 (by omega) (by omega) (hum.symm.trans hzm))

private theorem fifth_thirteen_erase {A : Finset ℕ} {v M l x : ℕ} (h13 : ¬ 13 ∣ 12 * v)
    (hl : l ≤ 12) (hx : x ∈ fifthThirteenClass A v l) :
    (∀ u : ℕ, u ≤ 12 →
      (fifthThirteenClass A v u).card ≤ (fifthThirteenClass (A.erase x) v u).card + 1) ∧
    (∀ u : ℕ, u ≤ 12 → fifthThirteenExcess (A.erase x) v M u =
      fifthThirteenExcess A v M u - if u = l then 1 else 0) := by
  have herase (u : ℕ) :
      fifthThirteenClass (A.erase x) v u = (fifthThirteenClass A v u).erase x := by
    simp [fifthThirteenClass, Finset.filter_erase]
  constructor
  · intro u _
    rw [herase]
    have := Finset.pred_card_le_card_erase (s := fifthThirteenClass A v u) (a := x)
    omega
  · intro u hu
    unfold fifthThirteenExcess
    rw [herase]
    by_cases he : u = l
    · subst u
      rw [ite_eq_left rfl, Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    · have hnot : x ∉ fifthThirteenClass A v u := fun h =>
        he (fifth_thirteen_unique h13 hu hl
          ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp hx).2))
      rw [ite_eq_right he, Finset.erase_eq_of_notMem hnot, sub_zero]

private theorem fifth_thirteen_cost_congr {i j : ℕ} {L : List ℕ} {f g : ℕ → ℤ}
    (hi : i ≤ 12) (hj : j ≤ 12) (hL : ∀ u ∈ L, u ≤ 12) (h : ∀ u : ℕ, u ≤ 12 → f u = g u) :
    fifthThirteenCost i j L f = fifthThirteenCost i j L g := by
  induction L generalizing f g with
  | nil => simp only [fifthThirteenCost, h i hi, h j hj]
  | cons l L ih =>
    rw [fifthThirteenCost, fifthThirteenCost, h l (hL l (List.mem_cons_self ..))]
    exact congrArg _ (ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
      (fun u hu => by simp only [h u hu]))

private theorem fifth_thirteen_select {A : Finset ℕ} {v m M g i j Y : ℕ} {L : List ℕ}
    (h13 : ¬ 13 ∣ 12 * v) (hm : m ≤ 12) (hmargin : m * v + g ≤ M)
    (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 12 → y ≡ l * v [MOD 13] → l * v ≤ y + g / 1000)
    (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (hL : ∀ u ∈ L, 1 ≤ u ∧ u ≤ m)
    (hc : ∀ u : ℕ, 1 ≤ u → u ≤ m → L.length < (fifthThirteenClass A v u).card)
    (hmod : Y + (L.sum + i + j) * v ≡ 12 * v [MOD 13])
    (hlo : (Y : ℤ) + ((L.sum + i + j) * v : ℕ) +
      13 * fifthThirteenCost i j L (fifthThirteenExcess A v M) ≤ (12 * v : ℕ))
    (hhi : 12 * v + L.length * (g / 1000) ≤ Y + (L.sum + i + j) * v + 10 * (g / 1000)) :
    ∃ B ⊆ A, Y + (∑ b ∈ B, b) = 12 * v := by
  induction L generalizing A Y with
  | nil =>
    simp only [List.sum_nil, List.length_nil, zero_add, zero_mul, add_zero] at hmod hlo hhi
    exact fifth_thirteen_pair_finish h13 hm hmargin hA hedge him hjm
      (hc i hi him) (hc j hj hjm) hmod hlo hhi
  | cons l L ih =>
    obtain ⟨hl, hlm⟩ := hL l (List.mem_cons_self ..)
    have hc' := Nat.zero_lt_of_lt (hc l hl hlm)
    obtain ⟨x, a, hx, _, _, hxa, ha⟩ :=
      fifth_thirteen_rank hA ((Nat.mul_le_mul_right _ hlm).trans (by omega)) hc'
    obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
    have hxlo := hedge x hxA l (hlm.trans hm) hxmod
    obtain ⟨herase, hcost⟩ := fifth_thirteen_erase (M := M) h13 (hlm.trans hm) hx
    have ht (u : ℕ) (hu : u ∈ L) := hL u (List.mem_cons_of_mem _ hu)
    have hsplit : ((l :: L).sum + i + j) * v = l * v + (L.sum + i + j) * v := by
      simp only [List.sum_cons, Nat.add_mul, Nat.add_assoc]
    rw [hsplit, Nat.cast_add, fifthThirteenCost] at hlo
    rw [hsplit, List.length_cons, Nat.succ_mul L.length] at hhi
    rw [hsplit, ← Nat.add_assoc] at hmod
    have hc' : ∀ u : ℕ, 1 ≤ u → u ≤ m → L.length < (fifthThirteenClass (A.erase x) v u).card := by
      intro u hu hu'
      have h := hc u hu hu'
      rw [List.length_cons] at h
      have := herase u (by omega)
      omega
    have hlo' : ((Y + x : ℕ) : ℤ) + ((L.sum + i + j) * v : ℕ) +
        13 * fifthThirteenCost i j L (fifthThirteenExcess (A.erase x) v M) ≤ (12 * v : ℕ) := by
      rw [fifth_thirteen_cost_congr (by omega) (by omega) (fun u hu => (ht u hu).2.trans hm) hcost]
      omega
    have hmod' : Y + x + (L.sum + i + j) * v ≡ 12 * v [MOD 13] :=
      ((hxmod.add_left Y).add_right _).trans hmod
    obtain ⟨B, hB, hs⟩ := ih ((Finset.erase_subset _ _).trans hA)
      (fun y hy => hedge y ((Finset.mem_erase.mp hy).2)) ht hc' hmod' hlo' (by omega)
    refine ⟨insert x B, Finset.insert_subset hxA (hB.trans (Finset.erase_subset _ _)), ?_⟩
    rw [Finset.sum_insert (fun h => Finset.notMem_erase x A (hB h)), ← Nat.add_assoc]
    exact hs

/-- Once every active class has twelve terms, any partition of twelve
with two free summands has strictly positive cost. -/
private theorem fifth_thirteen_feasible {A : Finset ℕ} {v m M g : ℕ} (h13 : ¬ 13 ∣ 12 * v)
    (hm : m ≤ 12) (hmargin : m * v + g ≤ M)
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A (12 * v))
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 12 → y ≡ l * v [MOD 13] → l * v ≤ y + g / 1000)
    (hc : ∀ u : ℕ, 1 ≤ u → u ≤ m → 12 ≤ (fifthThirteenClass A v u).card)
    (i j : ℕ) (L : List ℕ) (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (hL : ∀ u ∈ L, 1 ≤ u ∧ u ≤ m) (hlen : L.length ≤ 10) (hsum : L.sum + i + j = 12) :
    0 < fifthThirteenCost i j L (fifthThirteenExcess A v M) := by
  by_contra! hcost
  have hc' : ∀ u : ℕ, 1 ≤ u → u ≤ m → L.length < (fifthThirteenClass A v u).card :=
    fun u hu hu' => lt_of_lt_of_le (by omega) (hc u hu hu')
  obtain ⟨B, hB, hs⟩ := fifth_thirteen_select (Y := 0) h13 hm hmargin hA hedge hi him hj hjm hL hc'
    (by rw [hsum, zero_add]) (by rw [hsum]; omega)
    (by rw [hsum, zero_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)
  exact ha B (Finset.mem_powerset.mpr hB) (by simpa using hs)

/-- Four ones and four twos bound the total gain below the third class. -/
theorem fifth_thirteen_partition_low {A : Finset ℕ} {v M g : ℕ}
    (h13 : ¬ 13 ∣ 12 * v) (hmargin : 2 * v + g ≤ M)
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A (12 * v))
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 12 → y ≡ l * v [MOD 13] → l * v ≤ y + g / 1000)
    (hc : ∀ u : ℕ, 1 ≤ u → u ≤ 2 → 12 ≤ (fifthThirteenClass A v u).card) :
    FifthThirteenPartsLow (fifthThirteenExcess A v M) := by
  have h := fifth_thirteen_feasible h13 (by decide : 2 ≤ 12) hmargin hA ha hedge hc
    1 2 [1, 1, 1, 2, 2, 2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  simp +decide [fifthThirteenCost] at h
  unfold FifthThirteenPartsLow
  omega

/-- Seven partitions suffice when all nine nonzero classes are active. -/
theorem fifth_thirteen_partition_high {A : Finset ℕ} {v M g : ℕ}
    (h13 : ¬ 13 ∣ 12 * v) (hmargin : 9 * v + g ≤ M)
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A (12 * v))
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 12 → y ≡ l * v [MOD 13] → l * v ≤ y + g / 1000)
    (hc : ∀ u : ℕ, 1 ≤ u → u ≤ 9 → 12 ≤ (fifthThirteenClass A v u).card) :
    FifthThirteenPartsHigh (fifthThirteenExcess A v M) := by
  have hf := fifth_thirteen_feasible h13 (by decide : 9 ≤ 12) hmargin hA ha hedge hc
  have h129 := hf 1 2 [9] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h39 := hf 3 9 [] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h138 := hf 1 3 [8] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h48 := hf 4 8 [] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h57 := hf 5 7 [] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h246 := hf 2 4 [6] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h66 := hf 6 6 [] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  simp +decide [fifthThirteenCost] at h129 h39 h138 h48 h57 h246 h66
  unfold FifthThirteenPartsHigh
  omega

end Erdos361.Reciprocal
