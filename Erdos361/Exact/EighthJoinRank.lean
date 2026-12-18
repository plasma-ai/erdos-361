module

public import Erdos361.Exact.FinalSwitchFloors
import all Erdos361.Exact.FifthThirteenPartition
import all Erdos361.Exact.FinalRampRankCount
import Mathlib.Tactic.NormNum

/-!
# The order-thirteen partition bounds at 23/60 and 11/36

In every partition used here two parts are strictly smaller than
the last active label. Reserve these for the final adjustment.
Their progressions have at least one whole threshold spacing left,
even when the last progression is short.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- If the strict count is reached, each of the at most eight active
classes has enough terms to fix four ranks and leave two free labels. -/
private theorem eighth_join_active {A : Finset ℕ} {v M m : ℕ}
    (hv : 100000 ≤ v) (hm : m ≤ 8) (hlo : m * v + v / 100 ≤ M)
    (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j ≤ 12 → y ≡ j * v [MOD 13] → j * v ≤ y + v / 1000)
    (hs : 0 ≤ ∑ i ∈ Finset.range m, fifthThirteenExcess A v M (i + 1))
    (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) : 5 ≤ (fifthThirteenClass A v j).card := by
  let e := fun i => fifthThirteenExcess A v M (i + 1)
  let C := v / 13000 + 1
  have hcap (i : ℕ) (hi : i ∈ Finset.range m) : e i ≤ C := by
    have hi' : i + 1 ≤ m := Finset.mem_range.mp hi
    have hM := Nat.mul_le_mul_right v hi'
    unfold e C
    by_cases h : 0 < (fifthThirteenClass A v (i + 1)).card
    · obtain ⟨x, a, hx, _, _, hxa, ha⟩ := fifth_thirteen_rank hA (by omega) h
      obtain ⟨hxA, hmod⟩ := Finset.mem_filter.mp hx
      have := hedge x hxA (i + 1) (by omega) hmod
      omega
    · unfold fifthThirteenExcess
      omega
  have hj' : j - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hsum := Finset.add_sum_erase (Finset.range m) e hj'
  have hrest := Finset.sum_le_card_nsmul ((Finset.range m).erase (j - 1)) e (C : ℤ)
    (fun i hi => hcap i (Finset.mem_of_mem_erase hi))
  rw [Finset.card_erase_of_mem hj', Finset.card_range, nsmul_eq_mul] at hrest
  change (∑ x ∈ (Finset.range m).erase (j - 1), e x) ≤ (↑(m - 1) : ℤ) * C at hrest
  have hc : (↑(m - 1) : ℤ) * C ≤ 7 * (C : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  change 0 ≤ ∑ i ∈ Finset.range m, e i at hs
  have hlow : -(7 * (C : ℤ)) ≤ e (j - 1) := by omega
  unfold e fifthThirteenExcess C at hlow
  rw [Nat.sub_add_cancel hj] at hlow
  have := Nat.mul_le_mul_right v hjm
  omega

/-- Erasing the first available term of each prescribed class leaves
the two reserved progressions with room to complete the sum. -/
private theorem eighth_join_select {A : Finset ℕ} {v m M i j Y : ℕ} {L : List ℕ}
    (h13 : ¬ 13 ∣ 12 * v) (hm : m ≤ 12) (hmargin : m * v ≤ M)
    (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 12 → y ≡ l * v [MOD 13] → l * v ≤ y + v / 1000)
    (hi : 1 ≤ i) (him : i < m) (hj : 1 ≤ j) (hjm : j < m)
    (hL : ∀ u ∈ L, 1 ≤ u ∧ u ≤ m)
    (hc : ∀ u : ℕ, 1 ≤ u → u ≤ m → L.length < (fifthThirteenClass A v u).card)
    (hmod : Y + (L.sum + i + j) * v ≡ 12 * v [MOD 13])
    (hlo : (Y : ℤ) + ((L.sum + i + j) * v : ℕ) +
      13 * fifthThirteenCost i j L (fifthThirteenExcess A v M) ≤ (12 * v : ℕ))
    (hhi : 12 * v + L.length * (v / 1000) ≤ Y + (L.sum + i + j) * v + 10 * (v / 1000)) :
    ∃ B ⊆ A, Y + (∑ b ∈ B, b) = 12 * v := by
  induction L generalizing A Y with
  | nil =>
    simp only [List.sum_nil, List.length_nil, zero_add, zero_mul, add_zero] at hmod hlo hhi
    have hroom : (m - 1) * v + v ≤ M := by
      rw [Nat.sub_mul, one_mul]
      have := Nat.mul_le_mul_right v (show 1 ≤ m by omega)
      omega
    exact fifth_thirteen_pair_finish h13 (by omega) hroom hA hedge (by omega) (by omega)
      (hc i hi him.le) (hc j hj hjm.le) hmod hlo hhi
  | cons l L ih =>
    obtain ⟨hl, hlm⟩ := hL l (List.mem_cons_self ..)
    obtain ⟨x, a, hx, _, _, hxa, ha⟩ := fifth_thirteen_rank hA
      ((Nat.mul_le_mul_right v hlm).trans hmargin) (Nat.zero_lt_of_lt (hc l hl hlm))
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

/-- On four labels use 1344, 11334 and three copies of 12234. These
cover every label six times while reserving two lower labels per row. -/
private theorem eighth_join_gain {l : ℕ} (hl : l = 3 ∨ l = 4 ∨ l = 7 ∨ l = 8)
    (e : ℕ → ℤ) (hf : ∀ (i j : ℕ) (L : List ℕ), 1 ≤ i ∧ i < l ∧ 1 ≤ j ∧ j < l ∧
      (∀ u ∈ L, 1 ≤ u ∧ u ≤ l) ∧ L.length ≤ 4 ∧ L.sum + i + j = 12 →
      0 < fifthThirteenCost i j L e) :
    (∑ i ∈ Finset.range l, e (i + 1)) ≤ (if l = 8 then 5 else 4 : ℕ) := by
  rcases hl with rfl | rfl | rfl | rfl
  · have h112233 := hf 1 2 [1, 2, 3, 3] (by decide)
    simp +decide [fifthThirteenCost] at h112233
    norm_num [Finset.sum_range_succ]
    omega
  · have h1344 := hf 1 3 [4, 4] (by decide)
    have h11334 := hf 1 3 [1, 3, 4] (by decide)
    have h12234 := hf 1 2 [2, 3, 4] (by decide)
    simp +decide [fifthThirteenCost] at h1344 h11334 h12234
    norm_num [Finset.sum_range_succ]
    omega
  · have h345 := hf 3 4 [5] (by decide)
    have h246 := hf 2 4 [6] (by decide)
    have h156 := hf 1 5 [6] (by decide)
    have h237 := hf 2 3 [7] (by decide)
    have h147 := hf 1 4 [7] (by decide)
    simp +decide [fifthThirteenCost] at h345 h246 h156 h237 h147
    norm_num [Finset.sum_range_succ]
    omega
  · have h138 := hf 1 3 [8] (by decide)
    have h246 := hf 2 4 [6] (by decide)
    have h57 := hf 5 7 [] (by decide)
    simp +decide [fifthThirteenCost] at h138 h246 h57
    norm_num [Finset.sum_range_succ]
    omega

/-- The gain above the strict ramp is at most four, except with eight
active labels where it is at most five. -/
theorem eighth_join_rank {n M l : ℕ} {A : Finset ℕ}
    (hd : 12 ∣ n) (h13 : ¬ 13 ∣ n) (hv : 100000 ≤ n / 12)
    (hl : l = 3 ∨ l = 4 ∨ l = 7 ∨ l = 8)
    (hlo : l * (n / 12) + (n / 12) / 100 ≤ M)
    (hhi : M + (n / 12) / 1000 < (l + 1) * (n / 12))
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A n)
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j ≤ 12 → y ≡ j * (n / 12) [MOD 13] →
      j * (n / 12) ≤ y + (n / 12) / 1000) :
    A.card ≤ finalRampCount 13 l M n + (if l = 8 then 5 else 4) := by
  let v := n / 12
  have he : 12 * v = n := Nat.mul_div_cancel' hd
  have hp : ¬ 13 ∣ 12 * v := by rwa [he]
  have hcop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr
    (show ¬ 13 ∣ v from fun h => hp (dvd_mul_of_dvd_right h _))
  have ht := final_ramp_total (Or.inr rfl) hcop hhi hA (fun y hy j hj => hedge y hy j (by omega))
  change (A.card : ℤ) ≤ finalRampCount 13 l M (12 * v) +
    ∑ i ∈ Finset.range l, fifthThirteenExcess A v M (i + 1) at ht
  rw [he] at ht
  by_contra! h
  have hc := eighth_join_active (v := v) hv (by omega : l ≤ 8) hlo hA hedge (by omega)
  have hgain := eighth_join_gain hl (fifthThirteenExcess A v M) (by
    rintro i j L ⟨hi, him, hj, hjm, hL, hlen, hsum⟩
    by_contra! hcost
    have hc' : ∀ u : ℕ, 1 ≤ u → u ≤ l → L.length < (fifthThirteenClass A v u).card :=
      fun u hu hu' => lt_of_lt_of_le (by omega) (hc u hu hu')
    obtain ⟨B, hB, hs⟩ := eighth_join_select (Y := 0) hp (by omega : l ≤ 12)
      (le_trans (Nat.le_add_right _ _) hlo) hA hedge hi him hj hjm hL hc'
      (by rw [hsum, zero_add]) (by rw [hsum]; omega)
      (by rw [hsum, zero_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    exact ha B (Finset.mem_powerset.mpr hB) (by simpa [he] using hs))
  omega

end Erdos361.Reciprocal
