module

public import Erdos361.Exact.FinalRampRankPair

/-!
# The partition bounds for the last two switches

Fix at most two terms at their first available ranks. The two
remaining terms absorb the deficit within their progressions.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem final_ramp_unique {p v i j : ℕ} (hv : Nat.Coprime p v)
    (hi : i < p) (hj : j < p) (heq : i * v ≡ j * v [MOD p]) : i = j :=
  (Nat.ModEq.cancel_right_of_coprime hv.gcd_eq_one heq).eq_of_lt_of_lt hi hj

private theorem final_ramp_pair_finish {A : Finset ℕ} {p v M i j Y n : ℕ}
    (hp : p = 11 ∨ p = 13) (hv : Nat.Coprime p v) (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l < p → y ≡ l * v [MOD p] → l * v ≤ y + v / 1000)
    (hi : i < p) (hj : j < p) (hiM : i * v + v / 100 ≤ M) (hjM : j * v + v / 100 ≤ M)
    (hci : 0 < (finalRampClass A p v i).card) (hcj : 0 < (finalRampClass A p v j).card)
    (hmod : Y + (i + j) * v ≡ n [MOD p])
    (hlo : (Y : ℤ) + ((i + j) * v : ℕ) +
      p * elevenCost i j [] (finalRampExcess A p v M) ≤ n)
    (hhi : n ≤ Y + (i + j) * v + 2 * (v / 1000)) :
    ∃ B ⊆ A, Y + (∑ b ∈ B, b) = n := by
  obtain ⟨x, a, hx, hX, ha, hxa, he⟩ := final_ramp_rank hp hA (by omega) hci
  obtain ⟨y, b, hy, hZ, hb, hyb, hf⟩ := final_ramp_rank hp hA (by omega) hcj
  obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyA, hymod⟩ := Finset.mem_filter.mp hy
  have hxlo := hedge x hxA i hi hxmod
  have hylo := hedge y hyA j hj hymod
  rw [Nat.add_mul] at hmod hlo hhi
  have hroom : n - Y ≤ M + x ∧ n - Y ≤ M + y := by omega
  have hlow : Y + a + b + p * (if i = j then 1 else 0) ≤ n := by
    unfold elevenCost at hlo
    split_ifs at * <;> rcases hp with rfl | rfl <;> omega
  have hres : n - Y ≡ x + y [MOD p] := by
    apply Nat.ModEq.add_left_cancel' Y
    rw [Nat.add_sub_of_le (by omega : Y ≤ n)]
    exact hmod.symm.trans ((hxmod.add hymod).symm.add_left Y)
  have hd (u : ℕ) (hu : u ∈ finalRampClass A p v i) (hz : u ∈ finalRampClass A p v j) :
      0 < (if i = j then 1 else 0 : ℕ) := by
    have heq := (Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hz).2
    simp [final_ramp_unique hv hi hj heq]
  obtain ⟨u, hu, z, hz, hne, hs⟩ :=
    final_ramp_pair hp hx hy hX hZ ha hb hres (by omega) hroom hd
  have huA := (Finset.mem_filter.mp hu).1
  have hzA := (Finset.mem_filter.mp hz).1
  refine ⟨{u, z}, Finset.insert_subset huA (Finset.singleton_subset_iff.mpr hzA), ?_⟩
  rw [Finset.sum_pair hne]
  omega

private theorem final_ramp_erase {A : Finset ℕ} {p v M l x : ℕ} (hv : Nat.Coprime p v)
    (hl : l < p) (hx : x ∈ finalRampClass A p v l) :
    (∀ u : ℕ, u < p → (finalRampClass A p v u).card ≤ (finalRampClass (A.erase x) p v u).card + 1) ∧
    (∀ u : ℕ, u < p → finalRampExcess (A.erase x) p v M u =
      finalRampExcess A p v M u - if u = l then 1 else 0) := by
  have herase (u : ℕ) : finalRampClass (A.erase x) p v u = (finalRampClass A p v u).erase x := by
    simp [finalRampClass, Finset.filter_erase]
  constructor
  · intro u _
    rw [herase]
    have := Finset.pred_card_le_card_erase (s := finalRampClass A p v u) (a := x)
    omega
  · intro u hu
    unfold finalRampExcess
    rw [herase]
    by_cases he : u = l
    · subst u
      rw [ite_eq_left rfl, Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    · have hnot : x ∉ finalRampClass A p v u := fun h =>
        he (final_ramp_unique hv hu hl
          ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp hx).2))
      rw [ite_eq_right he, Finset.erase_eq_of_notMem hnot, sub_zero]

private theorem final_ramp_cost_congr {p i j : ℕ} {L : List ℕ} {f g : ℕ → ℤ}
    (hi : i < p) (hj : j < p) (hL : ∀ u ∈ L, u < p) (h : ∀ u : ℕ, u < p → f u = g u) :
    elevenCost i j L f = elevenCost i j L g := by
  induction L generalizing f g with
  | nil => simp only [elevenCost, h i hi, h j hj]
  | cons l L ih =>
    rw [elevenCost, elevenCost, h l (hL l (List.mem_cons_self ..))]
    exact congrArg _ (ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
      (fun u hu => by simp only [h u hu]))

private theorem final_ramp_select {A : Finset ℕ} {p v M m n i j Y : ℕ} {L : List ℕ}
    (hp : p = 11 ∨ p = 13) (hv : Nat.Coprime p v) (hm : m < p)
    (hM : m * v + v / 100 ≤ M) (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l < p → y ≡ l * v [MOD p] → l * v ≤ y + v / 1000)
    (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (hL : ∀ u ∈ L, 1 ≤ u ∧ u ≤ m)
    (hc : ∀ u : ℕ, 1 ≤ u → u ≤ m → L.length < (finalRampClass A p v u).card)
    (hmod : Y + (L.sum + i + j) * v ≡ n [MOD p])
    (hlo : (Y : ℤ) + ((L.sum + i + j) * v : ℕ) +
      p * elevenCost i j L (finalRampExcess A p v M) ≤ n)
    (hhi : n + L.length * (v / 1000) ≤ Y + (L.sum + i + j) * v + 2 * (v / 1000)) :
    ∃ B ⊆ A, Y + (∑ b ∈ B, b) = n := by
  have hbound (u : ℕ) (hu : u ≤ m) : u * v + v / 100 ≤ M :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _).trans hM
  induction L generalizing A Y with
  | nil =>
    simp only [List.sum_nil, List.length_nil, zero_add, zero_mul, add_zero] at hmod hlo hhi
    exact final_ramp_pair_finish hp hv hA hedge (him.trans_lt hm) (hjm.trans_lt hm)
      (hbound i him) (hbound j hjm) (hc i hi him) (hc j hj hjm) hmod hlo hhi
  | cons l L ih =>
    obtain ⟨hl, hlm⟩ := hL l (List.mem_cons_self ..)
    have hc' := Nat.zero_lt_of_lt (hc l hl hlm)
    have hlM := hbound l hlm
    obtain ⟨x, a, hx, _, _, hxa, ha⟩ := final_ramp_rank hp hA (by omega) hc'
    obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
    have hxlo := hedge x hxA l (hlm.trans_lt hm) hxmod
    obtain ⟨herase, hcost⟩ := final_ramp_erase (M := M) hv (hlm.trans_lt hm) hx
    have ht (u : ℕ) (hu : u ∈ L) := hL u (List.mem_cons_of_mem _ hu)
    have hsplit : ((l :: L).sum + i + j) * v = l * v + (L.sum + i + j) * v := by
      simp only [List.sum_cons, Nat.add_mul, Nat.add_assoc]
    rw [hsplit, Nat.cast_add, elevenCost] at hlo
    rw [hsplit, List.length_cons, Nat.succ_mul L.length] at hhi
    rw [hsplit, ← Nat.add_assoc] at hmod
    have hc' : ∀ u : ℕ, 1 ≤ u → u ≤ m → L.length < (finalRampClass (A.erase x) p v u).card := by
      intro u hu hu'
      have h := hc u hu hu'
      rw [List.length_cons] at h
      have := herase u (by omega)
      omega
    have hlo' : ((Y + x : ℕ) : ℤ) + ((L.sum + i + j) * v : ℕ) +
        p * elevenCost i j L (finalRampExcess (A.erase x) p v M) ≤ n := by
      rw [final_ramp_cost_congr (by omega) (by omega) (fun u hu => (ht u hu).2.trans_lt hm) hcost]
      rcases hp with rfl | rfl <;> omega
    have hmod' : Y + x + (L.sum + i + j) * v ≡ n [MOD p] :=
      ((hxmod.add_left Y).add_right _).trans hmod
    obtain ⟨B, hB, hs⟩ := ih ((Finset.erase_subset _ _).trans hA)
      (fun y hy => hedge y ((Finset.mem_erase.mp hy).2)) ht hc' hmod' hlo' (by omega)
    refine ⟨insert x B, Finset.insert_subset hxA (hB.trans (Finset.erase_subset _ _)), ?_⟩
    rw [Finset.sum_insert (fun h => Finset.notMem_erase x A (hB h)), ← Nat.add_assoc]
    exact hs

/-- The switches need only partitions of length at most four. -/
def FinalRampFeasible (r m : ℕ) (e : ℕ → ℤ) : Prop :=
  ∀ (i j : ℕ) (L : List ℕ), 1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ m ∧
    (∀ u ∈ L, 1 ≤ u ∧ u ≤ m) ∧ L.length ≤ 2 ∧ L.sum + i + j = r →
      0 < elevenCost i j L e

theorem final_ramp_feasible {A : Finset ℕ} {p v M m r : ℕ}
    (hp : p = 11 ∨ p = 13) (hv : Nat.Coprime p v) (hm : m < p)
    (hM : m * v + v / 100 ≤ M) (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A (r * v))
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l < p → y ≡ l * v [MOD p] → l * v ≤ y + v / 1000)
    (hc : ∀ u : ℕ, 1 ≤ u → u ≤ m → 3 ≤ (finalRampClass A p v u).card) :
    FinalRampFeasible r m (finalRampExcess A p v M) := by
  rintro i j L ⟨hi, him, hj, hjm, hL, hlen, hsum⟩
  by_contra! hcost
  have hc' : ∀ u : ℕ, 1 ≤ u → u ≤ m → L.length < (finalRampClass A p v u).card :=
    fun u hu hu' => lt_of_lt_of_le (by omega) (hc u hu hu')
  obtain ⟨B, hB, hs⟩ := final_ramp_select (Y := 0) hp hv hm hM hA hedge hi him hj hjm hL hc'
    (n := r * v) (by rw [hsum, zero_add]) (by rw [hsum]; rcases hp with rfl | rfl <;> omega)
    (by rw [hsum, zero_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)
  exact ha B (Finset.mem_powerset.mpr hB) (by simpa using hs)

end Erdos361.Reciprocal
