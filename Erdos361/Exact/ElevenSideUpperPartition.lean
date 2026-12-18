module

public import Erdos361.Exact.ElevenRampCost
import all Erdos361.Exact.ElevenRampPartition
import Erdos361.Exact.ElevenRampRank
import Erdos361.Exact.ElevenRampPair
import Erdos361.Exact.ElevenRampEdge

/-!
# Partitions of ten away from the transition cutoffs

The cutoff leaves room above every active label. Thus both free
terms may use the largest label, and no list of at most eight
reserved terms can exhaust a class.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Each partition has positive cost, including those with a free
term in the last active class. -/
def ElevenSideFeasible (m : ℕ) (e : ℕ → ℤ) : Prop :=
  ∀ (i j : ℕ) (L : List ℕ), 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
    (∀ u ∈ L, 1 ≤ u ∧ u ≤ m) → L.length ≤ 8 → L.sum + i + j = 10 →
    0 < elevenCost i j L e

private theorem eleven_side_pair_finish {A : Finset ℕ} {v M m D i j Y : ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hm : m ≤ 10) (hM : m * v + 10 * D ≤ M)
    (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 10 → y ≡ l * v [MOD 11] → l * v ≤ y + D)
    (hi : i ≤ m) (hj : j ≤ m) (hci : 0 < (elevenClass A v i).card)
    (hcj : 0 < (elevenClass A v j).card)
    (hmod : Y + (i + j) * v ≡ 10 * v [MOD 11])
    (hlo : (Y : ℤ) + ((i + j) * v : ℕ) +
      11 * elevenCost i j [] (elevenExcess A v M) ≤ (10 * v : ℕ))
    (hhi : 10 * v ≤ Y + (i + j) * v + 8 * D) :
    ∃ B ⊆ A, Y + (∑ b ∈ B, b) = 10 * v := by
  have h₁ := Nat.mul_le_mul_right v hi
  have h₂ := Nat.mul_le_mul_right v hj
  obtain ⟨x, a, hx, hX, ha, hxa, he⟩ := eleven_rank hA (by omega) hci
  obtain ⟨y, b, hy, hZ, hb, hyb, hf⟩ := eleven_rank hA (by omega) hcj
  obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyA, hymod⟩ := Finset.mem_filter.mp hy
  have hxlo := hedge x hxA i (by omega) hxmod
  have hylo := hedge y hyA j (by omega) hymod
  have hroom : 10 * v - Y ≤ M + x ∧ 10 * v - Y ≤ M + y := by
    rw [Nat.add_mul] at hhi
    omega
  rw [Nat.add_mul] at hmod hlo
  have hlow : Y + a + b ≤ 10 * v := by
    unfold elevenCost at hlo
    split at hlo <;> omega
  have hres : 10 * v - Y ≡ x + y [MOD 11] := by
    apply Nat.ModEq.add_left_cancel' Y
    rw [Nat.add_sub_of_le (by omega : Y ≤ 10 * v)]
    exact hmod.symm.trans ((hxmod.add hymod).symm.add_left Y)
  have hfinish (u z : ℕ) (hu : u ∈ A) (hz : z ∈ A) (hne : u ≠ z)
      (hs : u + z = 10 * v - Y) : ∃ B ⊆ A, Y + (∑ b ∈ B, b) = 10 * v := by
    refine ⟨{u, z}, Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hz), ?_⟩
    rw [Finset.sum_pair hne]
    omega
  by_cases hij : i = j
  · subst j
    have hd : 2 * a + 11 ≤ 10 * v - Y := by
      simp only [elevenCost, ite_true] at hlo
      omega
    have hh : 10 * v - Y ≡ 2 * x [MOD 11] := by
      rw [two_mul]
      apply Nat.ModEq.add_left_cancel' Y
      rw [Nat.add_sub_of_le (by omega : Y ≤ 10 * v)]
      exact hmod.symm.trans ((hxmod.add hxmod).symm.add_left Y)
    obtain ⟨u, hu, z, hz, hne, hs⟩ := eleven_double hx hX ha hh hd hroom.1
    exact hfinish u z (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hz).1 hne hs
  · obtain ⟨u, hu, z, hz, hs⟩ := eleven_pair hx hy hX hZ ha hb hres (by omega) hroom
    obtain ⟨huA, hum⟩ := Finset.mem_filter.mp hu
    obtain ⟨hzA, hzm⟩ := Finset.mem_filter.mp hz
    refine hfinish u z huA hzA ?_ hs
    rintro rfl
    exact hij (eleven_unique h11 (by omega) (by omega) (hum.symm.trans hzm))

private theorem eleven_side_select {A : Finset ℕ} {v M m D i j Y : ℕ} {L : List ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hm : m ≤ 10) (hM : m * v + 10 * D ≤ M)
    (hA : A ⊆ Finset.Icc 1 M)
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 10 → y ≡ l * v [MOD 11] → l * v ≤ y + D)
    (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (hL : ∀ u ∈ L, 1 ≤ u ∧ u ≤ m)
    (hc : ∀ u : ℕ, 1 ≤ u → u ≤ m → L.length < (elevenClass A v u).card)
    (hmod : Y + (L.sum + i + j) * v ≡ 10 * v [MOD 11])
    (hlo : (Y : ℤ) + ((L.sum + i + j) * v : ℕ) +
      11 * elevenCost i j L (elevenExcess A v M) ≤ (10 * v : ℕ))
    (hhi : 10 * v + L.length * D ≤ Y + (L.sum + i + j) * v + 8 * D) :
    ∃ B ⊆ A, Y + (∑ b ∈ B, b) = 10 * v := by
  induction L generalizing A Y with
  | nil =>
    simp only [List.sum_nil, List.length_nil, zero_add, zero_mul, add_zero] at hmod hlo hhi
    exact eleven_side_pair_finish h11 hm hM hA hedge him hjm
      (hc i hi him) (hc j hj hjm) hmod hlo hhi
  | cons l L ih =>
    obtain ⟨hl, hlm⟩ := hL l (List.mem_cons_self ..)
    have hc' := Nat.zero_lt_of_lt (hc l hl hlm)
    have hlM : l * v ≤ M := by have := Nat.mul_le_mul_right v hlm; omega
    obtain ⟨x, a, hx, _, _, hxa, ha⟩ := eleven_rank hA hlM hc'
    obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
    have hxlo := hedge x hxA l (hlm.trans hm) hxmod
    obtain ⟨herase, hcost⟩ := eleven_erase (M := M) h11 (hlm.trans hm) hx
    have ht (u : ℕ) (hu : u ∈ L) := hL u (List.mem_cons_of_mem _ hu)
    have hsplit : ((l :: L).sum + i + j) * v = l * v + (L.sum + i + j) * v := by
      simp only [List.sum_cons, Nat.add_mul, Nat.add_assoc]
    rw [hsplit, Nat.cast_add, elevenCost] at hlo
    rw [hsplit, List.length_cons, Nat.succ_mul L.length] at hhi
    rw [hsplit, ← Nat.add_assoc] at hmod
    have hc' : ∀ u : ℕ, 1 ≤ u → u ≤ m → L.length < (elevenClass (A.erase x) v u).card := by
      intro u hu hu'
      have h := hc u hu hu'
      rw [List.length_cons] at h
      have := herase u (by omega)
      omega
    have hlo' : ((Y + x : ℕ) : ℤ) + ((L.sum + i + j) * v : ℕ) +
        11 * elevenCost i j L (elevenExcess (A.erase x) v M) ≤ (10 * v : ℕ) := by
      rw [eleven_cost_congr (by omega) (by omega) (fun u hu => (ht u hu).2.trans hm) hcost]
      omega
    have hmod' : Y + x + (L.sum + i + j) * v ≡ 10 * v [MOD 11] :=
      ((hxmod.add_left Y).add_right _).trans hmod
    obtain ⟨B, hB, hs⟩ := ih ((Finset.erase_subset _ _).trans hA)
      (fun y hy => hedge y ((Finset.mem_erase.mp hy).2)) ht hc' hmod' hlo' (by omega)
    refine ⟨insert x B, Finset.insert_subset hxA (hB.trans (Finset.erase_subset _ _)), ?_⟩
    rw [Finset.sum_insert (fun h => Finset.notMem_erase x A (hB h)), ← Nat.add_assoc]
    exact hs

/-- Every partition with two active parts gives an inequality on the
class sizes. -/
theorem eleven_side_feasible {A : Finset ℕ} {v M m D : ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hm : m ≤ 10) (hM : m * v + 10 * D ≤ M)
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A (10 * v))
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 10 → y ≡ l * v [MOD 11] → l * v ≤ y + D)
    (hc : ∀ u : ℕ, 1 ≤ u → u ≤ m → 10 ≤ (elevenClass A v u).card) :
    ElevenSideFeasible m (elevenExcess A v M) := by
  intro i j L hi him hj hjm hL hlen hsum
  by_contra! hcost
  have hc' : ∀ u : ℕ, 1 ≤ u → u ≤ m → L.length < (elevenClass A v u).card :=
    fun u hu hu' => lt_of_lt_of_le (by omega) (hc u hu hu')
  obtain ⟨B, hB, hs⟩ := eleven_side_select (Y := 0) h11 hm hM hA hedge hi him hj hjm hL hc'
    (by rw [hsum, zero_add]) (by rw [hsum]; omega)
    (by rw [hsum, zero_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)
  exact ha B (Finset.mem_powerset.mpr hB) (by simpa using hs)

end Erdos361.Reciprocal
