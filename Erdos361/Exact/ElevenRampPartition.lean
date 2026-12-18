module

public import Erdos361.Exact.ElevenRampCost
import Erdos361.Exact.ElevenRampRank
import Erdos361.Exact.ElevenRampPair
import Erdos361.Exact.ElevenRampEdge
import Mathlib.Tactic.Linarith

/-!
# Partitions of ten with two free terms

Fix the least available term in each prescribed class, leaving two
active classes for the final adjustment. The terminal segment bounds
track the cost of the remaining selection at every step.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem eleven_pair_finish {A : Finset ℕ} {v m i j Y : ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hm : m ≤ 10) (hA : A ⊆ Finset.Icc 1 (m * v))
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 10 → y ≡ l * v [MOD 11] → l * v ≤ y + v / 1000)
    (hi : i < m) (hj : j < m) (hci : 0 < (elevenClass A v i).card)
    (hcj : 0 < (elevenClass A v j).card)
    (hmod : Y + (i + j) * v ≡ 10 * v [MOD 11])
    (hlo : (Y : ℤ) + ((i + j) * v : ℕ) +
      11 * elevenCost i j [] (elevenExcess A v (m * v)) ≤ (10 * v : ℕ))
    (hhi : 10 * v ≤ Y + (i + j) * v + 8 * (v / 1000)) :
    ∃ B ⊆ A, Y + (∑ b ∈ B, b) = 10 * v := by
  obtain ⟨x, a, hx, hX, ha, hxa, he⟩ :=
    eleven_rank hA (Nat.mul_le_mul_right v hi.le) hci
  obtain ⟨y, b, hy, hZ, hb, hyb, hf⟩ :=
    eleven_rank hA (Nat.mul_le_mul_right v hj.le) hcj
  obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyA, hymod⟩ := Finset.mem_filter.mp hy
  have hxlo := hedge x hxA i (by omega) hxmod
  have hylo := hedge y hyA j (by omega) hymod
  have hroom : 10 * v - Y ≤ m * v + x ∧ 10 * v - Y ≤ m * v + y := by
    have h₁ := Nat.mul_le_mul_right v (show i + 1 ≤ m from hi)
    have h₂ := Nat.mul_le_mul_right v (show j + 1 ≤ m from hj)
    rw [Nat.succ_mul] at h₁ h₂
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

private theorem eleven_erase {A : Finset ℕ} {v M l x : ℕ} (h11 : ¬ 11 ∣ 10 * v)
    (hl : l ≤ 10) (hx : x ∈ elevenClass A v l) :
    (∀ u : ℕ, u ≤ 10 → (elevenClass A v u).card ≤ (elevenClass (A.erase x) v u).card + 1) ∧
    (∀ u : ℕ, u ≤ 10 → elevenExcess (A.erase x) v M u =
      elevenExcess A v M u - if u = l then 1 else 0) := by
  have herase (u : ℕ) : elevenClass (A.erase x) v u = (elevenClass A v u).erase x := by
    simp [elevenClass, Finset.filter_erase]
  constructor
  · intro u _
    rw [herase]
    have := Finset.pred_card_le_card_erase (s := elevenClass A v u) (a := x)
    omega
  · intro u hu
    unfold elevenExcess
    rw [herase]
    by_cases he : u = l
    · subst u
      rw [ite_eq_left rfl, Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    · have hnot : x ∉ elevenClass A v u := fun h =>
        he (eleven_unique h11 hu hl ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp hx).2))
      rw [ite_eq_right he, Finset.erase_eq_of_notMem hnot, sub_zero]

private theorem eleven_cost_congr {i j : ℕ} {L : List ℕ} {f g : ℕ → ℤ}
    (hi : i ≤ 10) (hj : j ≤ 10) (hL : ∀ u ∈ L, u ≤ 10) (h : ∀ u : ℕ, u ≤ 10 → f u = g u) :
    elevenCost i j L f = elevenCost i j L g := by
  induction L generalizing f g with
  | nil => simp only [elevenCost, h i hi, h j hj]
  | cons l L ih =>
    rw [elevenCost, elevenCost, h l (hL l (List.mem_cons_self ..))]
    exact congrArg _ (ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
      (fun u hu => by simp only [h u hu]))

private theorem eleven_select {A : Finset ℕ} {v m i j Y : ℕ} {L : List ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hm : m ≤ 10) (hA : A ⊆ Finset.Icc 1 (m * v))
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 10 → y ≡ l * v [MOD 11] → l * v ≤ y + v / 1000)
    (hi : 1 ≤ i) (him : i < m) (hj : 1 ≤ j) (hjm : j < m)
    (hL : ∀ u ∈ L, 1 ≤ u ∧ u ≤ m)
    (hc : ∀ u : ℕ, 1 ≤ u → u < m → L.length < (elevenClass A v u).card)
    (hcm : L.count m ≤ (elevenClass A v m).card)
    (hmod : Y + (L.sum + i + j) * v ≡ 10 * v [MOD 11])
    (hlo : (Y : ℤ) + ((L.sum + i + j) * v : ℕ) +
      11 * elevenCost i j L (elevenExcess A v (m * v)) ≤ (10 * v : ℕ))
    (hhi : 10 * v + L.length * (v / 1000) ≤ Y + (L.sum + i + j) * v + 8 * (v / 1000)) :
    ∃ B ⊆ A, Y + (∑ b ∈ B, b) = 10 * v := by
  induction L generalizing A Y with
  | nil =>
    simp only [List.sum_nil, List.length_nil, zero_add, zero_mul, add_zero] at hmod hlo hhi
    exact eleven_pair_finish h11 hm hA hedge him hjm (hc i hi him) (hc j hj hjm) hmod hlo hhi
  | cons l L ih =>
    obtain ⟨hl, hlm⟩ := hL l (List.mem_cons_self ..)
    have hc' : 0 < (elevenClass A v l).card := by
      rcases hlm.eq_or_lt with rfl | hlt
      · simp only [List.count_cons_self] at hcm
        omega
      · exact Nat.zero_lt_of_lt (hc l hl hlt)
    obtain ⟨x, a, hx, _, _, hxa, ha⟩ := eleven_rank hA (Nat.mul_le_mul_right _ hlm) hc'
    obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
    have hxlo := hedge x hxA l (hlm.trans hm) hxmod
    obtain ⟨herase, hcost⟩ := eleven_erase (M := m * v) h11 (hlm.trans hm) hx
    have ht (u : ℕ) (hu : u ∈ L) := hL u (List.mem_cons_of_mem _ hu)
    have hcm' : L.count m ≤ (elevenClass (A.erase x) v m).card := by
      have h := hcost m hm
      unfold elevenExcess at h
      by_cases he : m = l
      · subst l
        simp only [List.count_cons_self] at hcm
        rw [ite_eq_left rfl] at h
        omega
      · rw [List.count_cons_of_ne (Ne.symm he)] at hcm
        rw [ite_eq_right he] at h
        omega
    have hsplit : ((l :: L).sum + i + j) * v = l * v + (L.sum + i + j) * v := by
      simp only [List.sum_cons, Nat.add_mul, Nat.add_assoc]
    rw [hsplit, Nat.cast_add, elevenCost] at hlo
    rw [hsplit, List.length_cons, Nat.succ_mul L.length] at hhi
    rw [hsplit, ← Nat.add_assoc] at hmod
    have hc' : ∀ u : ℕ, 1 ≤ u → u < m → L.length < (elevenClass (A.erase x) v u).card := by
      intro u hu hu'
      have h := hc u hu hu'
      rw [List.length_cons] at h
      have := herase u (by omega)
      omega
    have hlo' : ((Y + x : ℕ) : ℤ) + ((L.sum + i + j) * v : ℕ) +
        11 * elevenCost i j L (elevenExcess (A.erase x) v (m * v)) ≤ (10 * v : ℕ) := by
      rw [eleven_cost_congr (by omega) (by omega) (fun u hu => (ht u hu).2.trans hm) hcost]
      omega
    have hmod' : Y + x + (L.sum + i + j) * v ≡ 10 * v [MOD 11] :=
      ((hxmod.add_left Y).add_right _).trans hmod
    obtain ⟨B, hB, hs⟩ := ih ((Finset.erase_subset _ _).trans hA)
      (fun y hy => hedge y ((Finset.mem_erase.mp hy).2)) ht hc' hcm' hmod' hlo' (by omega)
    refine ⟨insert x B, Finset.insert_subset hxA (hB.trans (Finset.erase_subset _ _)), ?_⟩
    rw [Finset.sum_insert (fun h => Finset.notMem_erase x A (hB h)), ← Nat.add_assoc]
    exact hs

/-- Every partition with two active parts gives an inequality on the
class sizes. -/
theorem eleven_feasible {A : Finset ℕ} {v m : ℕ} (h11 : ¬ 11 ∣ 10 * v) (hm : m ≤ 10)
    (hA : A ⊆ Finset.Icc 1 (m * v)) (ha : Avoids A (10 * v))
    (hedge : ∀ y ∈ A, ∀ l : ℕ, l ≤ 10 → y ≡ l * v [MOD 11] → l * v ≤ y + v / 1000)
    (hc : ∀ u : ℕ, 1 ≤ u → u < m → 10 ≤ (elevenClass A v u).card) :
    ElevenFeasible m (elevenExcess A v (m * v)) := by
  intro i j L hi him hj hjm hL hlen hsum hcm
  by_contra! hcost
  have hc' : ∀ u : ℕ, 1 ≤ u → u < m → L.length < (elevenClass A v u).card :=
    fun u hu hu' => lt_of_lt_of_le (by omega) (hc u hu hu')
  unfold elevenExcess at hcm
  have hbound : L.count m ≤ (elevenClass A v m).card := by omega
  obtain ⟨B, hB, hs⟩ := eleven_select (Y := 0) h11 hm hA hedge hi him hj hjm hL hc' hbound
    (by rw [hsum, zero_add]) (by rw [hsum]; omega)
    (by rw [hsum, zero_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)
  exact ha B (Finset.mem_powerset.mpr hB) (by simpa using hs)

end Erdos361.Reciprocal
