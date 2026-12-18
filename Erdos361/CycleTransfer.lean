module

public import Erdos361.CycleEdgeFibers
public import Erdos361.CycleLift
public import Erdos361.CycleRemovalStatement
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From layered cycle removal to arithmetic removal

Encode the allowed labels as differences of consecutive vertices. Translating all
vertices together gives one lift per group element for each zero-sum tuple.
-/

@[expose] public section

namespace Erdos361

variable {k : ℕ} [NeZero k] {G : Type*} [AddCommGroup G] [Fintype G]

/-- The directed edges of one Cayley layer are determined by their difference. -/
noncomputable def cayleyLayer (A : Finset G) : Finset (G × G) := by
  classical
  exact Finset.univ.filter (fun e => e.2 - e.1 ∈ A)

@[simp] theorem mem_cayleyLayer (A : Finset G) (u v : G) :
    (u, v) ∈ cayleyLayer A ↔ v - u ∈ A := by
  classical
  simp [cayleyLayer]

/-- Arithmetic solutions with repeated entries allowed. -/
noncomputable def zeroSumTuples (A : Fin k → Finset G) : Finset (Fin k → G) := by
  classical
  exact Finset.univ.filter (fun x => (∑ i, x i) = 0 ∧ ∀ i, x i ∈ A i)

/-- Each allowed zero-sum tuple lifts to precisely `|G|` layered cycles. -/
theorem card_layeredCycles_cayleyLayer (A : Fin k → Finset G) :
    (layeredCycles (fun i => cayleyLayer (A i))).card = Fintype.card G * (zeroSumTuples A).card := by
  classical
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, cycleLabels, layeredCycles, zeroSumTuples]
    using card_cycleLabel_lifts (fun x : Fin k → G => ∀ i, x i ∈ A i)

/-- A graph deletion budget of `ε/k` in each layer yields an arithmetic
budget of `ε` per set. The count threshold is the same for both problems. -/
theorem arithmetic_removal_of_layered_cycle_removal {δ ε : ℝ}
    (hgraph : LayeredCycleRemovalAt k G δ (ε / k))
    (A : Fin k → Finset G)
    (hcount : ((zeroSumTuples A).card : ℝ) < δ * (Fintype.card G : ℝ) ^ (k - 1)) :
    ∃ D : Fin k → Finset G, (∀ i, ((D i).card : ℝ) ≤ ε * Fintype.card G) ∧
      ∀ x : Fin k → G, (∀ i, x i ∈ A i ∧ x i ∉ D i) → (∑ i, x i) ≠ 0 := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hcycles : ((layeredCycles (fun i => cayleyLayer (A i))).card : ℝ) < δ * (Fintype.card G : ℝ) ^ k := by
    rw [card_layeredCycles_cayleyLayer, Nat.cast_mul]
    calc
      _ < (Fintype.card G : ℝ) * (δ * (Fintype.card G : ℝ) ^ (k - 1)) :=
        mul_lt_mul_of_pos_left hcount hn
      _ = δ * ((Fintype.card G : ℝ) ^ (k - 1) * Fintype.card G) := by ring
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hk]
  obtain ⟨E, hsize, hblock⟩ := hgraph _ hcycles
  refine ⟨fun i => heavyLabels k (E i), ?_, ?_⟩
  · intro i
    apply le_of_mul_le_mul_right _ hn
    calc
      _ ≤ (k : ℝ) * (E i).card := by exact_mod_cast card_heavyLabels_mul_le k (E i)
      _ ≤ (k : ℝ) * ((ε / k) * (Fintype.card G : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsize i) hk'.le
      _ = _ := by field_simp
  · intro x hx hzero
    let v := cycleVertices 0 x
    have hstep (i : Fin k) : v (i + 1) = x i + v i :=
      sub_eq_iff_eq_add.mp (congrFun (cycleLabels_cycleVertices 0 x hzero) i)
    obtain ⟨t, ht⟩ := exists_clean_translate E v x (fun i => (hx i).2)
    let w (i : Fin k) := v i + t
    have hwstep (i : Fin k) : w (i + 1) = w i + x i := by
      change v (i + 1) + t = v i + t + x i
      rw [hstep]
      abel
    have hw : w ∈ layeredCycles (fun i => cayleyLayer (A i)) := by
      apply (mem_layeredCycles _ _).mpr
      intro i
      simp [hwstep i, (hx i).1]
    obtain ⟨i, hi⟩ := hblock w hw
    rw [hwstep i] at hi
    exact ht i hi

/-- A common positive threshold works for every `3 ≤ k ≤ K` and every positive
modulus. It is the minimum of the finitely many graph removal thresholds at
per-layer tolerance `ε/k`, with 1 added for the empty arity range. -/
theorem uniform_arithmetic_removal_of_layered_cycle_removal (K : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hgraph : ∀ (j : ℕ) [NeZero j], 3 ≤ j → j ≤ K → ∀ η : ℝ, 0 < η →
      ∃ δ > 0, ∀ (n : ℕ) [NeZero n], LayeredCycleRemovalAt j (ZMod n) δ η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ j, 3 ≤ j → j ≤ K → ∀ (n : ℕ) [NeZero n]
      (A : Fin j → Finset (ZMod n)),
      ((zeroSumTuples A).card : ℝ) < γ * (n : ℝ) ^ (j - 1) →
      ∃ D : Fin j → Finset (ZMod n), (∀ i, ((D i).card : ℝ) ≤ ε * n) ∧
        ∀ x : Fin j → ZMod n, (∀ i, x i ∈ A i ∧ x i ∉ D i) → (∑ i, x i) ≠ 0 := by
  classical
  let J := ↥(Finset.Icc 3 K)
  have fixed (j : J) : ∃ δ > 0, ∀ (n : ℕ) [NeZero n] (A : Fin j.val → Finset (ZMod n)),
      ((zeroSumTuples A).card : ℝ) < δ * (n : ℝ) ^ (j.val - 1) →
      ∃ D : Fin j.val → Finset (ZMod n), (∀ i, ((D i).card : ℝ) ≤ ε * n) ∧
        ∀ x : Fin j.val → ZMod n, (∀ i, x i ∈ A i ∧ x i ∉ D i) → (∑ i, x i) ≠ 0 := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp j.property
    have hj : 0 < j.val := by omega
    let _ : NeZero j.val := ⟨hj.ne'⟩
    obtain ⟨δ, hδ, hrem⟩ := hgraph j.val hlo hhi (ε / j.val) (div_pos hε (by exact_mod_cast hj))
    refine ⟨δ, hδ, ?_⟩
    intro n _ A hsmall
    simpa using arithmetic_removal_of_layered_cycle_removal (hrem n) A (by simpa using hsmall)
  choose δ hpos hrem using fixed
  let thresholds := insert 1 (Finset.univ.image δ)
  have hne : thresholds.Nonempty := Finset.insert_nonempty ..
  refine ⟨thresholds.min' hne, ?_, ?_⟩
  · obtain hone | himg := Finset.mem_insert.mp (thresholds.min'_mem hne)
    · rw [hone]; exact zero_lt_one
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
      exact hj ▸ hpos j
  · intro j hj hK n _ A hsmall
    let i : J := ⟨j, Finset.mem_Icc.mpr ⟨hj, hK⟩⟩
    have hmem : δ i ∈ thresholds := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    apply hrem i n A
    exact hsmall.trans_le (mul_le_mul_of_nonneg_right (thresholds.min'_le _ hmem)
      (pow_nonneg (Nat.cast_nonneg n) _))

end Erdos361
