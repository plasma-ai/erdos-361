module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row0.HallWidth
import Mathlib.Tactic.Linarith

/-! # Converting label widths into a fixed-order Hall bound -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- A pair of labels whose sum is absent from the prefix uses at most the cutoff width.
When both masses are positive their first representatives would add to an occupied label
if their sum were within the cutoff. -/
theorem label_pair_width_of_missing {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s a : ℝ} {e : ℕ} (he : 0 < e) {μ lam : ZMod e → ℝ} {i j : ZMod e}
    (hP : StandingProfile l S P a) (hs : 0 ≤ s) (ha : 0 ≤ a) (hl : LabelProfile l S s e μ lam)
    (hmiss : ∀ᶠ n : ℕ in l, ∀ z : ℕ, z ≤ ⌊s * n⌋₊ → z ∈ S n → (z : ZMod e) ≠ i + j) :
    μ i + μ j ≤ s := by
  have hi₀ := labelMass_nonneg hl i
  have hj₀ := labelMass_nonneg hl j
  have hiw := labelMass_le_width he hP hs hl i
  have hjw := labelMass_le_width he hP hs hl j
  have hws : max 0 (s - a) ≤ s := max_le hs (by linarith)
  by_cases hi : 0 < μ i
  · by_cases hj : 0 < μ j
    · obtain ⟨ni, hni, hli⟩ := hl.least i hi
      obtain ⟨nj, hnj, hlj⟩ := hl.least j hj
      have hsep : s ≤ lam i + lam j := by
        apply le_of_tendsto_of_tendsto tendsto_const_nhds (hli.add hlj)
        filter_upwards [hni, hnj, hmiss, hP.le_atTop (eventually_gt_atTop 0)]
          with n hni hnj hmn hn
        obtain ⟨_, _, hiS, hir⟩ := mem_labelMembers.mp hni.1
        obtain ⟨_, _, hjS, hjr⟩ := mem_labelMembers.mp hnj.1
        have hcut : ⌊s * n⌋₊ < ni n + nj n := by
          by_contra! hcut
          exact hmn _ hcut ((S n).add_mem hiS hjS) (by rw [Nat.cast_add, hir, hjr])
        have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
        rw [← add_div, le_div_iff₀ hn', ← Nat.cast_add]
        exact ((Nat.floor_lt (mul_nonneg hs hn'.le)).mp hcut).le
      have hpi := (labelPacking he hP hs hl hi).1
      have hpj := (labelPacking he hP hs hl hj).1
      linarith
    · linarith
  · linarith

/-- The Hall width applies to an eventually fixed cyclic support on the central scale. -/
theorem fixed_order_hall_width {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} {e d : ℕ} [NeZero e] {C : Finset (ZMod e)} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile l S P a) (ha : 0 ≤ a) (hsa : 2 * a ≤ s)
    (hl : LabelProfile l S s e μ lam)
    (hC : ∀ᶠ n : ℕ in l, ∀ z : ℕ, z ≤ ⌊s * n⌋₊ → z ∈ S n → (z : ZMod e) ∈ C)
    (hcap : ∀ X Y : Finset (ZMod e), X ⊆ C → Y ⊆ C → X + Y ⊆ C →
      X.card + Y.card ≤ C.card + d) :
    2 * (e * P s) ≤ C.card * s + d * (s - 2 * a) := by
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have hs : 0 ≤ s := by linarith
  have hwidth (i : ZMod e) : μ i ≤ s - a := by
    have h := labelMass_le_width he hP hs hl i
    rwa [max_eq_right (by linarith)] at h
  have hedge (i j : ZMod e) (hij : i + j ∉ C) : μ i + μ j ≤ s :=
    label_pair_width_of_missing he hP hs ha hl
      (hC.mono fun n hn z ht hz heq => hij (heq ▸ hn z ht hz))
  have hsum := sum_labelMass hP.toIsProfile hl
  have hzero (i : ZMod e) (hi : i ∉ C) : μ i = 0 := by
    have hz : ∀ᶠ n : ℕ in l, (e * (labelMembers (S n) ⌊s * n⌋₊ e i).card : ℝ) / n = 0 :=
      hC.mono fun n hn => by
        have hf : labelMembers (S n) ⌊s * n⌋₊ e i = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨_, hzt, hzS, hzi⟩ := mem_labelMembers.mp hz
          exact hi (hzi ▸ hn z hzt hzS)
        simp [hf]
    exact tendsto_nhds_unique (hl.mass i) (tendsto_const_nhds.congr' (hz.mono fun n hn => hn.symm))
  rw [← Finset.sum_subset (Finset.subset_univ C) (fun i _ hi => hzero i hi)] at hsum
  rw [← hsum]
  exact hall_width hsa hcap (fun i _ => hwidth i) (fun i _ j _ => hedge i j)

end Erdos361.Row0
