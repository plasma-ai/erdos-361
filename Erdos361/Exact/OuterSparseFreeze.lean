module

public import Erdos361.Exact.OuterSparseTwo
import Erdos361.Exact.OuterSparseLong
import Erdos361.UpperBound.Outer.Bands.ProjectionCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fixing the exceptional order on an outer band -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {k : ℕ}

/-- A primitive pair cannot occur beyond the last tested order. -/
theorem outer_sparse_pair (D : OuterProfileData U S P a s k) (hk : 10 ≤ k)
    (hg : OuterGcd U S s) {d : ℕ} (hd : 0 < d)
    (hrow : ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      (rowResidues (S n) d ⌊s * n⌋₊).card ≤ 2) : OuterProfileTwo U S s k := by
  rcases le_or_gt d (2 * k - 3) with h | h
  · exact outer_sparse_two D hk hg hd h hrow
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨u, hu, h⟩ := outer_sparse_unit hg (by omega) hrow
  exact (outer_sparse_long D hk hu (by omega) h).elim

/-- At most four residue classes can contribute at most four rounding units. -/
private theorem four_classes_pack {T : AddSubmonoid ℕ} {d E : ℕ}
    (hc : (rowResidues T d E).card ≤ 4) : semigroupPrefixCard T E * d ≤ 4 * E + 4 * d := by
  classical
  let X := prefixMembers T E
  have hsub : X.image (fun y : ℕ => (y : ZMod d)) ⊆ rowResidues T d E := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact natCast_mem_rowResidues (mem_prefixMembers.mp hy).2 (mem_prefixMembers.mp hy).1.2
  have hX (m : ℕ) (hm : m ∈ X) : 0 ≤ m ∧ m ≤ E :=
    ⟨Nat.zero_le _, (mem_prefixMembers.mp hm).1.2⟩
  have hcard : X.card ≤ 4 * (E / d + 1) :=
    (card_le_projected_interval (d := d) hX).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans hc))
  calc
    _ = X.card * d := rfl
    _ ≤ 4 * (E / d + 1) * d := Nat.mul_le_mul_right d hcard
    _ = 4 * (E / d * d) + 4 * d := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self _ _)) _

/-- Positive mass makes the order bounded. Fix it before splitting according to rank. -/
theorem outer_sparse_freeze (D : OuterProfileData U S P a s k) (hk : 10 ≤ k)
    (hg : OuterGcd U S s) (he : ∀ᶠ n in U, OuterExceptional (S n) n s k) :
    OuterProfileTwo U S s k ∨ ∃ d : ℕ, ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      let j := (rowResidues (S n) d ⌊s * n⌋₊).card
      k * (j - 1) + 2 ≤ d ∧ (j = 3 ∨ j = 4 ∧ 3 * d ≤ 10 * k) := by
  have hm : 0 < P s := (sub_pos.mpr D.hl).trans_le ((le_max_right _ _).trans D.hm)
  have hs : s ≤ ((k : ℝ) + 3) * P s :=
    (le_mul_bandBase k s).trans (mul_le_mul_of_nonneg_left D.hm (by positivity))
  have hsmall : Tendsto (fun n : ℕ => (4 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 4).mono_left D.hP.le_atTop
  have hmass := ((D.hP.tendsto s).sub hsmall).eventually
    (lt_mem_nhds (show P s / 2 < P s - 0 by linarith))
  have hbound : ∀ᶠ n in U, ∃ d ∈ Set.Iic (8 * (k + 3)), 0 < d ∧ d ∣ leastPositive (S n) ∧
      ¬ d ∣ n ∧ let j := (rowResidues (S n) d ⌊s * n⌋₊).card
      j ≤ 2 ∨ (k * (j - 1) + 2 ≤ d ∧ (j = 3 ∨ j = 4 ∧ 3 * d ≤ 10 * k)) := by
    filter_upwards [he, hmass, D.hP.le_atTop (eventually_gt_atTop 0)] with n hev h hn
    obtain ⟨d, hd, hdx, hdn, hj⟩ := hev
    refine ⟨d, ?_, hd, hdx, hdn, hj⟩
    let E := ⌊s * n⌋₊
    have hpack := four_classes_pack
      (show (rowResidues (S n) d E).card ≤ 4 by dsimp only at hj; dsimp only [E]; omega)
    have hp : (semigroupPrefixCard (S n) E : ℝ) * d ≤ 4 * (E : ℝ) + 4 * d := by
      exact_mod_cast hpack
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    change P s / 2 < (semigroupPrefixCard (S n) E : ℝ) / n - 4 / n at h
    rw [← sub_div, lt_div_iff₀ hn'] at h
    have hE : (E : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (D.ha.trans D.hs) hn'.le)
    have hlt : (d : ℝ) * P s < 8 * s := by
      apply lt_of_mul_lt_mul_right _ hn'.le
      nlinarith only [mul_lt_mul_of_pos_right h hd', hp, hE]
    have hle : (d : ℝ) ≤ 8 * (k + 3 : ℝ) := by
      apply le_of_mul_le_mul_right _ hm
      nlinarith only [hs, hlt]
    change d ≤ 8 * (k + 3)
    exact_mod_cast hle
  obtain ⟨d, _, hrow⟩ :=
    (Ultrafilter.eventually_exists_mem_iff (f := U) (Set.finite_Iic (8 * (k + 3)))).mp hbound
  obtain ⟨_, hd, -⟩ := hrow.exists
  rcases Ultrafilter.eventually_or.mp (hrow.mono fun _ h => h.2.2.2) with h | h
  · exact Or.inl (outer_sparse_pair D hk hg hd
      ((hrow.and h).mono fun _ hn => ⟨hn.1.2.1, hn.1.2.2.1, hn.2⟩))
  · exact Or.inr ⟨d, (hrow.and h).mono fun _ hn => ⟨hn.1.2.1, hn.1.2.2.1, hn.2⟩⟩

end Erdos361.Reciprocal
