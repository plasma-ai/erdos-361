module

public import Erdos361.UpperBound.Outer.Rows
import Erdos361.Exact.RigidZeroKn
import Erdos361.Exact.RigidZeroLabels
import Erdos361.Exact.RigidZeroGap
import Erdos361.Exact.RigidZeroCentral
import Mathlib.Tactic.Linarith

/-!
# Complementary rows in an additive submonoid

Let D be the row at N, and U,V two rows with cutoffs summing to at
most N. The mixed word (k−1)D+U+V lies in kD. Applying both Kneser
inequalities in its stabilizer quotient gives a common bound for all
pairs. In the middle strip there is room for extra copies of either
row, forcing a uniform saving without a parity argument.
-/

@[expose] public section

open OpenMathAgents (sumFinset subFin)
open scoped Pointwise

namespace Erdos361.Reciprocal

private theorem add_rows {S : AddSubmonoid ℕ} {x Y Z N : ℕ} (hs : Y+Z ≤ N) :
    rowResidues S x Y + rowResidues S x Z ⊆ rowResidues S x N := by
  classical
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hw
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨haY, haS⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbZ, hbS⟩ := Finset.mem_filter.mp hb
  rw [Finset.mem_range] at haY hbZ
  rw [← Nat.cast_add]
  exact natCast_mem_rowResidues (S.add_mem haS hbS) (by omega)

private theorem mixed_omission {G : Type} [AddCommGroup G] [DecidableEq G]
    {U V D : Finset G} {k : ℕ} {g : G} (hk : 2 ≤ k) (hadd : U + V ⊆ D)
    (hmiss : g ∉ sumFinset (fun _ : Fin k => D)) :
    g ∉ sumFinset (fun _ : Fin (k-1) => D) + U + V := by
  rw [add_assoc]
  intro h
  apply hmiss
  obtain ⟨w, hw, z, hz, rfl⟩ := Finset.mem_add.mp h
  have hwz : w+z ∈ sumFinset (fun _ : Fin (k-1+1) => D) :=
    Finset.add_mem_add hw (hadd hz)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hwz

/-- The cap for one pair. In the middle range U is small enough
to repeat 2k+1 times and V is small enough to repeat k+1 times. -/
private theorem ordered_cap {S : AddSubmonoid ℕ} {x n N k Y Z : ℕ}
    (hk : 2 ≤ k) (hN : k*N ≤ n) (hx : 0 < x) (hxS : x ∈ S) (hn : n ∉ S)
    (hno : ¬ ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ ∃ u : ℕ, ∀ m ∈ S, m ≤ N → d ∣ m ∨ m ≡ u [MOD d])
    (hyz : Y ≤ Z) (hs : Y + Z ≤ N) :
    ((rowResidues S x Y).card : ℝ) + (rowResidues S x Z).card ≤ 2*(1/((k:ℝ)+1))*x ∧
    (5*Y ≤ 2*N → 3*Z ≤ 2*N →
      ((rowResidues S x Y).card : ℝ) + (rowResidues S x Z).card ≤
        (2*(1/((k:ℝ)+1)) - 1/(4*((k:ℝ)+1)*((k:ℝ)+1)))*x) := by
  let : NeZero x := ⟨hx.ne'⟩
  let D := rowResidues S x N
  let U := rowResidues S x Y
  let V := rowResidues S x Z
  have hadd : U+V ⊆ D := add_rows hs
  have hmiss : (n : ZMod x) ∉ sumFinset (fun _ : Fin k => D) :=
    natCast_notMem_sumFinset_rowResidues hxS hn (by omega)
  obtain ⟨H, jD, jU, jV, hnH, hd, hu, hv, hi, hp, hsum, hm, _⟩ :=
    mixed_kneser hk (zero_mem_rowResidues S x N) (zero_mem_rowResidues S x Y)
      (zero_mem_rowResidues S x Z) hadd (mixed_omission hk hadd hmiss)
  have hj : 3 ≤ jD := by
    by_contra! h
    exact hno (zero_labels hnH (hd.le.trans (Nat.mul_le_mul_right _ (by omega))))
  have hcard : Nat.card H * H.index = x := by rw [AddSubgroup.card_mul_index, Nat.card_zmod]
  have hle (B : Finset (ZMod x)) : B.card ≤ (B + subFin H).card :=
    Finset.card_le_card fun b hb => Finset.mem_add.mpr ⟨b, hb, 0, OpenMathAgents.zero_mem_subFin H, add_zero b⟩
  have hsize : U.card + V.card ≤ (jU+jV)*Nat.card H := by
    rw [Nat.add_mul, ← hu, ← hv]
    exact Nat.add_le_add (hle U) (hle V)
  rw [add_assoc] at hi
  obtain ⟨hcap, hcase⟩ := zero_gap hk hj hi hp hcard hsize
  rw [Nat.cast_add] at hcap
  refine ⟨hcap, fun hY hZ => ?_⟩
  rcases hcase with h | ⟨hindex, hj3, huv, hnear⟩
  · rwa [Nat.cast_add] at h
  have hY' : (2*k+1)*Y < n+x := by
    nlinarith only [hN, hx, hY, Nat.mul_le_mul_left k hY, Nat.mul_le_mul_right Y hk]
  have hZ' : (k+1)*Z < n+x := by
    nlinarith only [hN, hx, hZ, Nat.mul_le_mul_left k hZ, Nat.mul_le_mul_right N hk]
  rw [add_assoc, huv, hj3, show (k-1)*(3-1)+4-1 = 2*k+1 by omega] at hm
  rw [huv] at hsum
  rw [hj3] at hd
  have heq : (U+subFin H).card + (V+subFin H).card = (jU+jV)*Nat.card H := by
    rw [hu,hv,Nat.add_mul]
  exact (zero_central hk hindex (zero_mem_rowResidues S x Y)
    (rowResidues_mono _ _ hyz) (rowResidues_mono _ _ (by omega : Z ≤ N)) hadd hm hsum hd
    (by rw [heq,huv]) (by rw [heq]; exact hnear)
    (natCast_notMem_sumFinset_rowResidues hxS hn hY')
    (natCast_notMem_sumFinset_rowResidues hxS hn hZ')).elim

/-- The hypotheses used for averaging do not require ordering the two rows. -/
theorem zero_rows {S : AddSubmonoid ℕ} {x n N k : ℕ}
    (hk : 2 ≤ k) (hN : k*N ≤ n) (hx : 0 < x) (hxS : x ∈ S) (hn : n ∉ S)
    (hno : ¬ ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ ∃ u : ℕ, ∀ m ∈ S, m ≤ N → d ∣ m ∨ m ≡ u [MOD d])
    (Y Z : ℕ) (hs : Y + Z ≤ N) :
    ((rowResidues S x Y).card : ℝ) + (rowResidues S x Z).card ≤ 2*(1/((k:ℝ)+1))*x ∧
    (5*Y ≤ 2*N → 3*Z ≤ 2*N →
      ((rowResidues S x Y).card : ℝ) + (rowResidues S x Z).card ≤
        (2*(1/((k:ℝ)+1)) - 1/(4*((k:ℝ)+1)*((k:ℝ)+1)))*x) := by
  rcases le_total Y Z with h | h
  · exact ordered_cap hk hN hx hxS hn hno h hs
  · rw [add_comm ((rowResidues S x Y).card : ℝ)]
    obtain ⟨hcap, hcenter⟩ := ordered_cap hk hN hx hxS hn hno h (by omega)
    exact ⟨hcap, fun hY _ => hcenter (by omega) (by omega)⟩

end Erdos361.Reciprocal
