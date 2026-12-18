module

public import Erdos361.Exact.OuterProfileData
public import Erdos361.UpperBound.Outer.Sparse
import Erdos361.Exact.OuterSparseSupportAccess
import Erdos361.Exact.OuterSparseSupportPhysical
import Erdos361.Exact.OuterSparseSupportReduce
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # Reduction of sparse outer supports to a primitive pair -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {k : ℕ}

/-- At either reserve density the deficit creates a strict gap below the band base. -/
private theorem outer_sparse_bound_lt {j d n : ℕ} (hk : 10 ≤ k)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hdn : ¬ d ∣ n)
    (hrank : k * (j - 1) + 2 ≤ d) (hj : j = 3 ∨ j = 4 ∧ 3 * d ≤ 10 * k)
    (hs : 1 / ((k : ℝ) + 1) < s) :
    outerSparseBound j d s < d * bandBase k s := by
  refine max_lt ?_ ?_
  · have hdouble : j * (k + 3) < 2 * d := by
      rcases hj with rfl | ⟨rfl, _⟩ <;> omega
    have hdbl : j * ((k : ℝ) + 3) < 2 * d := by exact_mod_cast hdouble
    have hB : 0 < bandBase k s := (sub_pos.mpr hs).trans_le (le_max_right _ _)
    linarith only [mul_lt_mul_of_pos_right hdbl hB,
      mul_le_mul_of_nonneg_left (le_mul_bandBase k s) (Nat.cast_nonneg j)]
  · have hjd : j ≤ d := by rcases hj with rfl | ⟨rfl, _⟩ <;> omega
    linarith only [sub_mul_bandBase_le_topHoleBudget (k := k) hjd s,
      outer_sparse_rate hk hdiv hdn hrank hj]

/-- Fix the cheapest nonzero label. If it generates the target, the
finite deficit bound survives passage to the profile without rounding. -/
private theorem outer_sparse_accessible (D : OuterProfileData U S P a s k)
    (hk : 10 ≤ k) {d : ℕ} {W : Finset (ZMod d)} {b : ZMod d}
    (hrank : k * (W.card - 1) + 2 ≤ d) (hj : W.card = 3 ∨ W.card = 4 ∧ 3 * d ≤ 10 * k)
    (hb : b ∈ W.erase 0)
    (hrow : ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ rowResidues (S n) d ⌊s * n⌋₊ = W)
    (hmin : ∀ᶠ n in U, ∀ u ∈ W.erase 0,
      topLabelDeficit (S n) ⌊s * n⌋₊ d b ≤ topLabelDeficit (S n) ⌊s * n⌋₊ d u)
    (hacc : ∀ᶠ n : ℕ in U, ∃ t : ℕ, t • b = (n : ZMod d)) : False := by
  obtain ⟨_, hv, _, hdn, -⟩ := (D.hd.and hrow).exists
  have hg := (outer_sparse_bound_lt hk hv hdn hrank hj D.hl).trans_le
    (mul_le_mul_of_nonneg_left D.hm (Nat.cast_nonneg d))
  have hsmall : Tendsto (fun n : ℕ => (W.card : ℝ) * d / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left D.hP.le_atTop
  have hlim := ((D.hP.tendsto s).const_mul (d : ℝ)).sub hsmall
  rw [sub_zero] at hlim
  refine hg.not_ge (le_of_tendsto hlim ?_)
  filter_upwards [D.hP.omits, D.hx, D.hd, D.hP.le_atTop (eventually_gt_atTop 0),
    hrow, hmin, hacc] with n hn hx hdiv hn' hr hc ht
  obtain ⟨hdx, hdn, hw⟩ := hr
  have hW : IsTopLabelSupport W (S n) ⌊s * n⌋₊ := by
    simpa only [ZMod.cast_id', Finset.image_id, hw] using
      (isTopLabelSupport_image_rowResidues (S := S n) (E := ⌊s * n⌋₊) (dvd_refl d))
  have hphys := outer_sparse_physical (by omega) (D.ha.trans D.hs) hn hx
    (leastPositive_mem hx) (fun _ hy hy₀ => Nat.sInf_le ⟨hy₀, hy⟩) hdx hdn
    (hdiv 8 (by decide) (by omega)) (by omega) hW hb hc ht
  change (d : ℝ) * ((semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) / n) - W.card * (d : ℝ) / n ≤ _
  rw [← mul_div_assoc, ← sub_div, div_le_iff₀ (Nat.cast_pos.mpr hn')]
  linarith only [hphys]

/-- An inaccessible cheapest label collapses to zero modulo a proper
divisor. After projection only a primitive pair can remain. -/
theorem outer_sparse_support (D : OuterProfileData U S P a s k)
    (hk : 10 ≤ k) (hg : OuterGcd U S s)
    (hsp : ∀ᶠ n in U, SparsePhases (S n) n (leastPositive (S n)) ⌊s * n⌋₊ (2 * k - 2))
    {d : ℕ} (hd : ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      let j := (rowResidues (S n) d ⌊s * n⌋₊).card
      k * (j - 1) + 2 ≤ d ∧ (j = 3 ∨ j = 4 ∧ 3 * d ≤ 10 * k)) :
    OuterProfileTwo U S s k := by
  classical
  have hd₂ : 2 ≤ d := by
    obtain ⟨_, _, _, hrank, _⟩ := hd.exists
    omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨W, hW⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊s * n⌋₊
  have hrow := (hd.and hW).mono fun _ h => And.intro h.1.1 (And.intro h.1.2.1 h.2)
  obtain ⟨n, hw, _, _, hrank, hj⟩ := (hW.and hd).exists
  rw [hw] at hrank hj
  have hne : (W.erase 0).Nonempty := by
    have hz : 0 ∈ W := hw ▸ zero_mem_rowResidues _ _ _
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hz]
    omega
  choose f hf hmin using fun n =>
    (W.erase 0).exists_min_image (topLabelDeficit (S n) ⌊s * n⌋₊ d) hne
  obtain ⟨b, hb⟩ := Shared.exists_eventually_eq_of_finite U f
  obtain ⟨m, hm⟩ := hb.exists
  have hmem : b ∈ W.erase 0 := hm ▸ hf m
  by_cases hacc : ∀ᶠ n : ℕ in U, ∃ t : ℕ, t • b = (n : ZMod d)
  · exact (outer_sparse_accessible D hk hrank hj hmem hrow
      (hb.mono fun n h => h ▸ hmin n) hacc).elim
  exact outer_sparse_support_reduce D hk hg hsp hrank hj hmem hrow
    (Ultrafilter.eventually_not.mpr hacc)

end Erdos361.Reciprocal
