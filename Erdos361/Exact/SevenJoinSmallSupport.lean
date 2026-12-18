module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Rows.T2.ProjectedPower
import all Erdos361.UpperBound.Rows.Row15.OrderSeven
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.General.LabelRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality on a support of order seven

On two projected labels, the nonzero one reaches the omitted target
after five or six repetitions. If its least term lies below one sixth,
the residual multiple forbids a zero tail. The resulting loss in the
zero class is strictly greater than the gain in the other class.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Doubling a term of the nonzero label leaves the two-element support.
Thus its first term lies above half of the cutoff. -/
private theorem seven_join_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {s : ℝ} {r : ZMod 7} {μ lam : ZMod 7 → ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hr : r ≠ 0)
    (hQ : ∀ᶠ n : ℕ in U, T2.PowerQuotient (S n) n (leastPositive (S n))
      ⌊s * n⌋₊ 4 7 {0, r})
    (hL : LabelProfile U S s 7 μ lam) (hpos : 0 < μ r) : s ≤ 2 * lam r := by
  obtain ⟨y, hy, hlim⟩ := hL.least r hpos
  apply ge_of_tendsto (hlim.const_mul 2)
  filter_upwards [hQ, hy, hU (eventually_gt_atTop 0)] with n hq hn hn₀
  obtain ⟨_, _, hyS, hyr⟩ := mem_labelMembers.mp hn.1
  by_contra! h
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hn₀)] at h
  have hcut : y n + y n ≤ ⌊s * n⌋₊ := Nat.le_floor (by rw [Nat.cast_add, ← two_mul]; exact h.le)
  have hmem : r + r ∈ ({0, r} : Finset (ZMod 7)) := by
    rw [← hq.projection, ← hyr, ← Nat.cast_add, ← ZMod.cast_natCast hq.order_dvd (y n + y n)]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues ((S n).add_mem hyS hyS) hcut)
  exact (show ∀ x : ZMod 7, x ≠ 0 → x + x ∉ ({0, x} : Finset (ZMod 7)) by decide +kernel)
    r hr hmem

private theorem seven_join_small_mass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {r : ZMod 7} {b : ℕ} {μ lam : ZMod 7 → ℝ}
    (hP : StandingProfile U S P a) (ha : 0 ≤ a) (hlo : 1 / 5 < s)
    (hL : LabelProfile U S s 7 μ lam)
    (hb : b = 5 ∨ b = 6)
    (ht : ∀ᶠ n : ℕ in U, (n : ZMod 7) = (b : ZMod 7) * r)
    (hdvd : ∀ᶠ n in U, 7 ∣ leastPositive (S n))
    (hhalf : 0 < μ r → s ≤ 2 * lam r) (hsum : 2 * s - 1 / 6 ≤ μ 0 + μ r) : μ 0 = s := by
  have hs : 0 ≤ s := by linarith
  have hz : μ 0 ≤ s :=
    (labelMass_le_width (by decide : 0 < 7) hP hs hL _).trans (max_le hs (by linarith))
  apply le_antisymm hz
  by_contra! hloss
  have hr : 0 < μ r := by linarith
  obtain ⟨hpack, hleast⟩ := labelPacking (by decide : 0 < 7) hP hs hL hr
  let C := (1 - (b : ℝ) * lam r) / 2
  have hpos : 0 < C := by
    unfold C
    rcases hb with rfl | rfl <;> norm_num <;> linarith
  have hres : C < 1 - (b : ℝ) * lam r := by unfold C at *; linarith
  have hno := Row15.residual_no_tail hP ht hL hr hpos.le hres
  have hz' := denseZeroClass_labelMass_le hP (by decide : 0 < 7) hs (by linarith) hdvd hL hno
  rcases le_max_iff.mp hz' with h | h
  · unfold C at h
    rcases hb with rfl | rfl <;> norm_num at h <;> linarith
  · linarith [hhalf hr]

/-- A two-element projection through the actual cutoff forces complete
mass in the zero class. -/
theorem seven_join_small_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {C : Finset (ZMod 7)}
    (hP : StandingProfile U S P a) (hlo : 1 / 5 < s) (hm : (2 * s - 1 / 6) / 7 ≤ P s)
    (hcard : C.card = 2)
    (hQ : ∀ᶠ n : ℕ in U, T2.PowerQuotient (S n) n (leastPositive (S n))
      ⌊s * n⌋₊ 4 7 C) :
    ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 = s := by
  have hzero := hQ.exists.choose_spec.zero
  obtain ⟨u, v, huv, hC⟩ := Finset.card_eq_two.mp hcard
  have hz : (0 : ZMod 7) = u ∨ (0 : ZMod 7) = v := by simpa [hC] using hzero
  obtain ⟨r, hr, hpair⟩ : ∃ r : ZMod 7, r ≠ 0 ∧ C = {0, r} := by
    rcases hz with rfl | rfl
    · exact ⟨v, Ne.symm huv, hC⟩
    · exact ⟨u, huv, hC.trans (by rw [Finset.pair_comm])⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U 7
  obtain ⟨k, hk, hkr⟩ := Row15.label_index hr b
  have hcase : k = 5 ∨ k = 6 := by
    by_contra h
    obtain ⟨n, hqn, hbn⟩ := (hQ.and hb).exists
    apply hqn.omits
    rw [hbn, ← hkr, ← nsmul_eq_mul]
    exact Row15.small_word_mem hzero (by simp [hpair]) (by omega)
  intro μ lam hL
  have hsum := sum_labelMass hP.toIsProfile hL
  have hsum' : ∑ c : ZMod 7, μ c = μ 0 + μ r := by
    rw [← Finset.sum_subset (show C ⊆ Finset.univ by simp) (fun c _ hc => ?_)]
    · rw [hpair]
      simp [Ne.symm hr]
    apply le_antisymm _ (labelMass_nonneg hL c)
    by_contra! hp
    obtain ⟨y, hy, _⟩ := hL.least c hp
    obtain ⟨n, hn, hmem⟩ := (hQ.and hy).exists
    obtain ⟨_, htop, hyS, hyc⟩ := mem_labelMembers.mp hmem.1
    apply hc
    rw [← hn.projection, ← hyc, ← ZMod.cast_natCast hn.order_dvd (y n)]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hyS htop)
  rw [hsum'] at hsum
  norm_num at hsum
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  exact seven_join_small_mass hP ha hlo hL hcase (hb.mono fun n hn => hn.trans hkr.symm)
    (hQ.mono fun _ hn => hn.order_dvd) (seven_join_half hP.le_atTop hr (hpair ▸ hQ) hL)
    (by linarith)

end Erdos361.Reciprocal
