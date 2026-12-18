module

public import Erdos361.Exact.FifthProfileTopsPeriodicCaps
public import Erdos361.Exact.FifthProfileData
import Erdos361.Exact.FifthProfileTopsPeriodicStrips
import Erdos361.UpperBound.Outer.LowBands.Band5PhaseMass
import Mathlib.Tactic.Linarith

/-! # Physical sparse bounds at the fifth join -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {e : ℕ} {A : Finset (ZMod e)} {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

set_option maxHeartbeats 900000 in
private theorem fifth_sparse_strip_count {T : AddSubmonoid ℕ} {E x : ℕ}
    (hx : 0 < x) (hxT : x ∈ T) (hxmin : ∀ y ∈ T, 0 < y → x ≤ y)
    (he : 0 < e) (hex : e ∣ x) (hA : rowResidues T e E = A)
    (hf : ∀ c : ZMod e, 2 * (windowFiber T x e E c).card ≤ x / e)
    (i j k v : ZMod e) (hp : FifthShortPair A i j) (hk : k + k ∉ A) :
    14 * (e * (labelMembers T E e i).card + e * (labelMembers T E e j).card +
      e * (labelMembers T E e k).card + e * (labelMembers T E e v).card) ≤ 19 * E + 56 * e := by
  classical
  let F (c : ZMod e) := labelMembers T E e c
  have hpos (c : ZMod e) (y : ℕ) (hy : y ∈ F c) : x ≤ y :=
    hxmin y (mem_labelMembers.mp hy).2.2.1 (mem_labelMembers.mp hy).1
  rcases lt_or_ge E x with hxE | hxE
  · have hempty (c : ZMod e) : labelMembers T E e c = ∅ :=
      Finset.eq_empty_of_forall_notMem fun y hy =>
        hxE.not_ge ((hpos c y hy).trans (mem_labelMembers.mp hy).2.1)
    simp [hempty]
  have hsum {c q : ZMod e} (hcq : c + q ∉ A) {y t : ℕ} (hy : y ∈ F c) (ht : t ∈ F q) :
      E < y + t := by
    obtain ⟨-, -, hyT, hyc⟩ := mem_labelMembers.mp hy
    obtain ⟨-, -, htT, htq⟩ := mem_labelMembers.mp ht
    by_contra! hle
    have h := natCast_mem_rowResidues (x := e) (T.add_mem hyT htT) hle
    rw [hA, Nat.cast_add, hyc, htq] at h
    exact hcq h
  have hmin (c : ZMod e) :
      ∃ L, x ≤ L ∧ L ≤ E ∧ (L = E ∨ L ∈ F c) ∧ ∀ y ∈ F c, L ≤ y := by
    rcases (F c).eq_empty_or_nonempty with h | h
    · exact ⟨E, hxE, le_rfl, Or.inl rfl, by simp [h]⟩
    obtain ⟨L, hL, hle⟩ := (F c).exists_min_image id h
    exact ⟨L, hpos c L hL, (mem_labelMembers.mp hL).2.1, Or.inr hL, hle⟩
  obtain ⟨L, hxL, hLE, hL, hLi⟩ := hmin i
  obtain ⟨M, hxM, hME, hM, hMj⟩ := hmin j
  have hLM : E ≤ L + M := by
    rcases hL with rfl | hL
    · omega
    rcases hM with rfl | hM
    · omega
    rcases hp with h | ⟨h₁, h₂⟩
    · exact (hsum h hL hM).le
    · have := hsum h₁ hL hL
      have := hsum h₂ hM hM
      omega
  have hminK (y : ℕ) (hy : y ∈ F k) : E - E / 2 ≤ y := by
    have := hsum hk hy hy
    omega
  have hi := card_labelMembers_le_exact_halfStrip hxT hx he hex hLi (hf i)
  have hj := card_labelMembers_le_exact_halfStrip hxT hx he hex hMj (hf j)
  have hk' := card_labelMembers_le_exact_halfStrip hxT hx he hex hminK (hf k)
  have hv := card_labelMembers_le_exact_halfStrip hxT hx he hex (hpos v) (hf v)
  rw [show E - (E - E / 2) = E / 2 by omega] at hk'
  have hstrip := fifth_profile_four_strips hx hxE (by omega : E - L ≤ E - x)
    (by omega : E - M ≤ E - x) (by omega)
  omega

set_option maxHeartbeats 1400000 in
/-- Each sparse label has half the available width plus at most one
quarter period. The paired four-label comparison keeps the exact strips. -/
theorem fifth_profile_sparse_exclude [NeZero e] (D : FifthProfileData U S P a s)
    (ha : a ≤ 5 / 42) (hS : Certificates.LowBandsDense.Support e 3 A)
    (hel : 11 ≤ e) (hn : A.card ≤ 4)
    (h4 : A.card = 4 → 13 ≤ e ∨ 2 ≤ (A.filter fun i => i + i ∉ A).card)
    (hA : ∀ᶠ n in U, rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊ = A)
    (hrow : ∀ᶠ n in U, e ∣ leastPositive (S n) ∧ ∀ c : ZMod e,
      2 * (windowFiber (S n) (leastPositive (S n)) e ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / e) : False := by
  classical
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  have he := NeZero.pos e
  obtain ⟨μ, z, hL⟩ := exists_labelProfile (S := S) U ht e
  let K := labelCostScale (4 / 21) μ z
  have hstrip (c : ZMod e) : μ c ≤ (4 / 21 - K c) / 2 + a / 4 := by
    by_cases hμ : 0 < μ c
    · obtain ⟨m, hm, hlim⟩ := hL.least c hμ
      dsimp [K]
      rw [labelCostScale, ite_eq_left hμ]
      exact band5_labelMass_le_halfStrip D.hP ht he hL hlim
        (hm.mono fun _ h => ⟨(mem_labelMembers.mp h.1).2.1, h.2⟩)
        ((D.hx.and hrow).mono fun _ h => ⟨h.1, h.2.1, h.2.2 c⟩)
    dsimp [K]
    rw [labelCostScale, ite_eq_right hμ]
    linarith [D.ha]
  have hclose (i j : ZMod e) (hi : i ∈ A) (hj : j ∈ A) (hij : i + j ∉ A) :
      4 / 21 ≤ K i + K j := by
    have h := closure_cost_le D.hP he ht hL hA
      (fun k : Fin 2 => if k = 0 then i else j) (by intro k; split <;> assumption)
      (by simpa [Fin.sum_univ_two] using hij)
    simpa [Fin.sum_univ_two, K] using h
  refine fifth_sparse_caps_false hS hel hn h4 (m := fun i => 42 * μ i) (z := 42 * a)
    ⟨by linarith [D.ha], by linarith, ?_, ?_, ?_, ?_⟩
  · have hsum := sum_labelMass D.hP.toIsProfile hL
    rw [← Finset.sum_subset (Finset.subset_univ A)
      (fun c _ hc => labelMass_eq_zero_of_notMem hL hA hc)] at hsum
    rw [← Finset.mul_sum, hsum]
    linarith only [mul_le_mul_of_nonneg_left D.hj (Nat.cast_nonneg e)]
  · intro i
    have hK : a ≤ K i := by
      dsimp [K]
      rw [labelCostScale]
      split
      · exact (labelPacking he D.hP ht hL (by assumption)).2
      · linarith
    linarith only [hK, hstrip i]
  · intro i hi j hj h
    rcases h with h | ⟨hi', hj'⟩
    · linarith only [hclose i j hi hj h, hstrip i, hstrip j]
    · linarith only [hclose i i hi hi hi', hclose j j hj hj hj', hstrip i, hstrip j]
  · intro i j k v hp hk
    have hlim := (((hL.mass i).add (hL.mass j)).add (hL.mass k)).add (hL.mass v)
    have hrem := (tendsto_const_div_atTop_nhds_zero_nat (56 * (e : ℝ))).mono_left D.hP.le_atTop
    have hbound : 14 * (μ i + μ j + μ k + μ v) ≤ 19 * (4 / 21) + 0 := by
      apply le_of_tendsto_of_tendsto (hlim.const_mul 14) (tendsto_const_nhds.add hrem)
      filter_upwards [D.hx, hrow, hA, D.hP.le_atTop (eventually_gt_atTop 0)] with n hx hn hAn hn0
      have hnat := fifth_sparse_strip_count hx (leastPositive_mem hx)
        (fun y hy hy0 => Nat.sInf_le ⟨hy0, hy⟩) he hn.1 hAn hn.2 i j k v hp hk
      set E := ⌊(4 / 21 : ℝ) * n⌋₊
      have hreal : (14 : ℝ) * (e * (labelMembers (S n) E e i).card +
          e * (labelMembers (S n) E e j).card + e * (labelMembers (S n) E e k).card +
          e * (labelMembers (S n) E e v).card) ≤ 19 * E + 56 * (e : ℝ) := by
        exact_mod_cast hnat
      have hE : (E : ℝ) ≤ (4 / 21 : ℝ) * n := Nat.floor_le (by positivity)
      rw [← add_div, ← add_div, ← add_div, ← mul_div_assoc,
        ← mul_div_cancel_right₀ (19 * (4 / 21 : ℝ)) (Nat.cast_ne_zero.mpr hn0.ne'),
        ← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn0)]
      linarith only [hreal, hE]
    linarith only [hbound]

end Erdos361.Reciprocal
