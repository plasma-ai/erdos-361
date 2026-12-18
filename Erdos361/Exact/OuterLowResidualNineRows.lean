module

public import Erdos361.Exact.OuterLowSparse
public import Erdos361.UpperBound.Outer.LowBands.Band9Residual
import Erdos361.UpperBound.Outer.Bands.Sampling
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical scalar rows in the residual branches of bands eight and nine -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsResidual

/-- Pick the correction threshold first. Its reciprocal fits inside the
strict gap and its contribution divided by the target tends to zero. -/
theorem outer_low_residual_rows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s A C : ℝ} {k m : ℕ} {p q : ℕ → ℝ}
    (D : OuterProfileData U S P a s k) (hdiv : ∀ᶠ n : ℕ in U, m ∣ n)
    (ha : a < A) (R : OuterLowResidual U S k) (hk : 8 ≤ k) (he : 2 ∣ m) (hC : 0 ≤ C)
    (hcaps : ∀ h : ℕ, 0 ≤ p h ∧ 0 ≤ q h ∧ 1 / (h : ℝ) ≤ q h)
    (hranks : ∀ {h d j : ℕ}, k ≤ h → 0 < d → ¬ d ∣ m → 1 ≤ j →
      h * (j - 1) + 2 + evenSaving h d ≤ d →
      (d < 30 → (j : ℝ) / d ≤ p h) ∧ (30 ≤ d → (j : ℝ) / d ≤ q h))
    (htop : ∀ {d j : ℕ}, (if k = 9 then 40 else 44) ≤ d → ¬ d ∣ m → 1 ≤ j →
      k * (j - 1) + 2 ≤ d → (j : ℝ) / d ≤ C)
    (hbound : ∀ {n x T : ℕ} {G : AddSubmonoid ℕ}, 0 < n → 0 < x → x ∈ G →
      (∀ y ∈ G, 0 < y → x ≤ y) → n ∉ G → 1 ≤ T → m ∣ n →
      SparsePhases G n x ⌊bandJoin k * n⌋₊ 30 →
      let α := (x : ℝ) / n
      let mass := correctedBandRowMass G k n x ⌊bandJoin k * n⌋₊ T
      α ≤ A → (ScalarRowModel k α p q (1 / k) 1 mass ∨ ScalarRowModel k α p q C C mass) →
        ∑ i ∈ Finset.range ⌊bandJoin k / α⌋₊, mass i ≤ bandBaseline k - 1 / 10^12) : False := by
  let B := bandBaseline k - 1 / 10^12
  have hB : B < bandBaseline k := sub_lt_self _ (by positivity)
  obtain ⟨T, hT, hgap⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_const_div_atTop_nhds_zero_nat (bandJoin k)).eventually
      (gt_mem_nhds (sub_pos.mpr hB)))).exists
  have hrem := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).mono_left D.hP.le_atTop
  have hmass := (hrem.const_add (B + bandJoin k / T)).eventually_lt
    (D.hP.tendsto (bandJoin k)) (by linarith only [hgap, D.hj])
  have hn₀ : ∀ᶠ n : ℕ in U, 0 < n := D.hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, hn, hx, hmiss, hm, hlt, hal, hsparse, d, hd, hdx, hdn, hrank⟩ :=
    (hn₀.and (D.hx.and (D.hP.omits.and (hdiv.and
      (hmass.and ((D.hP.scale.eventually (gt_mem_nhds ha)).and
        (outer_low_sparse89 D R hk))))))).exists
  let x := leastPositive (S n)
  let E := ⌊bandJoin k * n⌋₊
  have hxS := leastPositive_mem hx
  have hmin (y : ℕ) (hy : y ∈ S n) (hy₀ : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy₀, hy⟩
  have hE : E ≤ ⌊bandJoin k * n⌋₊ := le_rfl
  have hsum := sum_bandRowMass_le_corrected (S := S n) (k := k) (E := E) (D := T) hn hx
  dsimp only at hsum
  rw [sum_bandRowMass_eq hn hx hxS hmin hE] at hsum
  have hstrict := lt_of_add_lt_add_right (lt_of_add_lt_add_right (hlt.trans_le hsum))
  refine hstrict.not_ge (hbound hn hx hxS hmin hmiss hT hm hsparse hal.le ?_)
  have hmiss' (r : ℕ) (hr : ¬ r ∣ n) : ¬ r ∣ m := fun h => hr (h.trans hm)
  have hev := even_iff_two_dvd.mpr (he.trans hm)
  have hsmall (h r j : ℕ) (hh : k ≤ h) (hr : 0 < r) (hrn : ¬ r ∣ n) (hr30 : r < 30)
      (hj : 1 ≤ j) (hb : h * (j - 1) + 2 + evenSaving h r ≤ r) :
      (j : ℝ) / r ≤ p h := (hranks hh hr (hmiss' r hrn) hj hb).1 hr30
  have hlarge (h r j : ℕ) (hh : k ≤ h) (hr : 0 < r) (hrn : ¬ r ∣ n) (hr30 : 30 ≤ r)
      (hj : 1 ≤ j) (hb : h * (j - 1) + 2 + evenSaving h r ≤ r) :
      (j : ℝ) / r ≤ q h := (hranks hh hr (hmiss' r hrn) hj hb).2 hr30
  have hsupply (Y h : ℕ) (hh : k ≤ h) (hY : h * Y < n + x) :=
    exists_pureRowRank_even (Y := Y) hmiss hxS hx (by omega) hY hev
  have hj : 1 ≤ (projectedBandRow (S n) x E d).card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues (S n) x E)⟩
  have hp (h : ℕ) := (hcaps h).1
  have hq (h : ℕ) := (hcaps h).2
  rcases le_or_gt T d with hdT | hdT
  · obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_large (by omega) hn hx hxS hmin hT hdx hdT
      le_rfl hE hj hrank
    exact Or.inl (scalarRowModel_of_physicalRanks evenSaving (by omega) hn hx hxS hmin hT hE
      le_rfl hsparse hsupply hp hq hsmall hlarge (by positivity) (by norm_num) hcap hstrip)
  · have hfixed := htop hd (hmiss' d hdn) hj hrank
    obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_fixed (k := k) hn hx hxS hmin (by omega) hdx
      hdT.le le_rfl hE hfixed
    exact Or.inr (scalarRowModel_of_physicalRanks evenSaving (by omega) hn hx hxS hmin hT hE
      le_rfl hsparse hsupply hp hq hsmall hlarge hC hC
      (fun i => (hcap i).trans (le_add_of_nonneg_right (by positivity))) hstrip)

end Erdos361.Reciprocal
