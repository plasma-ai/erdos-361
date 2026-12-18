module

public import Erdos361.UpperBound.General.Labels
import Mathlib.Tactic.Linarith

/-! # Site and translation rows for fixed-order label widths

Each label mass is at most the width above the least scale, and translating one label class by
the first representative of another loses at most the cutoff in normalized width.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0

/-- Translating the `j`-members by a member `m` of label `i` loses at most the members of
label `j` in the top `m` sites. -/
private theorem translate_card_le {S : AddSubmonoid ℕ} {E e m : ℕ} (he : 0 < e)
    {i j : ZMod e} (hm : m ∈ labelMembers S E e i) :
    e * (labelMembers S E e j).card ≤ e * (labelMembers S E e (i + j)).card + m + e := by
  classical
  obtain ⟨hm₁, hmE, hmS, hmi⟩ := mem_labelMembers.mp hm
  let F := labelMembers S E e j
  let T₁ := F.filter (fun z => z + m ≤ E)
  let T₂ := F.filter (fun z => ¬ z + m ≤ E)
  have hsplit : T₁.card + T₂.card = F.card :=
    Finset.card_filter_add_card_filter_not (fun z => z + m ≤ E)
  have h₁ : T₁.card ≤ (labelMembers S E e (i + j)).card := by
    have himage : T₁.image (· + m) ⊆ labelMembers S E e (i + j) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hzF, hzE⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, _, hzS, hzj⟩ := mem_labelMembers.mp hzF
      refine mem_labelMembers.mpr ⟨by omega, hzE, S.add_mem hzS hmS, ?_⟩
      rw [Nat.cast_add, hzj, hmi, add_comm]
    have hinj := Finset.card_image_of_injective T₁ (add_left_injective m)
    rw [← hinj]
    exact Finset.card_le_card himage
  have h₂ : e * T₂.card ≤ E - (E + 1 - m) + e := by
    apply card_mul_le_of_same_label he T₂ j
    intro z hz
    obtain ⟨hzF, hzE⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hzE', _, hzj⟩ := mem_labelMembers.mp hzF
    exact ⟨by omega, hzE', hzj⟩
  have h₂' : e * T₂.card ≤ m + e := by omega
  change e * F.card ≤ _
  rw [← hsplit, Nat.mul_add]
  nlinarith [Nat.mul_le_mul_left e h₁]

/-- **Translation row.** For any two labels, `μ i + μ j - μ (i + j) ≤ s`. -/
theorem labelMass_translation {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} {e : ℕ} [NeZero e] {μ lam : ZMod e → ℝ} (hP : StandingProfile l S P a)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hl : LabelProfile l S s e μ lam) (i j : ZMod e) :
    μ i + μ j - μ (i + j) ≤ s := by
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have hij := labelMass_nonneg hl (i + j)
  have hj := labelMass_le_width he hP hs hl j
  have hws : max 0 (s - a) ≤ s := max_le hs (by linarith)
  by_cases hi : 0 < μ i
  · obtain ⟨m, hm, hlim⟩ := hl.least i hi
    have hpack := (labelPacking he hP hs hl hi).1
    have hsmall : Tendsto (fun n : ℕ =>
        (e * (labelMembers (S n) ⌊s * n⌋₊ e (i + j)).card : ℝ) / n + (m n : ℝ) / n + (e : ℝ) / n)
        l (𝓝 (μ (i + j) + lam i + 0)) :=
      ((hl.mass (i + j)).add hlim).add
        ((tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop)
    have htrans : μ j ≤ μ (i + j) + lam i + 0 := by
      apply le_of_tendsto_of_tendsto (hl.mass j) hsmall
      filter_upwards [hm, hP.le_atTop (eventually_gt_atTop 0)] with n hmn hn
      have hcount := translate_card_le (j := j) he hmn.1
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) hn'.le
    linarith
  · linarith [le_of_not_gt hi]

end Erdos361.Row0
