module

public import Erdos361.UpperBound.Rows.Row20.Basic
public import Erdos361.Certificates.Dense.Cover
public import Erdos361.Certificates.T6Dense.Cover
public import Erdos361.Certificates.T6Dense.Ramp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The dense-prefix bound at the geometric join -/

@[expose] public section

namespace Erdos361.Row20

open Erdos361.Certificates.Dense

/-- The mass accounting of the  dense-prefix reduction at the anchor. The two exceptional
supports retain the separate physical bound. -/
structure DenseAnchorWidths (P : ℝ → ℝ) (d b : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) : Prop where
  /-- An extra order and target available on multiples of 420. -/
  order : d = 11 ∧ b = 1 ∨ d = 22 ∧ b = 2
  /-- The support contains only nonzero normalized labels. -/
  support : E ⊆ Finset.Ioo 0 d
  /-- Its padded triple sums omit the target residue. -/
  admissible : Admissible d b E
  /-- The lower bounds from pure multiples, target words and the late-eleven split. -/
  widths : WidthsHold d b E w
  /-- Sum of the label packing bounds, including the least-scale loss from zero. -/
  mass : P Row20.anchor ≤ ((E.card + 1 : ℕ) * (Erdos361.Certificates.Dense.anchor : ℝ) - zeroLoss - ∑ r ∈ E, w r) / d
  /-- The exceptional order-eleven supports satisfy the physical reflected bound. -/
  exceptional : Exceptional d E → P Row20.anchor ≤ (3 * (Erdos361.Certificates.Dense.anchor : ℝ) - 3 / 10 - zeroLoss) / 11

/-- The kernel-checked  dense support certificate caps any profile with the dense-prefix
width data at the join. -/
theorem anchor_le_of_dense_widths {P : ℝ → ℝ} {d b : ℕ} {E : Finset ℕ} {w : ℕ → ℝ}
    (h : DenseAnchorWidths P d b E w) : P Row20.anchor ≤ Row20.benchmark := by
  have hB : ((Erdos361.Certificates.Dense.benchmark : ℚ) : ℝ) = Row20.benchmark := by
    norm_num [Erdos361.Certificates.Dense.benchmark, Row20.benchmark]
  rcases denseCap_cover h.order h.support h.admissible with hex | hcap
  · have hcert := exceptional_cap
    have hcert' : (3 * (Erdos361.Certificates.Dense.anchor : ℝ) - 3 / 10 - zeroLoss) / 11 <
        (Erdos361.Certificates.Dense.benchmark : ℝ) := by
      have hcast := (Rat.cast_lt (K := ℝ)).mpr hcert
      push_cast at hcast
      exact hcast
    exact (h.exceptional hex).trans (hB ▸ hcert'.le)
  · exact h.mass.trans (hB ▸ hcap w h.widths)

/-- The normalized width inequalities at a moving cutoff. For the order-eleven support
with three nonzero labels, the late label 8 case uses the physical reflected bound. -/
structure DenseRampWidths (P : ℝ → ℝ) (s : ℝ) (d b : ℕ) (E : Finset ℕ)
    (w : ℕ → ℝ) : Prop where
  /-- An extra order and target available on multiples of 420. -/
  order : d = 11 ∧ b = 1 ∨ d = 22 ∧ b = 2
  /-- The support contains only nonzero normalized labels. -/
  support : E ⊆ Finset.Ioo 0 d
  /-- Its padded triple sums omit the target residue. -/
  admissible : Admissible d b E
  /-- The floor widths, target words, and separate width for the late-eleven split. -/
  widths : WidthsHold d b E w
  /-- The sum of the label packing bounds, with zero charged at the full cutoff. -/
  mass : P s ≤ (((E.card : ℝ) + 1) * s - ∑ r ∈ E, w r) / d
  /-- The reflected charge when label 8 starts at or above `(1 - s) / 3`. -/
  lateEight : d = 11 → E = {8, 9, 10} → 1 - s ≤ 3 * w 8 → P s ≤ ramp s

/-- The moving endpoint certificate, the two target words of the early label 8 case,
and the physical late label 8 bound cover the additional dense supports of the ramp. -/
theorem profile_le_ramp_of_dense_widths {P : ℝ → ℝ} {s : ℝ} {d b : ℕ} {E : Finset ℕ}
    {w : ℕ → ℝ} (hl : left ≤ s) (hr : s ≤ right) (h : DenseRampWidths P s d b E w) :
    P s ≤ ramp s := by
  classical
  have hd : (0 : ℝ) < d := by rcases h.order with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hlo : (83 : ℝ) / 280 ≤ s := hl
  have hhi : s ≤ (3 : ℝ) / 10 := hr
  by_cases hex : Exceptional d E
  · obtain ⟨rfl, he⟩ := hex
    have hb : b = 1 := by rcases h.order with ⟨_, hb⟩ | ⟨h22, _⟩ <;> omega
    subst b
    have hlabs : wordLabels 11 E = E := by simp [wordLabels, LateEleven]
    rcases he with he | he
    · have h9 := h.widths.1 9 (by rw [hlabs, he]; simp)
      have h10 := h.widths.1 10 (by rw [hlabs, he]; simp)
      rw [← Kernel.val_floorWidth, show Kernel.floorWidth 11 1 9 = .ofFrac 1 5 from rfl] at h9
      rw [← Kernel.val_floorWidth, show Kernel.floorWidth 11 1 10 = .ofFrac 1 10 from rfl] at h10
      norm_num [Erdos361.Certificates.NQ.val_ofFrac] at h9 h10
      have hmass := h.mass
      norm_num [he, Finset.sum_insert, Finset.card_insert_of_notMem] at hmass
      unfold ramp
      linarith
    · by_cases h8 : 1 - s ≤ 3 * w 8
      · exact h.lateEight rfl he h8
      have hword₁ := Erdos361.Certificates.T6Dense.target_word_le h.widths
        (word := [8, 8, 8, 10]) (by rw [hlabs, he]; simp) (by decide)
      have hword₂ := Erdos361.Certificates.T6Dense.target_word_le h.widths
        (word := [8, 8, 9, 9]) (by rw [hlabs, he]; simp) (by decide)
      norm_num [conductor] at hword₁ hword₂
      have hm := h.mass
      norm_num [he, Finset.sum_insert, Finset.card_insert_of_notMem] at hm
      unfold ramp
      linarith
  · have hcert := Erdos361.Certificates.T6Dense.ramp_width h.order h.support h.admissible
      hex h.widths hlo hhi
    refine h.mass.trans ((div_le_iff₀ hd).mpr ?_)
    unfold ramp
    linarith

/-- The dense supports inherited from multiples of 4620 satisfy the moving ramp
from the checked join objective and the physical packing inequality. -/
theorem profile_le_ramp_of_inherited_widths {P : ℝ → ℝ} {s : ℝ} {d b : ℕ} {E : Finset ℕ}
    {w : ℕ → ℝ} (hl : left ≤ s) (hr : s ≤ right) (hd₀ : 8 ≤ d) (hd₁ : d ≤ 30)
    (hb₀ : 0 < b) (hb₁ : b < d) (hbd : b ∣ d) (hgcd : d.gcd 4620 ∣ b)
    (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E) (hw : WidthsHold d b E w)
    (hmass : P s ≤ (((E.card : ℝ) + 1) * s - ∑ r ∈ E, w r) / d) :
    P s ≤ ramp s := by
  have hcert := Erdos361.Certificates.T6Dense.inherited_clipped_width
    hd₀ hd₁ hb₀ hb₁ hbd hgcd hE hadm hw (s := s)
  have ha : (Erdos361.Certificates.Dense.anchor : ℝ) = Row20.anchor := by
    norm_num [Erdos361.Certificates.Dense.anchor, Row20.anchor]
  have hB : (Erdos361.Certificates.Dense.benchmark : ℝ) = Row20.benchmark := by
    norm_num [Erdos361.Certificates.Dense.benchmark, Row20.benchmark]
  rw [ha, hB] at hcert
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine hmass.trans (((div_le_iff₀ hd).mpr ?_).trans (clipped_le_ramp hl hr))
  linarith

end Erdos361.Row20
