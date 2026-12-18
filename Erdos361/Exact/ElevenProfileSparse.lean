module

public import Erdos361.Exact.ElevenProfileDefs
public import Erdos361.UpperBound.Rows.Row20.DensePhysical
public import Erdos361.UpperBound.Rows.T6.DenseConductor
import all Erdos361.UpperBound.Rows.Row20.DensePhysical
import Erdos361.Certificates.Dense.Sound
import Erdos361.Certificates.Dense.Order22
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sparse prefixes in the equality case at three tenths

There are at most seven nonzero labels of an admissible support
modulo 22. The order-22 width certificate at the geometric join
therefore remains strict even at three tenths, with no loss in the
zero class. An early label 11 instead gives a conductor modulo 11.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.Dense T6

private theorem eleven_support_bound {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 22)
    (hadm : Admissible 22 2 E) : E.card ≤ 7 := by
  have hmem := mem_levels (fun k => (levels22 k).map Cert.support) rfl levels22_grow
    (E.sort (· ≤ ·)) (sort_pairwise E)
    (fun x hx => Finset.mem_Ioo.mp (hE (Finset.mem_sort _ |>.mp hx)))
    (fun x hx y hy z hz => hadm x (by simpa [Finset.mem_sort] using hx)
      y (by simpa [Finset.mem_sort] using hy) z (by simpa [Finset.mem_sort] using hz))
  obtain ⟨C, hc, _⟩ := List.mem_map.mp hmem
  rw [Finset.length_sort] at hc
  by_contra! h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 8 ≤ E.card by omega)
  rw [hk, Nat.add_comm] at hc
  exact List.not_mem_nil (a := C) hc

private theorem eleven_mass_lt {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 22)
    (hadm : Admissible 22 2 E) {w : ℕ → ℝ} (hw : WidthsHold 22 2 E w) :
    (((E.card : ℝ) + 1) * (3 / 10) - ∑ r ∈ E, w r) / 22 < 3 / 55 := by
  have hc : (E.card : ℝ) ≤ 7 := by exact_mod_cast eleven_support_bound hE hadm
  have h := (denseCap_cover (Or.inr ⟨rfl, rfl⟩) hE hadm).resolve_left
    (by simp [Exceptional]) w hw
  norm_num [anchor, zeroLoss, benchmark] at h
  linarith

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem eleven_conductor_of_twenty_two (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n) (hm : 3 / 55 ≤ P (3 / 10))
    (hnot : ∀ᶠ n in U, ¬22 ∣ n) (htail : DenseConductor U S 22) :
    DenseConductor U S 11 ∧ ∀ᶠ n in U, ¬11 ∣ n := by
  have hl : Row20.left ≤ 3 / 10 := by norm_num [Row20.left]
  have hs₀ : (0 : ℝ) ≤ 3 / 10 := by norm_num
  obtain ⟨b, u, E, hb₀, hb₁, hbd, hgcd, hu, hE, hadm, hrealize⟩ :=
    denseLabels_of_conductor hP hs₀ le_rfl (by decide) (by decide) hS hnot htail
  have hb : b = 2 := by
    have heven : 2 ∣ b := hgcd
    interval_cases b <;> first | rfl | contradiction
  subst b
  have hu' := (ZMod.isUnit_iff_coprime u 22).mpr hu
  obtain ⟨D⟩ := denseMassData_of_labels hP hs₀ (by decide : 0 < 22) hu' hE
    (hrealize.mono fun _ h => h.2)
  by_cases hearly : LateEleven 22 E ∧ D.height 11 ≤ (conductor 11 : ℝ) - conductor 22
  · exact D.early_eleven_conductor hP hu' htail (Row20.late_eleven_mem hearly.1) hearly.2
  have hw := D.widthsHold hP hl (by decide) (by decide) hu' htail
    (hrealize.mono fun _ h => h.1) hadm (fun hlate => by
      have hheight : (conductor 11 : ℝ) - conductor 22 < D.height 11 :=
        lt_of_not_ge fun h => hearly ⟨hlate, h⟩
      have hpack := D.packing 11 (Row20.late_eleven_mem hlate)
      norm_num [conductor] at hheight ⊢
      linarith)
  have h0 : 0 ∉ E := fun h => (Finset.mem_Ioo.mp (hE h)).1.false
  have ha : 0 ≤ a := le_of_tendsto_of_tendsto tendsto_const_nhds hP.scale
    (Eventually.of_forall fun _ => by positivity)
  have hmass := D.mass_le (by decide) h0 (le_min ha hs₀)
    (w := fun r => 3 / 10 - D.mass r) (by simp)
  exact absurd (hm.trans (by simpa using hmass)) (eleven_mass_lt hE hadm hw).not_ge

/-- A prefix above the sparse bound forces a conductor of order eleven. -/
theorem eleven_profile_conductor (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n) (hm : 3 / 55 ≤ P (3 / 10))
    (hex : Row20.benchmark < P Row20.anchor)
    {t : ℝ} (ht₀ : 1 / 30 ≤ t) (ht₁ : t ≤ Row20.right) (hbig : Row20.sparseScore t < P t) :
    DenseConductor U S 11 ∧ ∀ᶠ n in U, ¬11 ∣ n := by
  obtain ⟨d, hd₀, hd₁, hnot, htail⟩ :=
    denseConductor_of_large_prefix hP hS ht₀ ht₁ hbig
  have hl : Row20.left ≤ Row20.anchor := by norm_num [Row20.left, Row20.anchor]
  have hs₀ : 0 ≤ Row20.anchor := by norm_num [Row20.anchor]
  have hs₁ : Row20.anchor ≤ 3 / 10 := by norm_num [Row20.anchor]
  obtain ⟨b, u, E, hb₀, hb₁, hbd, hgcd, hu, hE, hadm, hrealize⟩ :=
    denseLabels_of_conductor hP hs₀ hs₁ hd₀ hd₁ hS hnot htail
  rcases Row20.dense_pair_cases hd₀ hd₁ hb₀ hb₁ hbd (by rwa [Nat.gcd_comm]) with
    hinherited | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcap := inheritedDenseProfile_le hP hl hd₀ hd₁ hb₀ hb₁ hbd hinherited
      hu hE hadm htail hrealize
    exact absurd (by simpa [Row20.benchmark, Row20.anchor, benchmark, anchor] using hcap) hex.not_ge
  · exact ⟨htail, hnot⟩
  · exact eleven_conductor_of_twenty_two hP hS hm hnot htail

end Erdos361.Reciprocal
