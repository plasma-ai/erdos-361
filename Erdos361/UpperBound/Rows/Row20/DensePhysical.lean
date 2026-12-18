module

public import Erdos361.UpperBound.Rows.Row20.Small
import Erdos361.UpperBound.Rows.Row20.Dense
import Erdos361.UpperBound.Rows.Row20.DenseReflection
import Erdos361.UpperBound.Rows.T6.DenseEleven
import Erdos361.UpperBound.Rows.T6.DenseWidths
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical dense-prefix exclusion on the order-eleven ramp -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open Erdos361.Certificates.Dense (Admissible conductor Exceptional LateEleven WidthsHold zeroLoss)
open Shared T6

private def extraPairs : List (ℕ × ℕ) := [(11, 1), (22, 2)]

private theorem densePairs_complete : (List.range 31).all (fun d => (List.range 31).all fun b =>
    !(Nat.ble 8 d && Nat.blt 0 b && Nat.blt b d &&
      Nat.beq (Nat.mod d b) 0 && Nat.beq (Nat.mod b (Nat.gcd d 420)) 0) ||
      Nat.beq (Nat.mod b (Nat.gcd d 4620)) 0 || extraPairs.contains (d, b)) = true := by
  decide +kernel

private theorem dense_pair_cases {d b : ℕ} (hd₀ : 8 ≤ d) (hd₁ : d ≤ 30)
    (hb₀ : 0 < b) (hb₁ : b < d) (hbd : b ∣ d) (hgcd : d.gcd 420 ∣ b) :
    d.gcd 4620 ∣ b ∨ (d = 11 ∧ b = 1) ∨ (d = 22 ∧ b = 2) := by
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp densePairs_complete d
    (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega))
  have hvalid : (Nat.ble 8 d && Nat.blt 0 b && Nat.blt b d &&
      Nat.beq (Nat.mod d b) 0 && Nat.beq (Nat.mod b (Nat.gcd d 420)) 0) = true := by
    simp [hd₀, hb₀, hb₁]
    exact ⟨Nat.mod_eq_zero_of_dvd hbd, Nat.mod_eq_zero_of_dvd hgcd⟩
  have hm : Nat.mod b (d.gcd 4620) = 0 ∨ (d, b) ∈ extraPairs := by simpa [hvalid] using hpair
  rcases hm with h | h
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
  · exact Or.inr (by simpa [extraPairs] using h)

private theorem reflection_tail_of_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    (htail : DenseConductor U S 11) : ∀ᶠ n : ℕ in U, HasReflectionTail (S n) n := by
  filter_upwards [htail (1 / 100) (by norm_num)] with n hn
  intro z hz hzn hmod
  have hz' : (n : ℝ) ≤ 10 * z := by exact_mod_cast hz
  have hcoef : (conductor 11 : ℝ) + 1 / 100 ≤ 1 / 10 := by norm_num [conductor]
  exact hn z hzn.le ((ZMod.natCast_eq_zero_iff z 11).mp hmod) (by
    linarith [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) n)])

private theorem late_eight_of_normalized {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {u : ℕ} (D : DenseMassData U S P a s 11 u {8, 9, 10})
    (hP : StandingProfile U S P a) (hl : left ≤ s) (hr : s ≤ right)
    (htail : DenseConductor U S 11)
    (hrealize : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1 ∧
      denseLabels (S n) ⌊s * n⌋₊ 11 u = (insert 0 ({8, 9, 10} : Finset ℕ)).image (Nat.cast : ℕ → ZMod 11))
    (hheight : 1 - s ≤ 3 * D.height 8) : P s ≤ ramp s - min a s / 11 := by
  classical
  have hs : ∀ᶠ n : ℕ in U, HasLateEightSupport (S n) n ⌊s * n⌋₊ := by
    filter_upwards [hrealize] with n hn
    intro x hx₀ hxT hxS
    have hmem : (u : ZMod 11) * (x : ZMod 11) ∈ denseLabels (S n) ⌊s * n⌋₊ 11 u :=
      Finset.mem_image.mpr ⟨x,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hxT⟩, hxS⟩, rfl⟩
    rw [hn.2] at hmem
    obtain ⟨r, hr, hx⟩ := Finset.mem_image.mp hmem
    have hx' : (x : ZMod 11) = (r : ZMod 11) * n := calc
      _ = ((u : ZMod 11) * (n : ZMod 11)) * (x : ZMod 11) := by rw [hn.1, one_mul]
      _ = _ := by rw [hx]; ring
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [hx']
  have hfirst : ∀ᶠ n : ℕ in U, ∀ x : ℕ, 1 ≤ x → x ≤ ⌊s * n⌋₊ → x ∈ S n →
      (x : ZMod 11) = 8 * (n : ZMod 11) → D.first 8 n ≤ x := by
    filter_upwards [hrealize, D.first_mem_min 8 (by simp)] with n hn hf
    intro x hx₀ hxT hxS hx
    have hnInv : (u : ZMod 11)⁻¹ = (n : ZMod 11) :=
      ZMod.inv_eq_of_mul_eq_one 11 _ _ hn.1
    exact hf.2 x (mem_labelMembers.mpr ⟨⟨hx₀, hxT⟩, hxS, by rw [hx, hnInv]; ring⟩)
  exact late_eight_profile_with_zero_loss hP hl hr (reflection_tail_of_conductor htail)
    hs (D.first_limit 8 (by simp)) hfirst hheight

private theorem orderEleven_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {u : ℕ} {E : Finset ℕ}
    (hP : StandingProfile U S P a) (hl : left ≤ s) (hr : s ≤ right)
    (hu : u.Coprime 11) (hE : E ⊆ Finset.Ioo 0 11) (hadm : Admissible 11 1 E)
    (htail : DenseConductor U S 11)
    (hrealize : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1 ∧
      denseLabels (S n) ⌊s * n⌋₊ 11 u = (insert 0 E).image (Nat.cast : ℕ → ZMod 11)) :
    P s ≤ ramp s - min a s / 11 := by
  have hs₀ : 0 ≤ s := (by norm_num [left] : 0 ≤ left).trans hl
  have hu' := (ZMod.isUnit_iff_coprime u 11).mpr hu
  have hb := hrealize.mono fun _ h => h.1
  obtain ⟨D⟩ := denseMassData_of_labels hP hs₀ (by decide : 0 < 11) hu' hE
    (hrealize.mono fun _ h => h.2)
  by_cases hex : Exceptional 11 E
  · rcases hex.2 with he | he
    · subst E
      have h₉ := D.mass_le_pure_width hP hl (by decide) (by decide) hu' htail hb hadm
        (r := 9) (h := 5) (by simp) (by decide) (by decide)
      have h₁₀ := D.mass_le_pure_width hP hl (by decide) (by decide) hu' htail hb hadm
        (r := 10) (h := 10) (by simp) (by decide) (by decide)
      have hmass := D.total
      norm_num [Finset.sum_insert] at hmass h₉ h₁₀
      unfold ramp
      linarith [D.zero_mass]
    · subst E
      by_cases h8 : 1 - s ≤ 3 * D.height 8
      · exact late_eight_of_normalized D hP hl hr htail hrealize h8
      let h₁ (r : ℕ) := if r = 8 then 3 else if r = 10 then 1 else 0
      let h₂ (r : ℕ) := if r = 8 ∨ r = 9 then 2 else 0
      have hw₁ := D.word_bound hP (by decide) hu' htail hb h₁
        (by norm_num [h₁, Finset.sum_insert])
      have hw₂ := D.word_bound hP (by decide) hu' htail hb h₂
        (by norm_num [h₂, Finset.sum_insert])
      have hmass := D.total
      norm_num [h₁, h₂, Finset.sum_insert, conductor] at hw₁ hw₂ hmass
      unfold ramp
      linarith [D.zero_mass, D.packing 8 (by simp), D.packing 9 (by simp), D.packing 10 (by simp)]
  · have hw := D.widthsHold hP hl (by decide) (by decide) hu' htail hb hadm (by simp [LateEleven])
    have hcert := Erdos361.Certificates.T6Dense.ramp_width (Or.inl ⟨rfl, rfl⟩) hE hadm hex hw hl hr
    have h0 : 0 ∉ E := fun h => (Finset.mem_Ioo.mp (hE h)).1.false
    have hmass := D.mass_le (by decide) h0 (z := min a s) le_rfl
      (w := fun r => s - D.mass r) (by simp)
    unfold ramp
    norm_num at hcert hmass
    linarith

private theorem orderEleven_of_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (hl : left ≤ s) (hr : s ≤ right)
    (hS : ∀ᶠ n : ℕ in U, 420 ∣ n) (hnot : ∀ᶠ n : ℕ in U, ¬ 11 ∣ n)
    (htail : DenseConductor U S 11) : P s ≤ ramp s - min a s / 11 := by
  have hs₀ : 0 ≤ s := (by norm_num [left] : 0 ≤ left).trans hl
  obtain ⟨b, u, E, _, hb, hbd, -, hu, hE, hadm, hrealize⟩ :=
    denseLabels_of_conductor hP hs₀ hr (by decide) (by decide) hS hnot htail
  have h1 : b = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hbd with h | h
    · exact h
    · omega
  subst b
  exact orderEleven_profile_le hP hl hr hu hE hadm htail hrealize

private theorem late_eleven_mem {E : Finset ℕ} (h : LateEleven 22 E) : 11 ∈ E := by
  rcases h.2 with he | he | he | he <;> simp [he]

private theorem dense_profile_alternatives {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} (hP : StandingProfile U S P a) (hl : left ≤ s) (hr : s ≤ right)
    (hS : ∀ᶠ n : ℕ in U, 420 ∣ n) (ht₀ : 1 / 30 ≤ t) (ht₁ : t ≤ s)
    (hbig : sparseScore t < P t) :
    P s ≤ benchmark + max 0 (s - anchor) ∨ P s ≤ ramp s - min a s / 11 ∨
      ∃ (E : Finset ℕ) (w : ℕ → ℝ), E ⊆ Finset.Ioo 0 22 ∧ Admissible 22 2 E ∧
        WidthsHold 22 2 E w ∧ ∀ z ≤ min a s,
          P s ≤ (((E.card : ℝ) + 1) * s - z - ∑ r ∈ E, w r) / 22 := by
  have hs₀ : 0 ≤ s := (by norm_num [left] : 0 ≤ left).trans hl
  obtain ⟨d, hd₀, hd₁, hnot, htail⟩ :=
    denseConductor_of_large_prefix hP hS ht₀ (ht₁.trans hr) hbig
  obtain ⟨b, u, E, hb₀, hb₁, hbd, hgcd, hu, hE, hadm, hrealize⟩ :=
    denseLabels_of_conductor hP hs₀ hr hd₀ hd₁ hS hnot htail
  rcases dense_pair_cases hd₀ hd₁ hb₀ hb₁ hbd (by rwa [Nat.gcd_comm]) with
    hinherited | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    have hcap := inheritedDenseProfile_le hP hl hd₀ hd₁ hb₀ hb₁ hbd hinherited hu hE hadm htail hrealize
    norm_num [benchmark, anchor, Erdos361.Certificates.Dense.benchmark,
      Erdos361.Certificates.Dense.anchor] at hcap ⊢
    exact hcap
  · exact Or.inr (Or.inl (orderEleven_profile_le hP hl hr hu hE hadm htail hrealize))
  · have hu' := (ZMod.isUnit_iff_coprime u 22).mpr hu
    obtain ⟨D⟩ := denseMassData_of_labels hP hs₀ (by decide : 0 < 22) hu' hE
      (hrealize.mono fun _ h => h.2)
    by_cases hearly : LateEleven 22 E ∧ D.height 11 ≤ (conductor 11 : ℝ) - conductor 22
    · obtain ⟨htail', hnot'⟩ := D.early_eleven_conductor hP hu' htail (late_eleven_mem hearly.1) hearly.2
      exact Or.inr (Or.inl (orderEleven_of_conductor hP hl hr hS hnot' htail'))
    · have hw := D.widthsHold hP hl hd₀ hd₁ hu' htail (hrealize.mono fun _ h => h.1) hadm
        (fun hlate => by
          have hheight : (conductor 11 : ℝ) - conductor 22 < D.height 11 :=
            lt_of_not_ge fun h => hearly ⟨hlate, h⟩
          have hpack := D.packing 11 (late_eleven_mem hlate)
          norm_num [conductor] at hheight ⊢
          linarith)
      have h0 : 0 ∉ E := fun h => (Finset.mem_Ioo.mp (hE h)).1.false
      exact Or.inr (Or.inr ⟨E, fun r => s - D.mass r, hE, hadm, hw, fun z hz =>
        D.mass_le (by decide) h0 hz (by simp)⟩)

/-- A dense prefix forces the moving ramp upper bound at every cutoff in its interval. -/
theorem sparsePrefix : SparsePrefix := by
  intro s hl hr U S P a hP hS hex t ht₀ ht₁
  apply le_of_not_gt
  intro hbig
  have ha : 0 ≤ a := le_of_tendsto_of_tendsto tendsto_const_nhds hP.scale
    (Eventually.of_forall fun _ => by positivity)
  have hs : 0 ≤ s := (by norm_num [left] : 0 ≤ left).trans hl
  rcases dense_profile_alternatives hP hl hr (hS.mono fun _ h => h.1) ht₀ ht₁ hbig with
    hinherited | h11 | ⟨E, w, hE, hadm, hw, hm⟩
  · exact hex.not_ge (hinherited.trans (clipped_le_ramp hl hr))
  · exact hex.not_ge (by linarith [le_min ha hs])
  · exact hex.not_ge (profile_le_ramp_of_dense_widths hl hr
      ⟨Or.inr ⟨rfl, rfl⟩, hE, hadm, hw, by simpa using hm 0 (le_min ha hs), by omega⟩)

/-- The fixed-anchor sparse bound for scales at or above the short-range threshold. -/
theorem short_sparse_at_anchor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a) (hS : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : shortStart ≤ a) (hex : benchmark < P anchor) (ht₀ : 1 / 30 ≤ t) (ht₁ : t ≤ anchor) :
    P t ≤ sparseScore t := by
  apply le_of_not_gt
  intro hbig
  have hl : left ≤ anchor := by norm_num [left, anchor]
  have hr : anchor ≤ right := by norm_num [anchor, right]
  have hz : (zeroLoss : ℝ) ≤ min a anchor :=
    le_min (by simpa [zeroLoss, shortStart] using ha) (by norm_num [zeroLoss, anchor])
  rcases dense_profile_alternatives hP hl hr hS ht₀ ht₁ hbig with
    hinherited | h11 | ⟨E, w, hE, hadm, hw, hm⟩
  · exact hex.not_ge (by simpa using hinherited)
  · apply hex.not_ge
    have hcap : ramp anchor - (zeroLoss : ℝ) / 11 ≤ benchmark := by
      norm_num [zeroLoss, ramp, anchor, benchmark]
    linarith only [h11, hz, hcap]
  · exact hex.not_ge (anchor_le_of_dense_widths
      ⟨Or.inr ⟨rfl, rfl⟩, hE, hadm, hw, by
        have hmass := hm zeroLoss hz
        norm_num [anchor, Erdos361.Certificates.Dense.anchor] at hmass ⊢
        simpa using hmass,
        by simp [Exceptional]⟩)

end Erdos361.Row20
