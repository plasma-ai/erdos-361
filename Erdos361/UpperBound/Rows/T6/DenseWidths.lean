module

public import Erdos361.UpperBound.Rows.T6.DenseMass
import Erdos361.Certificates.T6Dense.Cover
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The ordinary physical width rows of the dense-prefix certificate -/

@[expose] public section

open Filter Topology

namespace Erdos361.T6

open Erdos361.Certificates.Dense
open Shared

private theorem four_le_pure_hit {d b r h : ℕ} {E : Finset ℕ}
    (hadm : Admissible d b E) (hr : r ∈ E) (hh : 1 ≤ h) (hhit : h * r % d = b) : 4 ≤ h := by
  have h₀ : 0 ∈ insert 0 E := Finset.mem_insert_self _ _
  have h₁ : r ∈ insert 0 E := Finset.mem_insert_of_mem hr
  by_contra! hfour
  interval_cases h
  · exact hadm r h₁ 0 h₀ 0 h₀ (by simpa using hhit)
  · exact hadm r h₁ r h₁ 0 h₀ (by simpa [two_mul] using hhit)
  · exact hadm r h₁ r h₁ r h₁ (by simpa [show 3 * r = r + r + r by omega] using hhit)

private theorem inv_mul_cancel_residue {d u : ℕ} (hu : IsUnit (u : ZMod d)) (x : ZMod d) :
    (u : ZMod d) * ((u : ZMod d)⁻¹ * x) = x := by
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]

/-- A pure target hit bounds the physical width by the distance from its center
to the counting cutoff. -/
theorem DenseMassData.mass_le_pure_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d b u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) (hs : Row20.left ≤ s) (hd₀ : 8 ≤ d) (hd₁ : d ≤ 30)
    (hu : IsUnit (u : ZMod d)) (htail : DenseConductor U S d)
    (hbn : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b) (hadm : Admissible d b E)
    {r h : ℕ} (hr : r ∈ E) (hh : 1 ≤ h) (hhit : h * r % d = b) :
    D.mass r ≤ s - 1 / (h : ℝ) := by
  have hd : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hh₄ := four_le_pure_hit hadm hr hh hhit
  have hh' : (4 : ℝ) ≤ h := by exact_mod_cast hh₄
  have hhp : (0 : ℝ) < h := by linarith
  have hs₀ : 0 ≤ s := (by norm_num [Row20.left] : 0 ≤ Row20.left).trans hs
  have hfourS : 1 + (conductor d : ℝ) ≤ (h : ℝ) * s := by
    have hlo : (83 / 280 : ℝ) ≤ s := hs
    linarith [conductor_lt_one_tenth hd₀ hd₁, mul_le_mul_of_nonneg_right hh' hs₀]
  have hword := D.word_bound_on hP (by omega) hu htail hbn (L := {r})
    (Finset.singleton_subset_iff.mpr hr) (fun _ => h) (by simpa using hhit)
  push_cast at hword
  simp only [Finset.sum_singleton] at hword
  let ρ := s - 1 / (h : ℝ)
  have hρ : 0 ≤ ρ := sub_nonneg.mpr ((div_le_iff₀ hhp).mpr (by
    have hnonneg : (0 : ℝ) ≤ conductor d := by
      unfold conductor
      push_cast
      have hdR : (8 : ℝ) ≤ d := by exact_mod_cast hd₀
      have hq := Nat.cast_nonneg (α := ℝ) (30 / d)
      exact div_nonneg (by positivity) (by nlinarith [mul_nonneg hq (Nat.cast_nonneg (α := ℝ) d)])
    linarith [mul_comm (h : ℝ) s]))
  let lo := 1 / (h : ℝ) - ρ
  have hlo : lo ≤ D.height r := by
    have hcenter : 2 / (h : ℝ) ≤ D.height r + s := (div_le_iff₀ hhp).mpr (by
      linarith only [hword, hfourS])
    rw [show lo = 2 / (h : ℝ) - s by dsimp [lo, ρ]; ring]
    linarith
  let v : ZMod d := (u : ZMod d)⁻¹ * (r : ZMod d)
  let X (n : ℕ) := labelMembers (S n) ⌊s * n⌋₊ d v
  let θ (n : ℕ) := max 0 (lo * n - (D.first r n : ℝ))
  have hres : ∀ᶠ n : ℕ in U, (h : ZMod d) * v = n := by
    have hcast : (h : ZMod d) * (r : ZMod d) = b := by
      rw [← Nat.cast_mul, ← ZMod.natCast_mod (h * r) d, hhit]
    filter_upwards [hbn] with n hn
    apply hu.mul_left_cancel
    rw [mul_left_comm (u : ZMod d) (h : ZMod d), inv_mul_cancel_residue hu, hcast, hn]
  have hθ : Tendsto (fun n => θ n / n) U (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := lo)).sub (D.first_limit r hr))
    rw [max_eq_left (sub_nonpos.mpr hlo)] at hlim
    refine hlim.congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    dsimp [θ]
    rw [← max_div_div_right hn'.le, zero_div, sub_div, mul_div_cancel_right₀ _ hn'.ne']
  have hX : ∀ᶠ n in U, ∀ z ∈ X n, z ∈ S n ∧ (z : ZMod d) = v ∧
      (1 / (h : ℝ) - ρ) * n - θ n ≤ z ∧ (z : ℝ) ≤ (1 / (h : ℝ) + ρ) * n + θ n := by
    filter_upwards [D.first_mem_min r hr] with n hn
    intro z hz
    obtain ⟨hzT, hzS, hzL⟩ := mem_labelMembers.mp hz
    have hfst : (D.first r n : ℝ) ≤ z := by exact_mod_cast hn.2 z hz
    have hfloor := (Nat.cast_le.mpr hzT.2).trans (Nat.floor_le (mul_nonneg hs₀ (Nat.cast_nonneg n)))
    have hθ₀ : 0 ≤ θ n := le_max_left _ _
    have hθ₁ : lo * n - (D.first r n : ℝ) ≤ θ n := le_max_right _ _
    refine ⟨hzS, hzL, by change lo * n - θ n ≤ z; linarith, ?_⟩
    have hsR : 1 / (h : ℝ) + ρ = s := by dsimp [ρ]; ring
    rw [hsR]
    linarith
  have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (D.mass r / d)) := by
    refine ((D.mass_limit r).div_const (d : ℝ)).congr' (Eventually.of_forall fun n => ?_)
    change (d : ℝ) * (X n).card / n / d = _
    field_simp
  have hcap := labelWidth_le_radius hd (by omega : 2 ≤ h) v hρ hP.le_atTop hP.omits hres hX hθ hmass
  exact (div_le_div_iff_of_pos_right hd').mp hcap

/-- Every pure floor in the dense certificate is paid by the actual loss of
width in its label. -/
theorem DenseMassData.floorWidth_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d b u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) (hs : Row20.left ≤ s) (hd₀ : 8 ≤ d) (hd₁ : d ≤ 30)
    (hu : IsUnit (u : ZMod d)) (htail : DenseConductor U S d)
    (hbn : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b) (hadm : Admissible d b E)
    {r : ℕ} (hr : r ∈ E) : (floorWidth d b r : ℝ) ≤ s - D.mass r := by
  unfold floorWidth
  split
  · rename_i h hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hh : 1 ≤ h := (List.mem_range'_1.mp hmem).1
    have hhitB : (h * r % d == b) = true := List.find?_some
      (p := fun k => k * r % d == b) (a := h) hfind
    have hhit : h * r % d = b := Nat.eq_of_beq_eq_true hhitB
    have hcap := D.mass_le_pure_width hP hs hd₀ hd₁ hu htail hbn hadm hr hh hhit
    push_cast
    linarith
  · norm_num
    linarith [D.packing r hr, (D.height_mem r hr).1]

/-- Ordinary label widths satisfy the certificate rows. At a late-eleven
support, the remaining hypothesis is the separate lower floor of label 11. -/
theorem DenseMassData.widthsHold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d b u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) (hs : Row20.left ≤ s) (hd₀ : 8 ≤ d) (hd₁ : d ≤ 30)
    (hu : IsUnit (u : ZMod d)) (htail : DenseConductor U S d)
    (hbn : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b) (hadm : Admissible d b E)
    (hlate : LateEleven d E → ((4 / 63 - conductor 22 : ℚ) : ℝ) ≤ s - D.mass 11) :
    WidthsHold d b E (fun r => s - D.mass r) := by
  have hsub : wordLabels d E ⊆ E := by
    unfold wordLabels
    split
    · exact Finset.erase_subset _ _
    · exact fun _ hr => hr
  refine ⟨fun r hr => D.floorWidth_le hP hs hd₀ hd₁ hu htail hbn hadm (hsub hr), ?_, hlate⟩
  intro h hhit
  refine (D.word_bound_on hP (by omega) hu htail hbn hsub h hhit).trans ?_
  exact Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (by linarith [D.packing r (hsub hr)])
    (Nat.cast_nonneg _)

/-- The inherited conductor classes give the clipped geometric bound from their
actual normalized supports and first heights. -/
theorem inheritedDenseProfile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d b u : ℕ} {E : Finset ℕ} (hP : StandingProfile U S P a) (hs : Row20.left ≤ s)
    (hd₀ : 8 ≤ d) (hd₁ : d ≤ 30) (hb₀ : 0 < b) (hb₁ : b < d) (hbd : b ∣ d) (hgcd : d.gcd 4620 ∣ b)
    (hu : u.Coprime d) (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E)
    (htail : DenseConductor U S d) (hrealize : ∀ᶠ n : ℕ in U,
      (u : ZMod d) * (n : ZMod d) = b ∧
      denseLabels (S n) ⌊s * n⌋₊ d u = (insert 0 E).image (Nat.cast : ℕ → ZMod d)) :
    P s ≤ (benchmark : ℝ) + max 0 (s - anchor) := by
  have hd : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs₀ : 0 ≤ s := (by norm_num [Row20.left] : 0 ≤ Row20.left).trans hs
  have ha₀ : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun _ => by positivity)
  have hu' := (ZMod.isUnit_iff_coprime u d).mpr hu
  obtain ⟨D⟩ := denseMassData_of_labels hP hs₀ hd hu' hE (hrealize.mono fun _ h => h.2)
  have hlate : ¬ LateEleven d E := by
    rintro ⟨rfl, _⟩
    norm_num at hgcd
    exact (not_le.mpr hb₁) (Nat.le_of_dvd hb₀ hgcd)
  have hw := D.widthsHold hP hs hd₀ hd₁ hu' htail (hrealize.mono fun _ h => h.1) hadm
    (fun h => (hlate h).elim)
  have hcap := Erdos361.Certificates.T6Dense.inherited_clipped_width hd₀ hd₁ hb₀ hb₁ hbd hgcd hE hadm hw (s := s)
  have hEn : 0 ∉ E := fun h => (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  have hmass := D.mass_le hd hEn (le_min ha₀ hs₀) (w := fun r => s - D.mass r)
    (fun _ _ => by simp)
  exact hmass.trans ((div_le_iff₀ hd').mpr (by linarith))

end Erdos361.T6
