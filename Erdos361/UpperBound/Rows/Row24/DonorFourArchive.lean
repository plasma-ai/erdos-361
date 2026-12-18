module

public import Erdos361.Certificates.Row24Signed.Four.Index1
public import Erdos361.Certificates.Row24Signed.Four.Index2
public import Erdos361.UpperBound.Rows.Row24.DonorFourSigned
import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: coverage of the step-four donor -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared
open Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem fourCell_constraints (D : A10.PrefixDonor U S P a (s - 3 * a))
    (hd : D.d = 4) (hk : D.k = 1) (ha : 0 < a) (hs : s ≤ 1)
    (hp : 0 < P (s - 3 * a)) (hfloor : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (hw : D.b - a ≤ 8 * P (s - 3 * a)) {c : Cell} (hc : c.Mem a s) (r : ClassIndex)
    (hbelow : ∀ h, 2 ≤ h → h ≤ c.threshold → h * r.val % 4 = 0 → D.right h ≤ 1)
    (habove : ∀ h, c.threshold < h → 1 ≤ D.left h) :
    ∀ f ∈ c.fourConstraints r, 0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩ := by
  have hspan := D.span
  norm_num [hd, hk] at hspan
  have hroom := D.b_le
  have hba := D.b_ge
  obtain ⟨hsLo, hsHi, haLo, haHi⟩ := hc
  change (c.aLoConst : ℝ) + c.aLoSlope * s ≤ a at haLo
  change a ≤ (c.aHiConst : ℝ) + c.aHiSlope * s at haHi
  intro f hf
  simp only [Cell.fourConstraints, List.append_assoc, List.mem_append] at hf
  rcases hf with hf | hf | hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Form.val_sub, Form.val_add, Form.val_smul, Form.val_const, val_least, val_cutoff,
        val_mass, val_span, val_ramp, Rat.cast_ofNat, Rat.cast_one, sub_nonneg] <;> linarith
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hh, hres⟩ := List.mem_filter.mp hh
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hh
    have hres' := of_decide_eq_true hres
    split_ifs with hi
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, val_rightFour D hd hk, sub_nonneg] using
        hbelow (i + 2) (by omega) hi hres'
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, val_leftFour D hd hk, sub_nonneg] using
        habove (i + 2) (lt_of_not_ge hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp only [val_least, val_cutoff, val_mass, val_span] <;> linarith

/-- The checked class-resolved strip proves the ramp for the actual donor. -/
theorem profile_le_of_four_strip (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 11 ≤ a) (hs : s ≤ 4 / 9)
    (hsliver : (4 * s - 1) / 8 ≤ a)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 4) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hw : D.b - a ≤ 8 * P (s - 3 * a))
    {y : ℕ → ℕ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 D.b))
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆
      Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = D.d)
    (strip : CheckedFourStrip) (hc : strip.cell.Mem a s) {mirror : Bool}
    (hr : actualClass mirror strip.label = D.r.val) (hr₀ : D.r.val ≠ 0) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hex
  have hstep := Row6.smallStep_above_prefixTop hP hy D.d_pos (by rw [hd]; decide) hdata
  have hmass := packingDonor_floor_of_purity hP h420 (by linarith) hs hsliver D hstep
  have hdvd : D.d ∣ 420 := by rw [hd]; decide
  obtain ⟨q, hq, hleft, hright⟩ := packingDonor_threshold hP D h420 hdvd ha hp
  let h := max 1 (q - 1)
  let c := strip.cell.withThreshold h
  have hh₀ : 1 ≤ h := le_max_left _ _
  have hh₁ : h ≤ 12 := max_le (by norm_num) (by omega)
  have hcs := fourCell_constraints D hd hk (by linarith) (by linarith) hp (by linarith) hw
    (c := c) hc strip.label (fun k hk' hkh hres => by
      change k ≤ h at hkh
      have hres' := actualClass_gap D hd (c := 0) hr (h := k) (j := 0) (by simpa using hres)
      exact hright k (by omega) (by simpa [hk] using hk') (by simpa using hres'))
    (fun k hkh => by
      change h < k at hkh
      exact hleft k (by omega))
  have hchecked := strip.checked h hh₀ hh₁
  cases he : strip.caseAt h with
  | empty ws =>
    have hz := witness_sound (cs := c.fourConstraints strip.label)
      (f := Form.const (-1)) (ws := ws) (by simpa only [he, ClassEvidence.ok] using hchecked) hcs
    norm_num at hz
  | rows cert =>
    exact hex.not_ge (profile_le_of_four_signed hP h420 (by linarith) hs D hd hk hp hw hy hdata hr hr₀
      (by simpa only [he, ClassEvidence.ok] using hchecked) hcs)

/-- Either class certificate proves the ramp wherever its exact slabs cover the region. -/
theorem profile_le_on_four_R (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 11 ≤ a) (hs : s ≤ 4 / 9)
    (hsliver : (4 * s - 1) / 8 ≤ a)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 4) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hw : D.b - a ≤ 8 * P (s - 3 * a))
    {y : ℕ → ℕ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 D.b))
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆
      Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = D.d)
    {mirror : Bool} {r : ClassIndex} (hr : actualClass mirror r = D.r.val) (hr₀ : D.r.val ≠ 0)
    {archive : List CheckedFourStrip} {slabs : List Slab}
    (hlabels : archive.all (fun strip => decide (strip.label = r)) = true)
    (hslabs : slabs.all (Slab.okFor (archive.map CheckedFourStrip.cell)) = true)
    (hR : ∃ slab ∈ slabs, slab.region.Mem a s) : P s ≤ (5 * s - 1) / 11 := by
  obtain ⟨slab, hslab, hmem⟩ := hR
  obtain ⟨cell, hcell, hc⟩ := Slab.coverCells (List.all_eq_true.mp hslabs slab hslab) hmem
  obtain ⟨strip, hstrip, rfl⟩ := List.mem_map.mp hcell
  have hlabel := of_decide_eq_true (List.all_eq_true.mp hlabels strip hstrip)
  exact profile_le_of_four_strip hP h420 ha hs hsliver D hd hk hp hw hy hdata strip hc
    (by simpa only [hlabel] using hr) hr₀

/-- The step-four certificates cover both classes, with reflection for least class three. -/
theorem profile_le_on_four_archived_R (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 11 ≤ a) (hs : s ≤ 4 / 9)
    (hsliver : (4 * s - 1) / 8 ≤ a)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 4) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hw : D.b - a ≤ 8 * P (s - 3 * a))
    {y : ℕ → ℕ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 D.b))
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆
      Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = D.d)
    (hr₀ : D.r.val ≠ 0)
    (hR₁ : D.r.val ≠ 2 → ∃ slab ∈ fourRSlabs1, slab.region.Mem a s)
    (hR₂ : D.r.val = 2 → ∃ slab ∈ fourRSlabs2, slab.region.Mem a s) :
    P s ≤ (5 * s - 1) / 11 := by
  by_cases h₂ : D.r.val = 2
  · exact profile_le_on_four_R hP h420 ha hs hsliver D hd hk hp hw hy hdata
      (mirror := false) (r := 2) (by simpa [actualClass] using h₂.symm) hr₀
      fourArchive2_labels fourRSlabs2_ok (hR₂ h₂)
  by_cases h₁ : D.r.val = 1
  · exact profile_le_on_four_R hP h420 ha hs hsliver D hd hk hp hw hy hdata
      (mirror := false) (r := 1) (by simpa [actualClass] using h₁.symm) hr₀
      fourArchive1_labels fourRSlabs1_ok (hR₁ h₂)
  let _ : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hr : D.r.val < 4 := (ZMod.val_lt D.r).trans_le hd.le
  have h₃ : D.r.val = 3 := by omega
  exact profile_le_on_four_R hP h420 ha hs hsliver D hd hk hp hw hy hdata
    (mirror := true) (r := 1) (by simpa [actualClass] using h₃.symm) hr₀
    fourArchive1_labels fourRSlabs1_ok (hR₁ h₂)

end Erdos361.Row24
