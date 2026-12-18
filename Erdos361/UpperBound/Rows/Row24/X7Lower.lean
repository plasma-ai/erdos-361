module

public import Erdos361.Certificates.Row24Signed.X7.ReduceIndex
public import Erdos361.Certificates.Row24Signed.X7.WedgeIndex
public import Erdos361.UpperBound.Rows.Row24.X7Types
public import Erdos361.UpperBound.Rows.Row24.UnitArchive
public import Erdos361.UpperBound.Rows.Row24.DonorThreeArchive
public import Erdos361.UpperBound.Rows.Row24.DonorFourArchive
public import Erdos361.UpperBound.Rows.Row24.ParameterFourArchive
import Erdos361.UpperBound.Rows.Row24.Cap
import Erdos361.UpperBound.Rows.Row24.Triple
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: the lower packing band outside the sliver -/

@[expose] public section

open Filter

namespace Erdos361.Row24

open Shared Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private def x7WidthLine : Line := (-3 / 11, 19 / 22)

private theorem x7WidthOK :
    x7ReduceCells.all (fun c => Line.leOn c.sLo c.sHi c.upper x7WidthLine) = true := by
  decide +kernel

private theorem x7_width (hcell : ∃ c ∈ x7ReduceCells, c.Mem a s) :
    s - 4 * a ≤ 6 * ((5 * s - 1) / 11 - a) := by
  obtain ⟨c, hc, hm⟩ := hcell
  have htop := hm.2.2.2.trans (Line.leOn_sound (List.all_eq_true.mp x7WidthOK c hc) hm.1 hm.2.1)
  norm_num [Line.val, x7WidthLine] at htop
  linarith

/-- The divisor-nine W26 bound holds throughout the part of O above the sliver line. -/
private theorem x7_triple (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (_hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a)
    (ha₁ : a ≤ (24 * s - 7) / 33) (ha₂ : a ≤ 27 / 250) (hsli : (4 * s - 1) / 8 ≤ a)
    (hex : (5 * s - 1) / 11 < P s) :
    leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 ≤ a := by
  apply consecutiveTriple_W26 hP h420 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) _ hex
  rcases le_total 0 (4 * s - 1 - 7 * a) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

private theorem x7_exists_donor (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a)
    (ha₁ : a ≤ (24 * s - 7) / 33) (ha₂ : a ≤ 27 / 250) (hsli : (4 * s - 1) / 8 ≤ a)
    (hex : (5 * s - 1) / 11 < P s) (hcell : ∃ c ∈ x7ReduceCells, c.Mem a s) :
    ∃ D : PackingPrefix U S P a (s - 3 * a), 0 < P (s - 3 * a) ∧
      (5 * s - 1) / 11 - a < P (s - 3 * a) ∧ D.d * D.k ≤ 5 ∧ D.d ∣ 420 := by
  have ht := x7_triple hP h420 hs₀ hs₁ ha₀ ha₁ ha₂ hsli hex
  have hfloor := (exists_packingDonor hP (by linarith) (by linarith) (by linarith) hex ht).1
  have hp : 0 < P (s - 3 * a) := by linarith
  obtain ⟨D⟩ := exists_packingPrefix hP (by linarith) hp
  have hprod := packingDonor_product_le D.toPrefixDonor hp hfloor (x7_width hcell)
  have hd₅ := (Nat.le_mul_of_pos_right D.d D.k_pos).trans hprod
  have hd : D.d ∣ 420 := by
    generalize hd' : D.d = d at hd₅ ⊢
    have hd₀ : 0 < d := hd' ▸ D.d_pos
    interval_cases d <;> decide
  exact ⟨D, hp, hfloor, hprod, hd⟩

/-- The X7 wedge cells exclude every small donor type. -/
theorem profile_le_x7_wedge (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a)
    (ha₁ : a ≤ (24 * s - 7) / 33) (ha₂ : a ≤ 27 / 250) (hsli : (4 * s - 1) / 8 ≤ a)
    (hred : ∃ c ∈ x7ReduceCells, c.Mem a s) (hw : ∃ c ∈ x7WedgeCells, c.Mem a s) :
    P s ≤ (5 * s - 1) / 11 := by
  by_contra! hex
  obtain ⟨D, hp, hf, hab, hd⟩ := x7_exists_donor hP h420 hs₀ hs₁ ha₀ ha₁ ha₂ hsli hex hred
  have hcap := windowPairCap hP h420 hs₀ hs₁ hex (by linarith)
  obtain ⟨c, hcw, hc⟩ := hw
  rw [← x7WedgeArchive_cells] at hcw
  obtain ⟨strip, -, rfl⟩ := List.mem_map.mp hcw
  exact x7_false_of_strip hP h420 hcap (by linarith) (by linarith) hs₁ hex D.toPrefixDonor
    hd hp hf D.span_hi strip (packingType_mem D.toPrefixDonor hab) hc

private def x7Survivors : List X7Type :=
  [⟨1, 1, 0⟩, ⟨1, 3, 0⟩, ⟨1, 4, 0⟩, ⟨4, 1, 1⟩, ⟨4, 1, 2⟩, ⟨4, 1, 3⟩]

private theorem x7SurvivorOK :
    x7Types.all (fun ty => decide (ty ∈ x7NonSurvivors ∨ ty ∈ x7Survivors)) = true := by
  decide +kernel

/-- The three ordinary signed certificates and the applicable step-four route cover a point in R. -/
structure RArchiveCover (a s : ℝ) : Prop where
  unit : ∃ slab ∈ unitRSlabs, slab.region.Mem a s
  three : ∃ slab ∈ threeRSlabs, slab.region.Mem a s
  parameterFour : ∃ slab ∈ parameterFourRSlabs, slab.region.Mem a s
  stepFour : (∃ c ∈ lowStepFourCells, c.Mem a s) ∨
    (∃ slab ∈ fourRSlabs1, slab.region.Mem a s) ∧ (∃ slab ∈ fourRSlabs2, slab.region.Mem a s)

/-- The X7 reduction and the signed survivor certificates prove the ramp in R. -/
theorem profile_le_x7_R (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a)
    (ha₁ : a ≤ (24 * s - 7) / 33) (ha₂ : a ≤ 27 / 250) (hsli : (4 * s - 1) / 8 ≤ a)
    (hred : ∃ c ∈ x7ReduceCells, c.Mem a s) (hR : RArchiveCover a s) :
    P s ≤ (5 * s - 1) / 11 := by
  by_contra! hex
  obtain ⟨D, hp, hf, hab, hdvd⟩ := x7_exists_donor hP h420 hs₀ hs₁ ha₀ ha₁ ha₂ hsli hex hred
  have hcap := windowPairCap hP h420 hs₀ hs₁ hex (by linarith)
  have ha : 1 / 11 ≤ a := by linarith
  have htype := of_decide_eq_true (List.all_eq_true.mp x7SurvivorOK _ (packingType_mem D.toPrefixDonor hab))
  rcases htype with htype | htype
  · obtain ⟨c, hcr, hc⟩ := hred
    rw [← x7ReduceArchive_cells] at hcr
    obtain ⟨strip, -, rfl⟩ := List.mem_map.mp hcr
    exact x7_false_of_strip hP h420 hcap ha (by linarith) hs₁ hex D.toPrefixDonor
      hdvd hp hf D.span_hi strip htype hc
  simp only [x7Survivors, List.mem_cons, List.not_mem_nil, or_false, packingType, X7Type.mk.injEq] at htype
  have hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆
      Finset.Icc (leastPositive (S n)) (D.top n) ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = D.d :=
    (D.members.and D.step_const).mono fun _ h => ⟨h.1.2.2, h.2⟩
  rcases htype with ⟨hd, hk, hr⟩ | ⟨hd, hk, hr⟩ | ⟨hd, hk, hr⟩ |
    ⟨hd, hk, hr⟩ | ⟨hd, hk, hr⟩ | ⟨hd, hk, hr⟩
  · have hw := D.span_hi
    norm_num [hd, hk] at hw
    exact hex.not_ge (profile_le_on_unit_R hP h420 ha hs₁ D.toPrefixDonor hd hk hp
      (sub_le_iff_le_add.mpr hw) hR.unit)
  · have hw := D.span_hi
    norm_num [hd, hk] at hw
    exact hex.not_ge (profile_le_on_three_R hP h420 ha hs₁ hsli D.toPrefixDonor hd hk hp (sub_le_iff_le_add.mpr hw)
      D.top_limit (hdata.mono fun _ h => ⟨h.1, h.2.trans hd⟩) hR.three)
  · exact hex.not_ge (profile_le_on_parameterFour_R hP h420 ha hs₁ hsli D hd hk hp hR.parameterFour)
  all_goals
    rcases hR.stepFour with hlo | ⟨h₁, h₂⟩
    · exact lowStepFour_false_on_cells hP h420 hs₁ D.toPrefixDonor hd hk hp hf hlo
    · have hw := D.span_hi
      norm_num [hd, hk] at hw
      exact hex.not_ge (profile_le_on_four_archived_R hP h420 ha hs₁ hsli D.toPrefixDonor hd hk hp
        (sub_le_iff_le_add.mpr hw)
        D.top_limit hdata (by omega) (fun _ => h₁) (fun _ => h₂))

end Erdos361.Row24
