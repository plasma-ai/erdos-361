module

public import Erdos361.Certificates.Row3Gap.Sound
public import Erdos361.UpperBound.Rows.Row3.MeshOrders
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row3.Mesh
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 3: the ascending mesh in the middle gap

The mesh is measured in units of the actual least member. Its
upper edge is at least `67/220` in physical units. The short first bin starts
at the least scale, the remaining bins have constant width, and each split
uses the actual stabilizer index of its projected power.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row3

open Shared
open Certificates.Row3Gap
open Certificates.Row3Lower (cut goal)

/-- The physical cutoff of the mesh edge at least scale `a`. -/
noncomputable def gapCutoff (L : Cell) (a : ℝ) (i : ℕ) : ℝ := (edge L i : ℝ) * a

noncomputable def gapBin (L : Cell) (P : ℝ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  P (gapCutoff L a (i + 1)) / a - P (gapCutoff L a i) / a

/-- The physical information supplied by a branch of the checked tree. -/
def GapPowerHolds (L : Cell) (P : ℝ → ℝ) (a : ℝ) (choice : Certificates.Row3Lower.Power × Bool) : Prop :=
  let w := choice.1
  let Y : ℝ := w.period * a
  let t := gapCutoff L a (w.index + 1)
  if choice.2 then
    ∃ e c : ℕ, FixedMeshDensity P Y t w.arity e c
  else
    (w.arity : ℝ) * windowMass P Y t ≤ Y ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ w.arity → (k : ℝ) * windowMass P Y t ≤ windowMass P Y (k * t)

/-- The selected rows of a certificate tree must hold in its physical bins. -/
def GapRowsHold (L : Cell) (T : Tree) (P : ℝ → ℝ) (a : ℝ) : Prop :=
  T.rowsHold (fun cs r => (∀ c ∈ cs, GapPowerHolds L P a c) →
    rowValue L (gapBin L P a) r ≤ (r.cap : ℝ)) []

private theorem edge_cast (L : Cell) (i : ℕ) :
    (edge L i : ℝ) = (cut : ℝ) / (L.lo : ℝ) - ((L.size : ℝ) - i) / L.mesh := by
  simp only [edge, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]

/-- Mesh cutoffs increase with the edge index. -/
theorem gapCutoff_mono (L : Cell) {a : ℝ} (ha : 0 ≤ a) : Monotone (gapCutoff L a) := by
  intro i j hij
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold gapCutoff
  rw [edge_cast, edge_cast]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (div_le_div_of_nonneg_right (sub_le_sub_left h _) (Nat.cast_nonneg _)) _) ha

private theorem gapCutoff_step (L : Cell) (a : ℝ) (hm : L.mesh ≠ 0) (i p : ℕ) :
    gapCutoff L a (i + p * L.mesh) = gapCutoff L a i + p * a := by
  have hm' : (L.mesh : ℝ) ≠ 0 := by exact_mod_cast hm
  have h : ((L.size : ℝ) - ((i : ℝ) + p * L.mesh)) / L.mesh =
      ((L.size : ℝ) - i) / L.mesh - p := by
    field_simp; ring
  simp only [gapCutoff, edge_cast, Nat.cast_add, Nat.cast_mul]
  rw [h]
  ring

/-- A checked grid starts at or below the least scale and its first bin ends above it. -/
theorem gapCutoff_first {L : Cell} {a : ℝ} (hcell : cellOK L = true) (ha : 0 ≤ a) :
    gapCutoff L a 0 ≤ a ∧ a ≤ gapCutoff L a 1 := by
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hcell
  have h₀ : (edge L 0 : ℝ) ≤ 1 := by exact_mod_cast hcell.1.2
  have h₁ : (1 : ℝ) ≤ (edge L 1 : ℝ) := by exact_mod_cast hcell.2.le
  exact ⟨by simpa only [gapCutoff, one_mul] using mul_le_mul_of_nonneg_right h₀ ha,
    by simpa only [gapCutoff, one_mul] using mul_le_mul_of_nonneg_right h₁ ha⟩

/-- The site cap in units of the least member, including the short first bin. -/
theorem gapBin_le_site {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) {L : Cell} (hcell : cellOK L = true) (x : ℕ) :
    gapBin L P a x ≤ (siteCap L x : ℝ) := by
  have hmono := gapCutoff_mono L ha.le
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hcut₁ := (gapCutoff_first hcell ha.le).2
  let u := max a (gapCutoff L a x)
  have hu : u ≤ gapCutoff L a (x + 1) := max_le
    (hcut₁.trans (hmono (by omega))) (hmono (Nat.le_succ x))
  have hPu : P u = P (gapCutoff L a x) := by
    rcases le_total a (gapCutoff L a x) with h | h
    · rw [show u = gapCutoff L a x from max_eq_right h]
    · rw [show u = a from max_eq_left h, hzero a le_rfl, hzero _ h]
  have hwidth : (siteCap L x : ℝ) * a = gapCutoff L a (x + 1) - u := by
    simp only [siteCap, Rat.cast_sub, Rat.cast_max, Rat.cast_one, sub_mul,
      max_mul_of_nonneg _ _ ha.le, one_mul, u, gapCutoff]
  rw [gapBin, ← sub_div, div_le_iff₀ ha, hwidth, ← hPu]
  exact profile_sub_le hP.toIsProfile hu

private theorem sum_gapBin_range (L : Cell) (P : ℝ → ℝ) (a : ℝ) (j : ℕ) :
    (∑ x ∈ Finset.range j, gapBin L P a x) =
      P (gapCutoff L a j) / a - P (gapCutoff L a 0) / a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, gapBin]
    ring

/-- Consecutive bins of a mesh window carry the physical window mass. The cutoff at the scale
of the least member absorbs any part of that window extending below the grid. -/
theorem gapWindow_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) {L : Cell} (hcell : cellOK L = true) (i p : ℕ) :
    (∑ x ∈ Finset.Ico (i + 1 - p * L.mesh) (i + 1), gapBin L P a x) =
      windowMass P (p * a) (gapCutoff L a (i + 1)) / a := by
  have hcut₀ := (gapCutoff_first hcell ha.le).1
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hcell
  have hm : L.mesh ≠ 0 := Nat.ne_of_gt hcell.1.1.1.2
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  rw [Finset.sum_Ico_eq_sub _ (Nat.sub_le _ _), sum_gapBin_range, sum_gapBin_range,
    windowMass, sub_div]
  have hbottom : P (gapCutoff L a (i + 1 - p * L.mesh)) = P (gapCutoff L a (i + 1) - p * a) := by
    by_cases hp : p * L.mesh ≤ i + 1
    · have h := gapCutoff_step L a hm (i + 1 - p * L.mesh) p
      rw [Nat.sub_add_cancel hp] at h
      rw [show gapCutoff L a (i + 1 - p * L.mesh) = gapCutoff L a (i + 1) - p * a by linarith]
    · rw [show i + 1 - p * L.mesh = 0 by omega, hzero _ hcut₀, hzero _ ?_]
      have h := gapCutoff_mono L ha.le (show i + 1 ≤ 0 + p * L.mesh by omega)
      rw [gapCutoff_step L a hm] at h
      linarith
  rw [hbottom]
  ring

/-- Translation by the actual least member bounds an earlier bin by its translate. -/
theorem gapBin_translate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) {L : Cell} (hcell : cellOK L = true)
    {i : ℕ} (hi : L.mesh ≤ i) : gapBin L P a (i - L.mesh) ≤ gapBin L P a i := by
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hcell
  have hm : L.mesh ≠ 0 := Nat.ne_of_gt hcell.1.1.1.2
  have hZ := (windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)).1
    (gapCutoff_mono L ha.le (Nat.le_succ i))
  have h₀ := gapCutoff_step L a hm (i - L.mesh) 1
  have h₁ := gapCutoff_step L a hm (i - L.mesh + 1) 1
  simp only [Nat.cast_one, one_mul, Nat.sub_add_cancel hi] at h₀
  simp only [Nat.cast_one, one_mul, show i - L.mesh + 1 + L.mesh = i + 1 by omega] at h₁
  rw [windowMass, windowMass,
    show gapCutoff L a i - a = gapCutoff L a (i - L.mesh) by linarith,
    show gapCutoff L a (i + 1) - a = gapCutoff L a (i - L.mesh + 1) by linarith] at hZ
  simp only [gapBin, ← sub_div]
  rw [div_le_div_iff_of_pos_right ha]
  linarith

/-- Interpret a checked gap cell once its selected rows have been proved for the standing profile. -/
theorem profile_le_gap_cell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    {L : Cell} {T : Tree} (hcell : cellOK L = true) (htree : treeOK L T = true)
    (hlo : (L.lo : ℝ) ≤ a) (hhi : a ≤ (L.hi : ℝ))
    (hrows : GapRowsHold L T P a) :
    P (67 / 220) ≤ 3 / 55 := by
  have hc := hcell
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hmin, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  have hloPos : 0 < (L.lo : ℝ) := by
    have h : 0 < L.lo := lt_of_lt_of_le (by norm_num) hmin
    exact_mod_cast h
  have ha := hloPos.trans_le hlo
  have hhiPos := ha.trans_le hhi
  have hnloa : (nlo L : ℝ) * a ≤ 1 := by
    rw [nlo, Rat.cast_div, Rat.cast_one, div_mul_eq_mul_div, one_mul, div_le_one hhiPos]
    exact hhi
  have hmono := gapCutoff_mono L ha.le
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  obtain ⟨hcut₀, hcut₁⟩ := gapCutoff_first hcell ha.le
  have hnonneg (x : ℕ) : 0 ≤ gapBin L P a x := by
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (profile_monotone hP.toIsProfile (hmono (Nat.le_succ x))) ha.le)
  have hcase (w : Certificates.Row3Lower.Power) (hw : powerOK L w = true) :
      GapPowerHolds L P a (w, true) ∨ GapPowerHolds L P a (w, false) := by
    simp only [powerOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨-, hp⟩, -⟩, hh⟩, hbudget⟩ := hw
    have ht : 0 ≤ gapCutoff L a (w.index + 1) :=
      ha.le.trans (hcut₁.trans (hmono (by omega)))
    have hb : (w.arity : ℝ) * gapCutoff L a (w.index + 1) ≤ 1 + w.period * a := by
      have h := (Rat.cast_le (K := ℝ)).mpr hbudget
      push_cast at h
      unfold gapCutoff
      nlinarith only [mul_le_mul_of_nonneg_right h ha.le, hnloa]
    simpa only [GapPowerHolds, Prod.fst, Prod.snd, eq_self, ite_true, Bool.false_eq_true, ite_false] using
      mesh_power_cases hP (mesh_period hP ha hp) h60060 (by omega) ht hb
  have hsum := tree_sound htree (gapBin L P a) (fun x _ => hnonneg x)
    (fun x _ => gapBin_le_site hP ha hcell x)
    (GapPowerHolds L P a) hcase hrows (by simp)
  rw [show (∑ x ∈ Finset.range L.size, gapBin L P a x) = P (gapCutoff L a L.size) / a by
    rw [sum_gapBin_range, hzero _ hcut₀, zero_div, sub_zero]] at hsum
  have htop : (cut : ℝ) ≤ gapCutoff L a L.size := by
    rw [gapCutoff, edge_cast, sub_self, zero_div, sub_zero, div_mul_eq_mul_div]
    exact (le_div_iff₀ hloPos).2 (mul_le_mul_of_nonneg_left hlo (by norm_num [cut]))
  have hbound : P (cut : ℝ) ≤ (goal : ℝ) := calc
    P (cut : ℝ) ≤ P (gapCutoff L a L.size) := profile_monotone hP.toIsProfile htop
    _ ≤ (goal : ℝ) * ((nlo L : ℝ) * a) := by
      simpa only [mul_assoc] using (div_le_iff₀ ha).mp hsum
    _ ≤ (goal : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hnloa (by norm_num [goal] : 0 ≤ (goal : ℝ))
  norm_num [cut, goal] at hbound
  exact hbound

/-- A checked cover and the interpretation of its selected rows give the missing scale bound. -/
theorem scaledPrefixBound_of_gap_cells {left : ℚ} (records : List (Cell × Tree))
    (hcheck : records.all (fun r => cellOK r.1 && treeOK r.1 r.2) = true)
    (hcover : chainOK (4283 / 100000) left (records.map Prod.fst) = true)
    (hrows : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ)
      (L : Cell) (T : Tree), (L, T) ∈ records → StandingProfile U S P a →
      (∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) →
      3 / 55 < P (67 / 220) → (L.lo : ℝ) ≤ a → a ≤ (L.hi : ℝ) → GapRowsHold L T P a) :
    ScaledPrefixBound 60060 (67 / 220) (3 / 55) (left : ℝ) (4283 / 100000) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hlo hhi hex
  have hne : records.map Prod.fst ≠ [] := by
    intro hnil
    rw [hnil] at hcover
    norm_num [chainOK] at hcover
    have hleft : (4283 / 100000 : ℝ) ≤ (left : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hcover
    exact mesh_false hP (hS.mono fun _ h => h.1) hex
      (Or.inr ⟨hleft.trans hlo, hhi.trans (by norm_num)⟩)
  obtain ⟨L, hL, h₀, h₁⟩ := chain_cover _ _ hcover
    hlo (by push_cast; exact hhi) hne
  obtain ⟨⟨L', T⟩, hmem, heq⟩ := List.mem_map.mp hL
  change L' = L at heq
  subst L'
  have h := List.all_eq_true.mp hcheck (L, T) hmem
  simp only [Bool.and_eq_true] at h
  have h60060 := hS.mono fun _ hn => hn.1
  exact hex.not_ge (profile_le_gap_cell hP h60060 h.1 h.2 h₀ h₁
    (hrows U S P a L T hmem hP hS hex h₀ h₁))

end Erdos361.Row3
