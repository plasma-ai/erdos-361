module

public import Erdos361.Certificates.Row24UpperPacking.Sound
public import Erdos361.UpperBound.Rows.Row24.UpperPackingModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical interpretation of ordinary upper packing programs -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Point Form least cutoff mass ramp)
open Erdos361.Row24 (UpperPackingBranch UpperPackingDeficit UpperPackingArm OrdinaryUpperPackingBranch
  upperPackingDeficitAt packingTrim packingTrimCost)

variable {a s u b₀ : ℝ}

def packingPoint (a s u : ℝ) : Point := ⟨a, s, u, 0⟩

@[simp] private theorem packingPoint_a : (packingPoint a s u).a = a := rfl
@[simp] private theorem packingPoint_s : (packingPoint a s u).s = s := rfl
@[simp] private theorem packingPoint_p : (packingPoint a s u).p = u := rfl

@[simp] theorem span_val : span.val (packingPoint a s u) = s - 4 * a := by
  norm_num [span, packingPoint]

@[simp] private theorem floor_val : floor.val (packingPoint a s u) = (5 * s - 1) / 11 - a := by
  simp [floor, packingPoint]

@[simp] private theorem beta_val : beta.val (packingPoint a s u) = (24 * s - 7) / 33 := by
  norm_num [beta, packingPoint, Form.val]
  ring

@[simp] theorem gap_val : gap.val (packingPoint a s u) =
    (5 * s - 1) / 11 - (24 * s - 7) / 33 := by simp [gap]

@[simp] private theorem shell_val : shell.val (packingPoint a s u) = 1 / 9 - (5 * s - 1) / 11 := by
  norm_num [shell, packingPoint]

@[simp] private theorem trimRaw_val : trimRaw.val (packingPoint a s u) = 3 * s - 1 - 3 * a := by
  norm_num [trimRaw, packingPoint]
  ring

theorem mem_orders {e : ℕ} : e ∈ orders ↔ e ∈ repeatOrders 420 := by
  have hb : (!(420 % e == 0)) = true ↔ ¬ e ∣ 420 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    cases h : Nat.beq (420 % e) 0
    · simp [Nat.ne_of_beq_eq_false h]
    · simp [Nat.eq_of_beq_eq_true h]
  simp only [orders, repeatOrders, List.mem_filter, List.mem_range'_1, Finset.mem_filter,
    Finset.mem_Icc, hb]
  omega

private theorem deficit_form {d : ℝ} (hd : UpperPackingDeficit s a u d) :
    ∃ f ∈ deficitArms, f.val (packingPoint a s u) = d := by
  rcases hd with rfl | rfl | ⟨e, he, rfl⟩
  · exact ⟨_, List.mem_cons_self, by simp⟩
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    norm_num [repeatLargeDeficit]
    ring
  · refine ⟨deficit e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨e, mem_orders.mpr he, rfl⟩)), ?_⟩
    have hr : shortRank e = repeatRank e := rfl
    simp only [deficit, Row24Signed.Form.val_smul, Row24Signed.Form.val_sub, span_val,
      Row24Signed.val_mass, packingPoint_p, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_natCast, hr, upperPackingDeficitAt]
    ring

theorem upper_form {f : ℝ}
    (hf : UpperPackingArm s a u ((24 * s - 7) / 33) ((5 * s - 1) / 11) f) :
    ∃ entry ∈ upperArms, entry.1.val (packingPoint a s u) = f ∧
      ∀ g ∈ entry.2.toList, 0 ≤ g.val (packingPoint a s u) := by
  rcases hf with rfl | ⟨e, he, k, hk, hr, hj, hu, rfl⟩
  · exact ⟨_, List.mem_cons_self, by simp [packingPoint], by simp⟩
  have hrange := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
  have hh : halfCount e = Erdos361.halfCount e := by simp [halfCount, Erdos361.halfCount, Nat.even_iff]
  have hm : k ∈ (List.range' 1 8).filter (fun k =>
      decide (4 * k + halfCount e ≤ e + 2 ∧ 1 ≤ donorRank e k)) := by
    have hpos : 1 ≤ Erdos361.halfCount e := by unfold Erdos361.halfCount; split_ifs <;> omega
    simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq, hh, donorRank]
    exact ⟨by omega, hr, hj⟩
  refine ⟨_, List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨e, mem_orders.mpr he, List.mem_map.mpr ⟨k, hm, rfl⟩⟩), ?_, ?_⟩
  · simp only [Row24Signed.Form.val_add, Row24Signed.Form.val_smul, Row24Signed.val_least,
      Row24Signed.val_mass, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat,
      packingPoint_a, packingPoint_p]
    ring
  · simp only [Option.toList_some, List.mem_singleton, forall_eq, Row24Signed.Form.val_sub,
      Row24Signed.Form.val_smul, span_val, gap_val, Row24Signed.val_mass, Rat.cast_div, Rat.cast_natCast, packingPoint_p]
    change u ≤ (donorRank e k : ℝ) * (s - 4 * a - ((5 * s - 1) / 11 - (24 * s - 7) / 33)) / e at hu
    linear_combination hu

theorem branch_form_options {unitOK stepOK : Prop}
    (h : UpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) u unitOK stepOK b₀) :
    ∃ b ∈ ordinaryBranches, b.top.val (packingPoint a s u) = b₀ ∧
      (∀ g ∈ b.caps, u ≤ g.val (packingPoint a s u)) ∧
      (b.unit = true → unitOK) ∧ (b.stepTwo = true → stepOK) := by
  have hunit (valid : unitOK) {cap : Form} (hc : cap ∈ anchorCaps)
      (hu : u ≤ cap.val (packingPoint a s u))
      (h9 : u ≤ (1 - 9 * a - 7 * ((5 * s - 1) / 11 - (24 * s - 7) / 33)) / 9)
      (h10 : u ≤ (26 * a - 5 / 2) / 9) :
      ∃ b ∈ ordinaryBranches, b.top.val (packingPoint a s u) =
        a + u + ((5 * s - 1) / 11 - (24 * s - 7) / 33) ∧
        (∀ g ∈ b.caps, u ≤ g.val (packingPoint a s u)) ∧
        (b.unit = true → unitOK) ∧ (b.stepTwo = true → stepOK) := by
    refine ⟨⟨cap :: unitCaps, (least.add mass).add gap, true, false⟩,
      List.mem_append_left _ (List.mem_map.mpr ⟨cap, hc, rfl⟩), by simp, ?_, fun _ => valid, by simp⟩
    simp only [unitCaps, List.mem_cons, List.not_mem_nil, or_false]
    intro g hg
    rcases hg with rfl | rfl | rfl
    · exact hu
    · norm_num
      linarith
    · norm_num
      linarith
  cases h with
  | wide hu =>
    refine ⟨⟨[span.smul (1 / 4)], least.add (mass.smul 4), false, false⟩,
      List.mem_append_right _ (by simp), ?_, ?_, by simp, by simp⟩
    · norm_num
    · simp only [List.mem_singleton, forall_eq]
      norm_num
      linarith
  | unitTwo hu h9 =>
    refine ⟨⟨[span.smul (1 / 2), ((Form.const 1).sub (least.smul 9)).smul (1 / 16)],
      least.add (mass.smul 2), false, false⟩, List.mem_append_right _ (by simp), ?_, ?_, by simp, by simp⟩
    · norm_num
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> norm_num <;> linarith
  | unitThreeLeft hu h9 =>
    refine ⟨⟨[span.smul (1 / 3), (((least.smul 9).add (span.smul 6)).sub (.const 1)).smul (1 / 12)],
      (((Form.const 1).sub (least.smul 3)).add (mass.smul 12)).smul (1 / 6), false, false⟩,
      List.mem_append_right _ (by simp), ?_, ?_, by simp, by simp⟩
    · norm_num
      ring
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> norm_num <;> linarith
  | unitThreeRight hu h9 =>
    refine ⟨⟨[span.smul (1 / 3), ((Form.const 1).sub (least.smul 9)).smul (1 / 21)],
      least.add (mass.smul 3), false, false⟩, List.mem_append_right _ (by simp), ?_, ?_, by simp, by simp⟩
    · norm_num
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> norm_num <;> linarith
  | stepTwo valid hu h8 h10 =>
    refine ⟨⟨[(span.sub gap).smul (1 / 2), (((Form.const 1).sub (least.smul 8)).sub (gap.smul 6)).smul (1 / 16),
      ((least.smul 22).sub (.const 2)).smul (1 / 16)], (least.add (mass.smul 2)).add gap, false, true⟩,
      List.mem_append_right _ (by simp), ?_, ?_, by simp, fun _ => valid⟩
    · norm_num
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> norm_num <;> linarith
  | unitOne valid h9 h10 hu =>
    rcases hu with hu | hu | hu
    · exact hunit valid (cap := (((cutoff.add shell).sub (least.smul 4)).sub (gap.smul 2)).smul (1 / 4))
        (by simp [anchorCaps]) (by norm_num; linarith) h9 h10
    · exact hunit valid (cap := (((least.smul 10).add (.const 2)).sub (((Form.const (4 / 9)).sub shell).smul 7)).smul (1 / 18))
        (by simp [anchorCaps]) (by norm_num; linarith) h9 h10
    · exact hunit valid (cap := shell.smul (1 / 4)) (by simp [anchorCaps])
        (by norm_num; linarith) h9 h10

theorem branch_form
    (h : OrdinaryUpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) u b₀) :
    ∃ b ∈ ordinaryBranches, b.top.val (packingPoint a s u) = b₀ ∧
      ∀ g ∈ b.caps, u ≤ g.val (packingPoint a s u) := by
  obtain ⟨b, hb, htop, hcaps, _, _⟩ := branch_form_options h
  exact ⟨b, hb, htop, hcaps⟩

/-- Membership in the affine left and right edges of a packing cell. -/
def Cell.Contains (c : Cell) (a s : ℝ) : Prop :=
  ∀ g ∈ c.trapezoidRows, 0 ≤ g.val (packingPoint a s 0)

/-- Trapezoid constraints do not use the donor mass. -/
theorem Cell.contains_rows {c : Cell} (hc : c.Contains a s) :
    ∀ g ∈ c.trapezoidRows, 0 ≤ g.val (packingPoint a s u) := by
  intro g hg
  have h := hc g hg
  simp only [Cell.trapezoidRows, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simpa [packingPoint] using h

/-- A checked ordinary program bank bounds every packing score, including
all three trim pieces. The ordinary corner cells retain all unit-donor arms. -/
theorem score_of_program_arms {c : Cell} {d f : ℝ}
    {deficits : List Form} {uppers : List (Form × Option Form)}
    (hsound : ∀ p ∈ c.branches.flatMap (programsForArms c deficits uppers),
      (∀ g ∈ p.constraints, 0 ≤ g.val (packingPoint a s u)) → 0 ≤ p.goal.val (packingPoint a s u))
    (hdeficit : ∃ δ ∈ deficits, d ≤ δ.val (packingPoint a s u))
    (hupper : ∃ entry ∈ uppers, f ≤ entry.1.val (packingPoint a s u) ∧
      ∀ g ∈ entry.2.toList, 0 ≤ g.val (packingPoint a s u))
    (hbox : c.Contains a s)
    (htrim : if c.zeroTrim then 3 * s - 1 - 3 * a ≤ 0 else 0 ≤ 3 * s - 1 - 3 * a)
    (hu : (5 * s - 1) / 11 - a ≤ u)
    (hb : UpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) u
      (c.unitSurplus = true ∨ d = 0 ∧ f = a) (c.parity = false) b₀)
    :
    13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b₀ ≤ (5 * s - 1) / 11 := by
  obtain ⟨b, hbmem, hbval, hcaps, hunit, hstep⟩ := branch_form_options hb
  have hbselected : b ∈ c.branches := by
    refine List.mem_filter.mpr ⟨hbmem, ?_⟩
    by_cases h : b.stepTwo = true
    · simp [h, hstep h]
    · simp [Bool.eq_false_of_not_eq_true h]
  have forms :
      ∃ δ ∈ (if b.unit && !c.unitSurplus then [.const 0] else deficits),
        ∃ entry ∈ (if b.unit && !c.unitSurplus then [(least, none)] else uppers),
          d ≤ δ.val (packingPoint a s u) ∧ f ≤ entry.1.val (packingPoint a s u) ∧
          ∀ g ∈ entry.2.toList, 0 ≤ g.val (packingPoint a s u) := by
    by_cases h : (b.unit && !c.unitSurplus) = true
    · obtain ⟨hbu, hsur⟩ := Bool.and_eq_true_iff.mp h
      have hu' : c.unitSurplus ≠ true := fun h' => by simp [h'] at hsur
      obtain ⟨rfl, rfl⟩ := (hunit hbu).resolve_left hu'
      simp [h, packingPoint]
    · obtain ⟨δ, hδ, hδval⟩ := hdeficit
      obtain ⟨entry, he, heval, hrows⟩ := hupper
      simpa [h] using
        (show ∃ δ ∈ deficits, ∃ entry ∈ uppers,
          d ≤ δ.val (packingPoint a s u) ∧ f ≤ entry.1.val (packingPoint a s u) ∧
          ∀ g ∈ entry.2.toList, 0 ≤ g.val (packingPoint a s u) from
          ⟨δ, hδ, entry, he, hδval, heval, hrows⟩)
  obtain ⟨δ, hδmem, ⟨up, extra⟩, hupmem, hδval, hupval, hrows⟩ := forms
  have hbase : ∀ g ∈ branchBase c b, 0 ≤ g.val (packingPoint a s u) := by
    intro g hg
    simp only [branchBase, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hg
    rcases hg with hg | rfl | rfl | hg
    · exact c.contains_rows hbox _ hg
    · simpa using sub_nonneg.mpr hu
    · cases hc : c.zeroTrim
      · have h : 0 ≤ 3 * s - 1 - 3 * a := by simpa [hc] using htrim
        simpa [hc] using h
      · have h : 3 * s - 1 - 3 * a ≤ 0 := by simpa [hc] using htrim
        simpa [hc] using sub_nonneg.mpr h
    · obtain ⟨cap, hcap, rfl⟩ := List.mem_map.mp hg
      simpa using sub_nonneg.mpr (hcaps cap hcap)
  have hcost (arm tr : Form) (ht : (arm, tr) ∈ trimArms c b) (harm : 0 ≤ arm.val (packingPoint a s u)) :
      13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + tr.val (packingPoint a s u) ≤ (5 * s - 1) / 11 := by
    let p : Program := ⟨branchBase c b ++ extra.toList ++ [arm], packingGoal δ up tr⟩
    have hpmem : p ∈ c.branches.flatMap (programsForArms c deficits uppers) := by
      apply List.mem_flatMap.mpr
      refine ⟨b, hbselected, ?_⟩
      unfold programsForArms
      exact List.mem_flatMap.mpr ⟨δ, hδmem,
        List.mem_flatMap.mpr ⟨(up, extra), hupmem, List.mem_map.mpr ⟨(arm, tr), ht, rfl⟩⟩⟩
    have hp := hsound p hpmem (by
      intro g hg
      simp only [p, List.mem_append, List.mem_singleton, or_assoc] at hg
      rcases hg with hg | hg | rfl
      · exact hbase _ hg
      · exact hrows _ hg
      · exact harm)
    norm_num [p, packingGoal, Row24Signed.Form.val_sum] at hp
    linarith [hδval, hupval]
  have hcenter : (branchCenter b).val (packingPoint a s u) = (b₀ - (1 - 2 * s)) / 2 := by
    norm_num [branchCenter, hbval]
    ring
  have hε : c.trim.val (packingPoint a s u) = packingTrim s a := by
    rcases hc : c.zeroTrim <;> simp only [hc, Bool.false_eq_true, ite_false, ite_true] at htrim
    · rw [Cell.trim, ite_eq_right (by simp [hc]), trimRaw_val, packingTrim, max_eq_right htrim]
    · rw [Cell.trim, ite_eq_left (by simp [hc]), Row24Signed.Form.val_const, Rat.cast_zero, packingTrim,
        max_eq_left htrim]
  by_cases hc : 0 ≤ (b₀ - (1 - 2 * s)) / 2
  · unfold packingTrimCost
    rw [ite_eq_left hc]
    have h₁ := hcost (branchCenter b) (c.trim.smul (1 / 2)) (by simp [trimArms])
      (by rwa [hcenter])
    have h₂ := hcost (branchCenter b) ((c.trim.smul (3 / 4)).sub (branchCenter b)) (by simp [trimArms])
      (by rwa [hcenter])
    norm_num [hε, hcenter] at h₁ h₂
    rcases le_total (packingTrim s a / 2) (3 * packingTrim s a / 4 - (b₀ - (1 - 2 * s)) / 2) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  · unfold packingTrimCost
    rw [ite_eq_right hc]
    have h := hcost ((Form.const 0).sub (branchCenter b)) (c.trim.smul (3 / 4)) (by simp [trimArms]) (by
      norm_num [hcenter]
      linarith)
    norm_num [hε] at h
    linarith

theorem score_of_selected_programs {c : Cell} {proofs : List FamilyProof} {d f : ℝ}
    (hw : c.checkFamilyProofs proofs = true)
    (hbox : c.Contains a s)
    (htrim : if c.zeroTrim then 3 * s - 1 - 3 * a ≤ 0 else 0 ≤ 3 * s - 1 - 3 * a)
    (hu : (5 * s - 1) / 11 - a ≤ u)
    (hb : UpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) u
      (c.unitSurplus = true ∨ d = 0 ∧ f = a) (c.parity = false) b₀)
    (hd : UpperPackingDeficit s a u d)
    (hf : UpperPackingArm s a u ((24 * s - 7) / 33) ((5 * s - 1) / 11) f) :
    13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b₀ ≤ (5 * s - 1) / 11 := by
  obtain ⟨δ, hδ, hδval⟩ := deficit_form hd
  obtain ⟨entry, he, heval, hrows⟩ := upper_form hf
  exact score_of_program_arms (fun _ hp hrows' => group_program_sound hw hp hrows')
    ⟨δ, hδ, hδval.ge⟩ ⟨entry, he, heval.ge, hrows⟩ hbox htrim hu hb

/-- The corner's unrestricted options use the same grouped certificate soundness. -/
theorem score_of_programs {c : Cell} {proofs : List FamilyProof} {d f : ℝ}
    (hw : c.checkFamilyProofs proofs = true) (hunit : c.unitSurplus = true) (hparity : c.parity = false)
    (hbox : c.Contains a s)
    (htrim : if c.zeroTrim then 3 * s - 1 - 3 * a ≤ 0 else 0 ≤ 3 * s - 1 - 3 * a)
    (hu : (5 * s - 1) / 11 - a ≤ u)
    (hb : OrdinaryUpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) u b₀)
    (hd : UpperPackingDeficit s a u d)
    (hf : UpperPackingArm s a u ((24 * s - 7) / 33) ((5 * s - 1) / 11) f) :
    13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b₀ ≤ (5 * s - 1) / 11 :=
  score_of_selected_programs hw hbox htrim hu
    (hb.mapOptions (fun _ => Or.inl hunit) (fun _ => hparity)) hd hf

end Erdos361.Certificates.Row24UpperPacking
