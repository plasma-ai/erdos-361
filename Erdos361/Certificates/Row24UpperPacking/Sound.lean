module

public import Erdos361.Certificates.Row24UpperPacking.Checker
public import Erdos361.Certificates.Row24Signed.Sound
import Mathlib.Tactic.NormNum

/-! # Soundness of the affine proof rows for upper packing -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Point Form witness_sound allGates_sound)

theorem Program.sound {p : Program} {w : Proof} {x : Point}
    (hw : p.check w = true) (hrows : ∀ f ∈ p.constraints, 0 ≤ f.val x) :
    0 ≤ p.goal.val x := by
  cases w with
  | bound w => exact witness_sound hw hrows
  | empty w =>
    have h := witness_sound (f := Form.const (-1)) hw hrows
    norm_num [Form.const, Form.val] at h

/-- Every checked program follows from its own physical assumptions. -/
theorem programs_sound {ps : List Program} {ws : List Proof} {x : Point}
    (h : checkPrograms ps ws = true) :
    ∀ p ∈ ps, (∀ f ∈ p.constraints, 0 ≤ f.val x) → 0 ≤ p.goal.val x := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    cases ws with
    | nil => simp [checkPrograms] at h
    | cons w ws =>
      simp only [checkPrograms, Bool.and_eq_true] at h
      intro q hq hrows
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Program.sound h.1 hrows
      · exact ih h.2 _ hq hrows

/-- One emptiness witness covers all deficit arms in a family. -/
theorem Family.sound {p : Family} {w : FamilyProof} {x : Point}
    (hw : p.check w = true) (hrows : ∀ f ∈ p.constraints, 0 ≤ f.val x) :
    ∀ f ∈ p.goals, 0 ≤ f.val x := by
  cases w with
  | bound w => exact allGates_sound hrows hw
  | empty w =>
    have h := witness_sound (f := Form.const (-1)) hw hrows
    norm_num [Form.const, Form.val] at h

theorem families_sound {ps : List Family} {ws : List FamilyProof} {x : Point}
    (h : checkFamilies ps ws = true) :
    ∀ p ∈ ps, (∀ f ∈ p.constraints, 0 ≤ f.val x) → ∀ f ∈ p.goals, 0 ≤ f.val x := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    cases ws with
    | nil => simp [checkFamilies] at h
    | cons w ws =>
      simp only [checkFamilies, Bool.and_eq_true] at h
      intro q hq hrows
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Family.sound h.1 hrows
      · exact ih h.2 _ hq hrows

theorem program_in_family {c : Cell} {p : Program} (hp : p ∈ c.programs) :
    ∃ q ∈ c.families, p.constraints = q.constraints ∧ p.goal ∈ q.goals := by
  change p ∈ c.branches.flatMap (programsFor c) at hp
  obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp hp
  unfold programsFor programsForArms at hp
  obtain ⟨d, hd, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨⟨up, extra⟩, hu, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨⟨arm, trim⟩, ht, rfl⟩ := List.mem_map.mp hp
  let q : Family := ⟨branchBase c b ++ extra.toList ++ [arm],
    (if b.unit && !c.unitSurplus then [.const 0] else deficitArms).map fun d => packingGoal d up trim⟩
  refine ⟨q, List.mem_flatMap.mpr ⟨b, hb, ?_⟩, rfl, List.mem_map.mpr ⟨d, hd, rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨(up, extra), hu, List.mem_map.mpr ⟨(arm, trim), ht, rfl⟩⟩

/-- The grouped checker implies every original program, with no repeated emptiness checks. -/
theorem group_program_sound {c : Cell} {ws : List FamilyProof} {x : Point}
    (h : c.checkFamilyProofs ws = true) {p : Program} (hp : p ∈ c.programs)
    (hrows : ∀ f ∈ p.constraints, 0 ≤ f.val x) : 0 ≤ p.goal.val x := by
  obtain ⟨q, hq, hsame, hgoal⟩ := program_in_family hp
  simp only [Cell.checkFamilyProofs, Bool.and_eq_true] at h
  apply families_sound h.2 q hq _ _ hgoal
  rwa [← hsame]

end Erdos361.Certificates.Row24UpperPacking
