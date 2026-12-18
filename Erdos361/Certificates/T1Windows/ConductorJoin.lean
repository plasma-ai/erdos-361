module

public import Erdos361.Certificates.T1Windows.Cover
public import Erdos361.Certificates.T1Conductor.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Matching ordinary-window strips with conductor ceilings -/

@[expose] public section

namespace Erdos361.Certificates.T1Windows

/-- Compare both literal fields to identify one of the named table values. -/
def sameLiteral (x y : NQ) : Bool := Nat.beq x.num y.num && Nat.beq x.denPred y.denPred

private theorem same_eq {x y : NQ} (h : sameLiteral x y = true) : x = y := by
  cases x; cases y
  simp only [sameLiteral, Bool.and_eq_true, Nat.beq_eq] at h
  cases h.1; cases h.2; rfl

/-- Each non-five height matches a gate of the specified order and both cutoff endpoints. -/
def matchesConductor (b : Strip) (ce : NQ × ℕ) : Bool :=
  let e := 5+2*ce.2
  if ce.2 = 0 then sameLiteral ce.1 b.left else
    (Nat.beq e 7 || Nat.beq e 9 || Nat.beq e 11 || Nat.beq e 13) &&
    (T1Conductor.gates e).any (fun g =>
      sameLiteral g.left b.left && sameLiteral g.cutoff b.right && sameLiteral g.ceiling ce.1)

/-- A chosen index has a conductor exclusion height at least one third. -/
def reachesThird (b : Strip) (i : ℕ) : Bool :=
  b.ceilings.zipIdx.any fun (C,j) => Nat.beq j i && (NQ.ofFrac 1 3).le C

/-- All literal table correspondences, and both small-minimum exclusions, hold. -/
theorem strip_joins_checked : strips.all
    (fun b => b.ceilings.zipIdx.all (matchesConductor b) && reachesThird b 1 && reachesThird b 2) = true := by
  decide +kernel

/-- Order five uses the actual left endpoint as its ceiling. Every other height occurs
in the conductor table at the same two cutoff endpoints. -/
theorem strip_conductor_rows {b : Strip} {ce : NQ × ℕ} (hb : b ∈ strips)
    (hce : ce ∈ b.ceilings.zipIdx) :
    (ce.2 = 0 ∧ ce.1 = b.left) ∨
    (T1Conductor.Supported (5+2*ce.2) ∧ ∃ g ∈ T1Conductor.gates (5+2*ce.2),
      g.left = b.left ∧ g.cutoff = b.right ∧ g.ceiling = ce.1) := by
  have h := List.all_eq_true.mp strip_joins_checked b hb
  simp only [Bool.and_eq_true] at h
  have h := List.all_eq_true.mp h.1.1 ce hce
  unfold matchesConductor at h
  split at h
  · exact Or.inl ⟨by assumption, same_eq h⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    obtain ⟨g,hg,hm⟩ := List.any_eq_true.mp h.2
    simp only [Bool.and_eq_true] at hm
    refine Or.inr ⟨?_, g, hg, same_eq hm.1.1, same_eq hm.1.2, same_eq hm.2⟩
    unfold T1Conductor.Supported
    tauto

private theorem third_height {b : Strip} {i : ℕ} (h : reachesThird b i = true) :
    ∃ C : NQ, (C,i) ∈ b.ceilings.zipIdx ∧ (1/3 : ℝ) ≤ C.val := by
  obtain ⟨⟨C,j⟩, hC, hj⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.beq_eq] at hj
  obtain ⟨rfl, hh⟩ := hj
  have hq := (NQ.le_iff _ _).mp hh
  norm_num [NQ.val_ofFrac] at hq
  exact ⟨C, hC, by simpa using (Rat.cast_le (K := ℝ)).mpr hq⟩

/-- The order-seven and order-nine heights on every strip are at least one third. -/
theorem smallCeilingRows {b : Strip} (hb : b ∈ strips) :
    ∃ C7 C9 : NQ, (C7,1) ∈ b.ceilings.zipIdx ∧ (C9,2) ∈ b.ceilings.zipIdx ∧
      (1/3 : ℝ) ≤ C7.val ∧ (1/3 : ℝ) ≤ C9.val := by
  have h := List.all_eq_true.mp strip_joins_checked b hb
  simp only [Bool.and_eq_true] at h
  obtain ⟨C7,h7,h7'⟩ := third_height h.1.2
  obtain ⟨C9,h9,h9'⟩ := third_height h.2
  exact ⟨C7,C9,h7,h9,h7',h9'⟩

/-- Every upper-range cutoff lies in one of the sixteen ordinary strips. -/
theorem exists_ordinary_strip {c : ℝ} (hl : 9/22 ≤ c) (hr : c ≤ 17/36) :
    ∃ b ∈ strips, (b.left.val : ℝ) ≤ c ∧ c ≤ b.right.val := by
  rcases ordinary_cover (a := 1/100) hl hr le_rfl (by norm_num) with h | ⟨b,hb,h₀,h₁,_⟩
  · linarith [h.1,h.2]
  · exact ⟨b,hb,h₀,h₁⟩

end Erdos361.Certificates.T1Windows
