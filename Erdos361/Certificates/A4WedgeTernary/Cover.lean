module

public import Erdos361.Certificates.A4WedgeTernary.Root
import Erdos361.Certificates.A4WedgeTernary.Tree
import Erdos361.Certificates.Cert11A.Sound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certificate 11.A covers the ternary points of the wedge

Clipping a box keeps every ternary point in it, and the split tree of `tree_ok` covers those
points of the wedge by its leaves, each with a passing certificate of the labeled phase-path
checker.
-/

@[expose] public section

namespace Erdos361.Certificates.A4WedgeTernary

open Wedge

/-- The ternary points on the wedge `7/60 ≤ a ≤ 23/196`: `a + 3c₀ ≤ β` and
`2a + 4β + 6c₀ ≤ 1`. -/
def TernaryPoint (a β : ℝ) : Prop :=
  7 / 60 ≤ a ∧ a ≤ 23 / 196 ∧ a + 3 * (minMass : ℝ) ≤ β ∧ 2 * a + 4 * β + 6 * (minMass : ℝ) ≤ 1

private def Contains (B : Box) (a β : ℝ) : Prop :=
  (B.a0 : ℝ) ≤ a ∧ a ≤ B.a1 ∧ (B.b0 : ℝ) ≤ β ∧ β ≤ B.b1

/-- The clip range keeps every ternary point whose `a` lies above `a₀`. -/
private theorem clip_cover {a β : ℝ} (h : TernaryPoint a β) {a0 : ℚ} (ha0 : (a0 : ℝ) ≤ a) :
    ((Cert11A.clip a0).1 : ℝ) ≤ β ∧ β ≤ (Cert11A.clip a0).2 := by
  obtain ⟨_, _, h₁, h₂⟩ := h
  simp only [Cert11A.clip]
  push_cast
  constructor <;> linarith

private theorem clipped_contains {B : Box} {a β : ℝ} (h : TernaryPoint a β)
    (hB : Contains B a β) : Contains (Cert11A.clipped B) a β := by
  obtain ⟨ha0, ha1, hb0, hb1⟩ := hB
  obtain ⟨hlo, hhi⟩ := clip_cover h ha0
  exact ⟨ha0, ha1, by simpa only [Cert11A.clipped, Rat.cast_max] using max_le hb0 hlo,
    by simpa only [Cert11A.clipped, Rat.cast_min] using le_min hb1 hhi⟩

private theorem half_a_contains {B : Box} {a β : ℝ} (hB : Contains B a β) :
    Contains (B.half .A) a β ∨ Contains (B.half .a) a β := by
  obtain ⟨ha0, ha1, hb0, hb1⟩ := hB
  rcases le_total a (((B.a0 + B.a1) / 2 : ℚ) : ℝ) with h | h
  · exact Or.inl ⟨ha0, h, hb0, hb1⟩
  · exact Or.inr ⟨h, ha1, hb0, hb1⟩

private theorem half_b_contains {B : Box} {a β : ℝ} (hB : Contains B a β) :
    Contains (B.half .B) a β ∨ Contains (B.half .b) a β := by
  obtain ⟨ha0, ha1, hb0, hb1⟩ := hB
  rcases le_total β (((B.b0 + B.b1) / 2 : ℚ) : ℝ) with h | h
  · exact Or.inl ⟨ha0, ha1, hb0, h⟩
  · exact Or.inr ⟨ha0, ha1, h, hb1⟩

private theorem cons_mem_of_mem_subpaths {d : Dir} {p : List Dir} {ps : List (List Dir)}
    (h : p ∈ subpaths d ps) : d :: p ∈ ps := by
  unfold subpaths at h
  obtain ⟨q, hq, hp⟩ := List.mem_filterMap.mp h
  cases q with
  | nil => simp at hp
  | cons e q =>
    change (if e = d then some q else none) = some p at hp
    split_ifs at hp with hd
    simpa only [hd, Option.some.inj hp] using hq

/-- The paths of a passing tree include a leaf containing the ternary point. -/
private theorem complete_cover {a β : ℝ} (h : TernaryPoint a β) {n : ℕ}
    {ps : List (List Dir)} (hc : complete n ps = true) {B : Box} (hB : Contains B a β) :
    ∃ p ∈ ps, Contains (Cert11A.descend B p) a β := by
  induction n generalizing ps B with
  | zero =>
    by_cases he : ps = [[]]
    · subst ps
      exact ⟨[], List.mem_cons_self, clipped_contains h hB⟩
    · simp only [complete.eq_2 ps he, Bool.false_eq_true] at hc
  | succ n ih =>
    by_cases he : ps = [[]]
    · subst ps
      exact ⟨[], List.mem_cons_self, clipped_contains h hB⟩
    · simp only [complete.eq_3 ps n he, Bool.or_eq_true, Bool.and_eq_true] at hc
      have hclip := clipped_contains h hB
      have down {d : Dir} (hd : complete n (subpaths d ps) = true)
          (hbox : Contains ((Cert11A.clipped B).half d) a β) :
          ∃ p ∈ ps, Contains (Cert11A.descend B p) a β := by
        obtain ⟨p, hp, hleaf⟩ := ih hd hbox
        exact ⟨d :: p, cons_mem_of_mem_subpaths hp, hleaf⟩
      rcases hc with ⟨⟨_, hA⟩, ha⟩ | ⟨⟨_, hB⟩, hb⟩
      · exact (half_a_contains hclip).elim (down hA) (down ha)
      · exact (half_b_contains hclip).elim (down hB) (down hb)

/-- **Certificate 11.A on the wedge.** Every ternary point of the wedge lies in a box whose
ternary phase-path bound is below `1/10`. -/
theorem ternary_cover {a β : ℝ} (h : TernaryPoint a β) :
    ∃ B : Box, (B.a0 : ℝ) ≤ a ∧ a ≤ B.a1 ∧ (B.b0 : ℝ) ≤ β ∧ β ≤ B.b1 ∧
      Cert11A.ternary.Below B (1 / 10) := by
  have hroot : Contains rootBox a β := by
    have ha0 : ((7 / 60 : ℚ) : ℝ) ≤ a := by push_cast; exact h.1
    have ha1 : a ≤ ((23 / 196 : ℚ) : ℝ) := by push_cast; exact h.2.1
    exact ⟨ha0, ha1, clip_cover h ha0⟩
  obtain ⟨ps, hcomplete, hleaves⟩ := tree_ok
  obtain ⟨p, hp, hbox⟩ := complete_cover h hcomplete hroot
  obtain ⟨hosts, windows, cuts, hc⟩ := hleaves p hp
  obtain ⟨ha0, ha1, hb0, hb1⟩ := hbox
  exact ⟨Cert11A.descend rootBox p, ha0, ha1, hb0, hb1, Cert11A.Path.certOK_sound hc⟩

end Erdos361.Certificates.A4WedgeTernary
