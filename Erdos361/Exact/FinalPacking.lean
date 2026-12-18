module

public import Erdos361.Exact.FinalPackingLower
public import Erdos361.Exact.FinalPackingExceptional
public import Erdos361.UpperBound.Rows.Row24.X7Cover
import Erdos361.Exact.FinalPackingHigh
import Erdos361.Exact.FinalPackingNon
import Erdos361.Exact.FinalPackingWedge
import Mathlib.Tactic.Linarith

/-! # The remaining short prefixes in the lower packing region -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24Signed

/-- Only four combinations of step and growth parameter remain. The
step-four case requires a nonzero label and both signed covers. -/
def FinalPackingCases (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (s a : ℝ) : Prop :=
  (∃ c ∈ x7ReduceCells, c.Mem a s) ∧ RArchiveCover a s ∧
  (5 * s - 1) / 11 - a ≤ P (s - 3 * a) ∧ 0 < P (s - 3 * a) ∧
  ∃ D : PackingPrefix U S P a (s - 3 * a),
    ((D.d = 1 ∧ D.k = 1) ∨ (D.d = 1 ∧ D.k = 3) ∨ (D.d = 1 ∧ D.k = 4) ∨
      (D.d = 4 ∧ D.k = 1 ∧ D.r ≠ 0 ∧
        (∃ slab ∈ fourRSlabs1, slab.region.Mem a s) ∧
        (∃ slab ∈ fourRSlabs2, slab.region.Mem a s))) ∧
    FinalPackingStrict D ∧
    ∃ q ≤ 11, ∀ c : Cell, c.Mem a s →
      ∀ f ∈ c.x7Constraints (packingType D.toPrefixDonor) q,
        0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩

/-- The upper cells, the wedge and all other donor types give strict
inequalities. The surviving prefix satisfies both exceptional tests. -/
theorem final_packing_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (hs : 61 / 140 ≤ s) (hu : s < 4 / 9)
    (ha : (18 - 24 * s) / 77 ≤ a) (ha' : (4 * s - 1) / 8 < a)
    (hb : a ≤ (24 * s - 7) / 33) (ht : a < 27 / 250)
    (he : P s = (5 * s - 1) / 11) : FinalPackingCases U S P s a := by
  rcases x7_classify hs hu.le ha ha'.le with h | ⟨hr, hc⟩
  · exact ((final_packing_high hP hd hs hu hb ht.le h).ne he).elim
  obtain ⟨D, hp, hf, _, hdvd⟩ :=
    final_packing_lower hP hd hs hu ha (le_min hb ht.le) ha' he hr
  have h₁ : 1 / 11 ≤ a := by linarith
  have htype := final_packing_survivors hP hd hcap hu h₁ he hr D hf
  rcases hc with hw | hR
  · exact (final_packing_wedge hP hd hs hu ha' hw D hf htype).elim
  refine ⟨hr, hR, hf, hp, D, ?_, final_packing_strict hP hd hu (by linarith) ht D hp,
    final_packing_constraints hP hd h₁ hu.le D hdvd hp hf⟩
  refine htype.imp_right (Or.imp_right (Or.imp_right ?_))
  rintro ⟨hd₄, hk, hr⟩
  have hlo := final_packing_low_four hP hd hu.le D.toPrefixDonor hd₄ hk hp hf
  exact ⟨hd₄, hk, hr, hR.stepFour.resolve_left hlo⟩

end Erdos361.Reciprocal
