module

public import Erdos361.Certificates.Row0Central.Checker
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of the central scale partition -/

@[expose] public section

namespace Erdos361.Certificates.Row0Central

/-- A rational certificate endpoint interpreted as a real. -/
noncomputable def real (x : NQ) : ℝ := x.val

/-- The certificate cutoff is `7/30`. -/
private theorem real_cutoff : real cutoff = 7 / 30 := by
  norm_num [real, cutoff, NQ.val_ofFrac]

/-- A checked nonempty chain covers every point between its endpoints. -/
private theorem chain_cover {α : Type} {lo hi : α → NQ} {ok : α → Bool} {finish : NQ}
    {a : ℝ} (ha : a ≤ real finish) :
    ∀ {start : NQ} {cs : List α}, cs ≠ [] → chainOK lo hi ok finish start cs = true →
      real start ≤ a → ∃ c ∈ cs, real (lo c) ≤ a ∧ a ≤ real (hi c) ∧ ok c = true
  | _, [], hn, _, _ => (hn rfl).elim
  | start, c :: cs, _, h, hs => by
    simp only [chainOK, Bool.and_eq_true, NQ.le_iff, NQ.lt_iff] at h
    obtain ⟨⟨⟨⟨_, hstart⟩, _⟩, hok⟩, hrest⟩ := h
    have hl : real (lo c) ≤ real start := by unfold real; exact_mod_cast hstart
    rcases le_or_gt a (real (hi c)) with hhi | hhi
    · exact ⟨c, List.mem_cons_self, hl.trans hs, hhi, hok⟩
    cases cs with
    | nil =>
      have hf : real finish ≤ real (hi c) := by
        have hf := (Bool.and_eq_true_iff.mp hrest).2
        unfold real
        exact_mod_cast (NQ.le_iff ..).mp hf
      exact ((ha.trans hf).not_gt hhi).elim
    | cons d cs =>
      obtain ⟨x, hx, hlo, hhi, hvalid⟩ := chain_cover ha (by simp) hrest hhi.le
      exact ⟨x, List.mem_cons_of_mem _ hx, hlo, hhi, hvalid⟩

/-- The word keeps its budget on the whole cell, and the windows reach the minimum. -/
theorem cellOK_sound {c : Cell} (h : cellOK c = true) {a : ℝ}
    (hlo : real c.lo ≤ a) (hhi : a ≤ real c.hi) :
    0 < real c.lo ∧ (c.windows : ℝ) * a ≤ 7 / 30 ∧
      7 / 30 ≤ (c.windows + 1 : ℕ) * a ∧
      0 < c.slot ∧ c.slot < c.windows ∧ 0 < c.arity ∧ c.arity ≤ 4 ∧
      4 * (7 / 30 : ℝ) + c.arity * (7 / 30 - c.slot * a) ≤ 1 + a := by
  simp only [cellOK, Bool.and_eq_true, NQ.le_iff, NQ.lt_iff, NQ.val_nsmul, NQ.val_add,
    NQ.val_ofNat, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpos, _⟩, hright⟩, hleft⟩, hj⟩, hj'⟩, hk⟩, hk'⟩, hbudget⟩ := h
  have hpos' : 0 < real c.lo := by unfold real; exact_mod_cast hpos
  have hright' : real cutoff ≤ (c.windows + 1 : ℕ) * real c.lo := by
    unfold real
    exact_mod_cast hright
  have hleft' : (c.windows : ℝ) * real c.hi ≤ real cutoff := by
    unfold real
    exact_mod_cast hleft
  have hb : ((4 + c.arity : ℕ) : ℝ) * real cutoff ≤
      1 + real c.lo + ((c.arity * c.slot : ℕ) : ℝ) * real c.lo := by
    unfold real
    exact_mod_cast hbudget
  rw [real_cutoff] at hright' hleft' hb
  have hib := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) c.windows)
  have hlo' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) (c.windows + 1))
  refine ⟨hpos', hib.trans hleft', hright'.trans hlo', hj, hj', hk, hk', ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hlo
    (Nat.cast_nonneg (α := ℝ) (c.arity * c.slot))
  push_cast at hb hmul
  linarith

/-- A nonempty checked outer chain covers the central range by checked inner cells. -/
theorem coverOK_cover {bs : List Block} (hne : bs ≠ [])
    (hnested : ∀ b ∈ bs, b.cells ≠ []) (h : coverOK bs = true)
    {a : ℝ} (hlo : 11 / 1000 ≤ a) (hhi : a ≤ 2 / 45) :
    ∃ b ∈ bs, ∃ c ∈ b.cells, real c.lo ≤ a ∧ a ≤ real c.hi ∧ cellOK c = true := by
  have hlo' : real (NQ.ofFrac 11 1000) ≤ a := by
    simpa [real, NQ.val_ofFrac] using hlo
  have hhi' : a ≤ real (NQ.ofFrac 2 45) := by
    simpa [real, NQ.val_ofFrac] using hhi
  obtain ⟨b, hb, hbl, hbu, hbok⟩ := chain_cover hhi' hne h hlo'
  exact ⟨b, hb, chain_cover hbu (hnested b hb) hbok hbl⟩

end Erdos361.Certificates.Row0Central
