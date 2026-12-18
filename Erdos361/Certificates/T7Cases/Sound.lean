module

public import Erdos361.Certificates.Cert8A.Affine
public import Erdos361.Certificates.T7Cases.Checker
import Mathlib.Tactic.Linarith

/-! # Soundness of the density cases

`exists_case`: when the cases of a group's cells pass, at every least scale `a` of the group
some cell holds the onsets. The onsets enter only through a property `dense four x` of a
threshold `x` ("a dense interval ends below `x`"), which is upward closed in `x`, and at `3/8`
implies the same at `5/18`. In the stratum of `a` the thresholds are sorted at `a`; the first
dense one at each density gives the counts `k₄ ≤ k₃`, and the cell that covers them has no dense
floor and only dense ceilings. -/

@[expose] public section

namespace Erdos361.Certificates.T7Cases

open Cert8A (Aff)
open T7Phase (Cell)

/-- A test of `f ≤ f'` at both ends of a stratum holds between them. -/
theorem Stratum.affLe_real {st : Stratum} {f f' : Aff} (h : st.affLe f f' = true) {a : ℝ}
    (hlo : (st.lo.val : ℝ) ≤ a) (hhi : a ≤ (st.hi.val : ℝ)) : f.real a ≤ f'.real a := by
  simp only [Stratum.affLe, Bool.and_eq_true, SQ.le_iff] at h
  have h₀ := (Rat.cast_le (K := ℝ)).mpr h.1
  have h₁ := (Rat.cast_le (K := ℝ)).mpr h.2
  rw [Aff.eval_val, Aff.eval_val] at h₀ h₁
  unfold Aff.real at h₀ h₁ ⊢
  rcases le_total (f.c₁.val : ℝ) f'.c₁.val with hc | hc
  · nlinarith
  · nlinarith

/-- A chain of strata covering `[x, hi]` has a stratum at every point of it. -/
theorem chainOK_mem {hi : NQ} {a : ℝ} : ∀ {x : NQ} {sts : List Stratum},
    chainOK x hi sts = true → (x.val : ℝ) ≤ a → a ≤ (hi.val : ℝ) →
      ∃ st ∈ sts, (st.lo.val : ℝ) ≤ a ∧ a ≤ (st.hi.val : ℝ)
  | _, [], h => by simp [chainOK] at h
  | _, st :: sts, h => fun hx ha => by
    simp only [chainOK, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    have hlo : (st.lo.val : ℝ) ≤ a :=
      ((Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp h₁)).trans hx
    by_cases hst : a ≤ (st.hi.val : ℝ)
    · exact ⟨st, List.mem_cons_self .., hlo, hst⟩
    · rcases h₂ with h₂ | h₂
      · exact absurd (ha.trans ((Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp h₂))) hst
      · obtain ⟨st', hst', h'⟩ := chainOK_mem h₂ (le_of_not_ge hst) ha
        exact ⟨st', List.mem_cons_of_mem _ hst', h'⟩

/-- A position listed beside the cells belongs to a cell that passes with it. -/
theorem exists_of_mem_pos {cells : List Cell} {pos : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {f : Cell → (ℕ × ℕ) × (ℕ × ℕ) → Bool}
    (hall : (cells.zip pos).all (fun cp => f cp.1 cp.2) = true)
    (hlen : pos.length = cells.length) {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ pos) :
    ∃ c ∈ cells, f c p = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hic : i < cells.length := hlen ▸ hi
  have hmem : (cells[i], pos[i]) ∈ cells.zip pos := by
    have hz : i < (cells.zip pos).length := by simp [hi, hic]
    rw [← List.getElem_zip (i := i) (h := hz)]
    exact List.getElem_mem _
  exact ⟨cells[i], List.getElem_mem _, List.all_eq_true.mp hall _ hmem⟩

/-- The case of one density: with every threshold below position `k` not dense and every one
from `k` dense, a floor and a ceiling whose positions hold `k` give no dense floor and a dense
ceiling. -/
theorem case_of_pos {st : Stratum} {a : ℝ} (hlo : (st.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (st.hi.val : ℝ)) {dense : ℝ → Prop} (hmono : ∀ x x', x ≤ x' → dense x → dense x')
    {k : ℕ} (hbelow : ∀ i < k, ¬ dense ((st.at i).real a))
    (habove : ∀ i, k ≤ i → i < st.ts.length → dense ((st.at i).real a))
    {LD : Option Aff × Option Aff} {ld : ℕ × ℕ} (hl : st.lowOK LD.1 ld.1 = true)
    (hd : st.highOK LD.2 ld.2 = true) (hk : ld.1 ≤ k ∧ k ≤ ld.2) :
    (∀ L, LD.1 = some L → ¬ dense (L.real a)) ∧ ∀ D, LD.2 = some D → dense (D.real a) := by
  refine ⟨fun L hL hdL => ?_, fun D hD => ?_⟩
  · rw [hL] at hl
    simp only [Stratum.lowOK, Bool.and_eq_true, Nat.ble_eq] at hl
    obtain ⟨⟨h1, -⟩, hle⟩ := hl
    exact hbelow (ld.1 - 1) (by omega) (hmono _ _ (Stratum.affLe_real hle hlo hhi) hdL)
  · rw [hD] at hd
    simp only [Stratum.highOK, Bool.and_eq_true, Nat.blt_eq] at hd
    exact hmono _ _ (Stratum.affLe_real hd.2 hlo hhi) (habove _ hk.2 hd.1)

/-- **The density cases cover.** Let `dense four x` be upward closed in `x`, with
`dense false x → dense true x`. If the cases of a group's cells pass, then at every least scale
`a` of the group some cell has no floor `L` with `dense four (L a)` and only ceilings `D` with
`dense four (D a)`. -/
theorem exists_case {g : T7Phase.Group} {cells : List Cell} {strata : List Stratum}
    (h : casesOK g cells strata = true) {a : ℝ} (hlo : (g.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (g.hi.val : ℝ)) (dense : Bool → ℝ → Prop)
    (hmono : ∀ four x x', x ≤ x' → dense four x → dense four x')
    (h34 : ∀ x, dense false x → dense true x) :
    ∃ c ∈ cells, ∀ four : Bool, (∀ L, (c.case four).1 = some L → ¬ dense four (L.real a)) ∧
      ∀ D, (c.case four).2 = some D → dense four (D.real a) := by
  classical
  simp only [casesOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨st, hst, hslo, hshi⟩ := chainOK_mem h.1 hlo hhi
  have hok := h.2 st hst
  simp only [Stratum.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at hok
  obtain ⟨⟨⟨⟨-, hsorted⟩, hlen⟩, hcells⟩, hcover⟩ := hok
  set m := st.ts.length with hm
  -- The thresholds are sorted at `a`.
  have hstep (i : ℕ) (hi : i + 1 < m) : (st.at i).real a ≤ (st.at (i + 1)).real a := by
    simp only [Stratum.sorted, List.all_eq_true, List.mem_range] at hsorted
    exact Stratum.affLe_real (hsorted i (by omega)) hslo hshi
  have hsort (i j : ℕ) (hij : i ≤ j) (hj : j < m) : (st.at i).real a ≤ (st.at j).real a := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hstep j hj)
  -- The first dense threshold at each density.
  have hex (four : Bool) : ∃ k, m ≤ k ∨ dense four ((st.at k).real a) := ⟨m, Or.inl le_rfl⟩
  have hbelow (four : Bool) : ∀ i < Nat.find (hex four), ¬ dense four ((st.at i).real a) :=
    fun i hi hd => Nat.find_min (hex four) hi (Or.inr hd)
  have habove (four : Bool) : ∀ i, Nat.find (hex four) ≤ i → i < m →
      dense four ((st.at i).real a) := by
    intro i hi him
    rcases Nat.find_spec (hex four) with h | h
    · omega
    · exact hmono four _ _ (hsort _ _ hi him) h
  have hkm (four : Bool) : Nat.find (hex four) ≤ m := Nat.find_min' (hex four) (Or.inl le_rfl)
  have h43 : Nat.find (hex true) ≤ Nat.find (hex false) := by
    refine Nat.find_min' (hex true) ?_
    rcases Nat.find_spec (hex false) with h | h
    · exact Or.inl h
    · exact Or.inr (h34 _ h)
  -- The covering cell.
  have hcov := hcover _ (Nat.lt_succ_of_le (hkm false)) _ (Nat.lt_succ_of_le h43)
  simp only [Stratum.covers, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at hcov
  obtain ⟨p, hp, ⟨⟨hl₃, hd₃⟩, hl₄⟩, hd₄⟩ := hcov
  obtain ⟨c, hc, hcp⟩ := exists_of_mem_pos (f := st.cellOK) (List.all_eq_true.mpr hcells)
    hlen hp
  simp only [Stratum.cellOK, Bool.and_eq_true] at hcp
  obtain ⟨⟨⟨hL₃, hD₃⟩, hL₄⟩, hD₄⟩ := hcp
  refine ⟨c, hc, fun four => ?_⟩
  cases four
  · exact case_of_pos hslo hshi (hmono false) (hbelow false) (habove false) hL₃ hD₃ ⟨hl₃, hd₃⟩
  · exact case_of_pos hslo hshi (hmono true) (hbelow true) (habove true) hL₄ hD₄ ⟨hl₄, hd₄⟩

end Erdos361.Certificates.T7Cases
