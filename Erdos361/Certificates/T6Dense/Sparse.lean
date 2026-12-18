module

public import Erdos361.Certificates.T6Dense.Deep
import Mathlib.Tactic.NormNum

/-! # Support levels with data only for nontrivial word duals -/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

/-- Use the anchor objective with no extra deduction from the zero class. -/
def deepObjective (d : ℕ) : Objective :=
  ⟨Dense.Kernel.anchor, NQ.nsmul d (NQ.ofFrac 3 56)⟩

/-- Generate levels above a list of initial supports. -/
def levelsFrom (d b : ℕ) (roots : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => roots
  | k + 1 => Dense.Kernel.grow d b (levelsFrom d b roots k)

/-- Check every support in the level. A support whose floors pay the objective uses
no supplied witness. The remaining certificates are supplied in level order. -/
def sparseOK (d b : ℕ) (height : NQ) : List (List ℕ) → List Cert → Bool
  | [], records => records.isEmpty
  | support :: level, records =>
    if certOK d b height [deepObjective d] ⟨support, 1, []⟩ then
      sparseOK d b height level records
    else
      match records with
      | [] => false
      | c :: rest => c.support == support && certOK d b height [deepObjective d] c &&
        sparseOK d b height level rest

/-- The sparse checker supplies a valid certificate for every list in its level. -/
theorem sparseOK_covers {d b : ℕ} {height : NQ} {level : List (List ℕ)} {records : List Cert}
    (h : sparseOK d b height level records = true) {support : List ℕ} (hs : support ∈ level) :
    ∃ c : Cert, c.support = support ∧ certOK d b height [deepObjective d] c = true := by
  induction level generalizing records with
  | nil => simp at hs
  | cons head tail ih =>
    simp only [sparseOK] at h
    by_cases hf : certOK d b height [deepObjective d] ⟨head, 1, []⟩ = true
    · rw [ite_eq_left hf] at h
      rcases List.mem_cons.mp hs with hs | hs
      · exact ⟨⟨head, 1, []⟩, hs.symm, hf⟩
      · exact ih h hs
    · rw [ite_eq_right hf] at h
      cases records with
      | nil => simp at h
      | cons c cs =>
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨c, h.1.1, h.1.2⟩
        · exact ih h.2 hs

/-- Adding the labels of the suffix in order places the support in the level above
any initial initial that belongs to the roots. -/
theorem mem_levelsFrom {d b : ℕ} {roots : List (List ℕ)} {initial : List ℕ}
    (hprefix : initial ∈ roots) (suffix : List ℕ)
    (hsorted : (initial ++ suffix).Pairwise (· < ·))
    (hrange : ∀ x ∈ initial ++ suffix, 0 < x ∧ x < d)
    (hadm : ∀ x ∈ 0 :: (initial ++ suffix), ∀ y ∈ 0 :: (initial ++ suffix),
      ∀ z ∈ 0 :: (initial ++ suffix), (x + y + z) % d ≠ b) :
    initial ++ suffix ∈ levelsFrom d b roots suffix.length := by
  induction suffix using List.reverseRecOn with
  | nil => simpa [levelsFrom] using hprefix
  | append_singleton suffix r ih =>
    rw [← List.append_assoc, List.pairwise_append] at hsorted
    rw [← List.append_assoc] at hrange hadm ⊢
    have hlt : ∀ x ∈ initial ++ suffix, x < r := fun x hx => hsorted.2.2 x hx r (by simp)
    have hr := hrange r (by simp)
    have hsub : ∀ x ∈ 0 :: (initial ++ suffix), x ∈ 0 :: (initial ++ suffix) ++ [r] :=
      fun x hx => by simp at hx ⊢; tauto
    have hparent := ih hsorted.1 (fun x hx => hrange x (by simp at hx ⊢; tauto))
      (fun x hx y hy z hz => hadm x (hsub x hx) y (hsub y hy) z (hsub z hz))
    rw [List.length_append, List.length_singleton, levelsFrom, Dense.Kernel.grow,
      List.mem_flatMap]
    refine ⟨initial ++ suffix, hparent, List.mem_filterMap.mpr ⟨r, ?_, ?_⟩⟩
    · have := Dense.Kernel.next_le hr.1 hlt
      rw [List.mem_range'_1, Nat.sub_eq]
      omega
    · have hext : Dense.Kernel.extendsOK d b (initial ++ suffix) r = true := by
        rw [Dense.Kernel.extendsOK, List.all_eq_true]
        intro x hx
        rw [List.all_eq_true]
        intro y hy
        rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.add_eq, Nat.add_eq]
        intro hb
        exact hadm x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto) r (by simp)
          (Nat.eq_of_beq_eq_true hb)
      rw [hext, Bool.cond_true]

/-- Once a level is empty, all subsequent levels are empty. -/
theorem levelsFrom_empty {d b k : ℕ} {roots : List (List ℕ)}
    (h : levelsFrom d b roots k = []) {l : ℕ} (hl : k ≤ l) :
    levelsFrom d b roots l = [] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.add_succ, levelsFrom, ih]
    rfl

/-- The sparse levels cover any admissible support over a checked root. -/
theorem anchor_width_of_sparse {d b : ℕ} {height : NQ} (hheight : height.val = 1 - conductor d)
    {roots : List (List ℕ)} {records : ℕ → List Cert}
    (hcheck : ∀ k, sparseOK d b height (levelsFrom d b roots k) (records k) = true)
    {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E)
    (hex : ¬Exceptional d E) {w : ℕ → ℝ} (hw : WidthsHold d b E w) {initial suffix : List ℕ}
    (hprefix : initial ∈ roots) (hsplit : E.sort (· ≤ ·) = initial ++ suffix) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ d * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  classical
  have hmem := mem_levelsFrom hprefix suffix (hsplit ▸ sort_pairwise E)
    (fun x hx => Finset.mem_Ioo.mp (hE ((Finset.mem_sort _).mp (by rwa [hsplit]))))
    (fun x hx y hy z hz => hadm x (by simpa [← hsplit, Finset.mem_sort] using hx)
      y (by simpa [← hsplit, Finset.mem_sort] using hy) z (by simpa [← hsplit, Finset.mem_sort] using hz))
  obtain ⟨c, hc, hok⟩ := sparseOK_covers (hcheck _) hmem
  have h := certOK_sound hheight hok (hsplit.trans hc.symm) hex hw
    (o := deepObjective d) (by simp)
  simpa [deepObjective, Dense.Kernel.val_anchor, NQ.val_nsmul, NQ.val_ofFrac, benchmark] using h

end Erdos361.Certificates.T6Dense
