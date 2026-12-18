module

public import Erdos361.Certificates.LowBandsDense.Sound

/-!
# Soundness of one level of the packing-LP checker

A passing check of the LPs of one level caps the supports of that size alone
(`shiftedLevelCap_of_check`). The proof is that of `shiftedCap_of_check`, with the support found
in its level instead of in the whole enumeration.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense

open Erdos361

/-- **Shifted cap of one size.** Masses with the packing rows of a support of `j + 1` labels, and
with the shifted rows of a tail at height `2 t` at the double of a label `r` whose shift `b - 2r`
the sums miss, are at most `d` times the cap. -/
def ShiftedLevelCap (d b k j : ℕ) [NeZero d] (t cap : ℝ) : Prop :=
  ∀ A : Finset (ZMod d), Support d k A → A.card = j + 1 → ∀ r ∈ A,
    ¬ WordSum A k ((b : ZMod d) - (r + r)) → ∀ μ : ZMod d → ℝ, PackingRows d A b t μ →
      ShiftedRows d A b t μ (r + r) (2 * t) → ∑ r, μ r ≤ d * cap

section Caps

open Kernel

variable {d : ℕ} [NeZero d]

/-- **Shifted cap of one level from the kernel check.** -/
theorem shiftedLevelCap_of_check {b k j tn td cn cd : ℕ} {certs : List (List Branch)}
    (htd : 0 < td) (hcd : 0 < cd)
    (h : checkAll d b tn td cn cd (lps d b k false (level d b k false j)) certs = true) :
    ShiftedLevelCap d b k j (2 * ((tn : ℝ) / td)) ((cn : ℝ) / cd) := by
  intro A hA hcard r hr hmiss μ hrows hshift
  have h0 := hA.zero_mem
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hlen : (labelList A).length = j := by
    have := labelList_length h0
    omega
  have hsupp : labelList A ∈ level d b k false j := by
    have := mem_level (b := b) (k := k) (top := false) (labelList A) (labelList_pairwise A)
      (fun x hx => labelList_range hx) fun P r Q hPQ => by
        rw [extendsOK, prefix_size h0 hA.card hPQ]
        rfl
    rwa [hlen] at this
  have hrv := (mem_iff_val h0 r).mp hr
  have hcast : (((2 * r.val) % d : ℕ) : ZMod d) = r + r := by
    rw [ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hprob : (labelList A, some ((2 * r.val) % d)) ∈ lps d b k false (level d b k false j) := by
    rw [lps, List.mem_flatMap]
    refine ⟨_, hsupp, ?_⟩
    dsimp only
    rw [aperiodic_reach hA, Bool.cond_true, List.mem_map]
    refine ⟨some ((2 * r.val) % d), ?_, rfl⟩
    simp only [shifts, Bool.false_eq_true, ↓reduceIte]
    rw [List.mem_filterMap]
    refine ⟨r.val, hrv, ?_⟩
    cases hx : hit (reach d (labelList A) k) (Nat.mod (Nat.sub (Nat.add b (Nat.mul 2 d))
      (Nat.mul 2 r.val)) d)
    · rfl
    exfalso
    apply hmiss
    have := wordSum_of_hit h0 (fun a ha => ha) hx
    have hv := ZMod.val_lt r
    convert this using 1
    show _ = (((b + 2 * d - 2 * r.val) % d : ℕ) : ZMod d)
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  obtain ⟨brs, hbrs⟩ := branchesOK_of_checkAll h _ hprob
  obtain ⟨br, hbr⟩ := branchOK_of_branchesOK hbrs _ (filter_mem_subsets
    (fun r : ℕ => decide ((tn : ℝ) / td < μ r)) _)
  rw [sum_univ_eq h0 hrows.zero_of_notMem]
  refine branch_sound h0 htd hcd hrows (fun s hs => ?_) hbr
  obtain rfl := Option.some.inj hs
  rw [hcast]
  convert hshift using 2

end Caps

end Erdos361.Certificates.LowBandsDense
