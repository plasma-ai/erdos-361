module

public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band8Top.D33B3
import Erdos361.Certificates.LowBandsDense.Band8Shifted.D22B2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict packing at the eighth join for orders 22 and 33 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense
open Certificates.LowBandsDense.Kernel

/-- At orders 22 and 33 the full mass would require a full zero class
if two of the other labels have a missing sum. -/
private def paired (d : ℕ) (E : List ℕ) : Bool :=
  let miss := fun x y : ℕ => !(0 :: E).contains ((x + y) % d)
  match E with
  | [x, y] => d == 22 && miss x y
  | [x, y, z] => d == 33 && (miss x y || miss x z)
  | _ => false

/-- Keep the original certificates on all remaining supports, with a strictly
smaller mass budget. -/
private def checkPairs (d b : ℕ) :
    List (List ℕ × Option ℕ) → List (List Branch) → Bool
  | [], [] => true
  | (E, c) :: ps, brs :: rest =>
    (paired d E ||
      branchesOK d b 11 180 1000000 90000001 (0 :: E) c (subsets (0 :: E)) brs) &&
        checkPairs d b ps rest
  | _, _ => false

private theorem checked22 :
    checkPairs 22 2 (problems 22 2 6 false) Band8Shifted.certs22_2 = true := by
  decide +kernel

private theorem checked33 :
    checkPairs 33 3 (problems 33 3 8 true) Band8Top.certs33_3 = true := by
  decide +kernel

private theorem checked_member {d b : ℕ} {p : List ℕ × Option ℕ} :
    ∀ {ps : List (List ℕ × Option ℕ)} {certs : List (List Branch)},
      checkPairs d b ps certs = true → p ∈ ps →
        paired d p.1 = true ∨ ∃ brs,
          branchesOK d b 11 180 1000000 90000001 (0 :: p.1) p.2 (subsets (0 :: p.1)) brs = true
  | [], _, _, hp => by simp at hp
  | _ :: _, [], h, _ => by simp [checkPairs] at h
  | (E, c) :: ps, brs :: rest, h, hp => by
    rw [checkPairs, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1.imp_right fun hv => ⟨brs, hv⟩
    · exact checked_member h.2 hp

variable {d b : ℕ} [NeZero d] {A : Finset (ZMod d)} {μ : ZMod d → ℝ}

private theorem paired_lt (h0 : 0 ∈ A) (hrows : PackingRows d A b (11 / 90) μ)
    (hz : μ 0 < 11 / 90) (hp : paired d (labelList A) = true) :
    ∑ r, μ r < d * (1 / 90) := by
  have hpair (x y : ℕ) (hx : x ∈ labelList A) (hy : y ∈ labelList A)
      (hm : (x + y) % d ∉ 0 :: labelList A) : μ x + μ y ≤ 11 / 90 := by
    have hmiss : (x : ZMod d) + y ∉ A := by
      rw [mem_iff_val h0, ← Nat.cast_add, ZMod.val_natCast]
      exact hm
    have h := hrows.closure [x, y] (by
      simp [(cast_mem h0 (List.mem_cons_of_mem 0 hx)).1,
        (cast_mem h0 (List.mem_cons_of_mem 0 hy)).1]) (by simpa using hmiss)
    simp at h
    linarith
  have hnodup : (0 :: labelList A).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (labelList_range h).1.ne' rfl, (labelList_pairwise A).nodup⟩
  rw [sum_univ_eq h0 hrows.zero_of_notMem, List.sum_toFinset _ hnodup]
  unfold paired at hp
  dsimp only at hp
  split at hp
  · rename_i x y he
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, List.contains_iff_mem] at hp
    have h := hpair x y (by simp [he]) (by simp [he]) hp.2
    simp [he, hp.1]
    linarith
  · rename_i x y z he
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hp
    simp [he, hp.1]
    rcases hp.2 with h | h
    · linarith [hpair x y (by simp [he]) (by simp [he]) h, hrows.le z]
    · linarith [hpair x z (by simp [he]) (by simp [he]) h, hrows.le y]
  · contradiction

private theorem checked_lt {c : Option ℕ} {ps : List (List ℕ × Option ℕ)}
    {certs : List (List Branch)} (h : checkPairs d b ps certs = true)
    (hprob : (labelList A, c) ∈ ps)
    (h0 : 0 ∈ A) (hrows : PackingRows d A b (11 / 90) μ)
    (hshift : ∀ s, c = some s → ShiftedRows d A b (11 / 90) μ (s : ZMod d) (2 * (11 / 90)))
    (hz : μ 0 < 11 / 90) : ∑ r, μ r < d * (1 / 90) := by
  rcases checked_member h hprob with hp | ⟨brs, hbrs⟩
  · exact paired_lt h0 hrows hz hp
  obtain ⟨br, hbr⟩ := branchOK_of_branchesOK hbrs _ (filter_mem_subsets
    (fun r : ℕ => decide ((11 : ℝ) / 180 < μ r)) _)
  rw [sum_univ_eq h0 hrows.zero_of_notMem]
  have ht : (11 : ℝ) / 90 = 2 * ((↑(11 : ℕ) : ℝ) / ↑(180 : ℕ)) := by norm_num
  rw [ht] at hrows hshift
  exact lt_of_le_of_lt (branch_sound h0 (by norm_num) (by norm_num) hrows hshift hbr)
    (mul_lt_mul_of_pos_left (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))))

/-- A top support cannot meet the cap unless its zero class is full. -/
def OuterStrictTop (d b k : ℕ) [NeZero d] (t cap : ℝ) : Prop :=
  ∀ A : Finset (ZMod d), Support d k A → ¬ WordSum A k (b : ZMod d) →
    ∀ μ : ZMod d → ℝ, PackingRows d A b t μ → μ 0 < t → ∑ r, μ r < d * cap

/-- A shifted support cannot meet the cap unless its zero class is full. -/
def OuterStrictShifted (d b k : ℕ) [NeZero d] (t cap : ℝ) : Prop :=
  ∀ A : Finset (ZMod d), Support d k A → ∀ r ∈ A, ¬ WordSum A k ((b : ZMod d) - (r + r)) →
    ∀ μ : ZMod d → ℝ, PackingRows d A b t μ → ShiftedRows d A b t μ (r + r) (2 * t) →
      μ 0 < t → ∑ r, μ r < d * cap

private theorem strict_top_of_pairs {k : ℕ} {certs : List (List Branch)} (hk : 1 ≤ k)
    (h : checkPairs d b (problems d b k true) certs = true) :
    OuterStrictTop d b k (11 / 90) (1 / 90) := by
  intro A hA hmiss μ hrows hz
  have h0 := hA.zero_mem
  have hsupp := labelList_mem_supports h0 hk hA.card (top := true) (b := b) fun P r Q hPQ => by
    rw [extendsOK, prefix_size h0 hA.card hPQ, Bool.true_and, Bool.not_true, Bool.false_or,
      Bool.not_eq_true']
    cases hx : hit (reach d (P ++ [r]) k) b
    · rfl
    exfalso
    refine hmiss (wordSum_of_hit h0 (fun a ha => ?_) hx)
    rw [hPQ]
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (by simp_all)
  have hprob : (labelList A, none) ∈ problems d b k true := by
    rw [problems, List.mem_flatMap]
    refine ⟨_, hsupp, ?_⟩
    dsimp only
    rw [aperiodic_reach hA]
    simp [shifts]
  exact checked_lt h hprob h0 hrows (fun _ hs => absurd hs (by simp)) hz

private theorem strict_shifted_of_pairs {k : ℕ} {certs : List (List Branch)} (hk : 1 ≤ k)
    (h : checkPairs d b (problems d b k false) certs = true) :
    OuterStrictShifted d b k (11 / 90) (1 / 90) := by
  intro A hA r hr hmiss μ hrows hshift hz
  have h0 := hA.zero_mem
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hsupp := labelList_mem_supports h0 hk hA.card (top := false) (b := b) fun P r Q hPQ => by
    rw [extendsOK, prefix_size h0 hA.card hPQ]
    rfl
  have hrv := (mem_iff_val h0 r).mp hr
  have hcast : (((2 * r.val) % d : ℕ) : ZMod d) = r + r := by
    rw [ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hprob : (labelList A, some ((2 * r.val) % d)) ∈ problems d b k false := by
    rw [problems, List.mem_flatMap]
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
  refine checked_lt h hprob h0 hrows (fun s hs => ?_) hz
  obtain rfl := Option.some.inj hs
  rw [hcast]
  exact hshift

theorem outer_low_top_eight_33 : OuterStrictTop 33 3 8 (11 / 90) (1 / 90) :=
  strict_top_of_pairs (by decide) checked33

theorem outer_low_shifted_eight_22 : OuterStrictShifted 22 2 6 (11 / 90) (1 / 90) :=
  strict_shifted_of_pairs (by decide) checked22

end Erdos361.Reciprocal
