module

public import Erdos361.Exact.OuterLowTopsSlack
public import Erdos361.Certificates.LowBandsDense.Sound
import Erdos361.Certificates.Dense.Sound

/-! # Soundness of the tighter packing check -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterSlack

open Certificates Certificates.LowBandsDense Kernel

private theorem mem_addLabel (r x : ℕ) : ∀ l : List ℕ,
    r ∈ addLabel x l ↔ r = x ∨ r ∈ l
  | [] => by simp [addLabel]
  | y :: ys => by
    rw [addLabel]
    cases h : Nat.blt x y
    · cases he : Nat.beq x y
      · simp only [Bool.cond_false, List.mem_cons, mem_addLabel r x ys]
        exact or_left_comm
      · obtain rfl := Nat.eq_of_beq_eq_true he
        simp
    · simp

private theorem ordered_addLabel (x : ℕ) : ∀ {l : List ℕ},
    l.Pairwise (· < ·) → (addLabel x l).Pairwise (· < ·)
  | [], _ => by simp [addLabel]
  | y :: ys, h => by
    rw [addLabel]
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    cases hlt : Nat.blt x y
    · cases he : Nat.beq x y
      · have hx : y < x := by
          have hxy := Nat.ne_of_beq_eq_false he
          have hn : ¬ x < y := fun hh => Bool.false_ne_true (hlt.symm.trans (Nat.blt_eq.mpr hh))
          omega
        refine List.pairwise_cons.mpr ⟨?_, ordered_addLabel x hys⟩
        intro z hz
        rcases (mem_addLabel z x ys).mp hz with rfl | hz
        · exact hx
        · exact hy z hz
      · exact h
    · have hx := Nat.blt_eq.mp hlt
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hx.trans (hy z hz)

private theorem ordered_fold (l : List ℕ) :
    (l.foldr addLabel []).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons x xs ih => exact ordered_addLabel x ih

private theorem mem_fold (r : ℕ) (l : List ℕ) :
    r ∈ l.foldr addLabel [] ↔ r ∈ l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, mem_addLabel, ih, List.mem_cons]

private theorem zero_of_notMem {r : ℕ} {row : Row} (h : r ∉ labels row) :
    coef row r = 0 := by
  rw [coef_eq]
  unfold labels at h
  cases hm : Nat.beq row.mult 0
  · rw [hm, Bool.cond_false, List.mem_cons, not_or] at h
    rw [List.count_eq_zero_of_not_mem h.2, ite_eq_right h.1]
  · rw [hm, Bool.cond_true] at h
    simp [List.count_eq_zero_of_not_mem h, Nat.eq_of_beq_eq_true hm]

private theorem no_load {r : ℕ} : ∀ {rows : List (Row × ℕ)},
    (∀ p ∈ rows, r ∉ labels p.1) → weighted (fun row => coef row r) rows = 0
  | [], _ => rfl
  | p :: ps, h => by
    rw [weighted, zero_of_notMem (h p List.mem_cons_self),
      no_load (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp

variable {d b k tn td cn cd cn' cd' : ℕ} {top : Bool} {c : Option ℕ} {A : List ℕ}

/-- A passing dual uses only labels of the support. Conversely every label
of the support has positive load, so it occurs in at least one row. -/
private theorem support_eq {scale : ℕ} {rows : List (Row × ℕ)}
    (ha : A.Pairwise (· < ·)) (h : dualOK d b tn td cn cd A [] c scale rows = true) :
    support rows = A := by
  simp only [dualOK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨hs, hv⟩, hload⟩, -⟩ := h
  apply (ordered_fold _).sortedLT.eq_of_mem_iff ha.sortedLT
  intro r
  rw [mem_fold, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hr⟩
    obtain ⟨hw, hmul⟩ := valid_mem (fun _ hx => absurd hx List.not_mem_nil) (hv p hp)
    unfold labels at hr
    cases hm : Nat.beq p.1.mult 0
    · rw [hm, Bool.cond_false, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hmul.resolve_left (Nat.ne_of_beq_eq_false hm)
      · exact hw _ hr
    · rw [hm, Bool.cond_true] at hr
      exact hw _ hr
  · intro hr
    by_contra! hn
    exact (ne_of_gt (hs.trans_le (hload r hr))) (no_load hn)

private theorem starts_empty (A : List ℕ) : ∃ rest, subsets A = [] :: rest := by
  induction A with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨rest, h⟩ := ih
    rw [subsets, h, List.cons_append]
    exact ⟨_, rfl⟩

private theorem branches_tighter : ∀ {Ds : List (List ℕ)} {brs : List Branch},
    branchesOK d b tn td cn cd A c Ds brs = true →
    bounds d tn td cn' cd' Ds brs = true →
    branchesOK d b tn td cn' cd' A c Ds brs = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [branchesOK] at h
  | _ :: _, [], h, _ => by simp [branchesOK] at h
  | D :: Ds, br :: brs, h, h' => by
    rw [branchesOK, Bool.and_eq_true] at h ⊢
    rw [bounds, Bool.and_eq_true] at h'
    refine ⟨?_, branches_tighter h.2 h'.2⟩
    cases br with
    | strict _ => exact h.1
    | dual scale rows =>
      have hd := h.1
      rw [branchOK, dualOK, Bool.and_eq_true] at hd ⊢
      exact ⟨hd.1, h'.1⟩

private theorem lp_tighter {select : List ℕ → List ℕ} {brs : List Branch}
    (ha : A.Pairwise (· < ·))
    (h : branchesOK d b tn td cn cd A c (subsets (select A)) brs = true)
    (h' : checkLP select d tn td cn' cd' brs = true) :
    branchesOK d b tn td cn' cd' A c (subsets (select A)) brs = true := by
  match brs with
  | [] => contradiction
  | .strict _ :: _ => contradiction
  | .dual scale rows :: rest =>
    have hh := h
    obtain ⟨tail, ht⟩ := starts_empty (select A)
    rw [ht, branchesOK, Bool.and_eq_true, branchOK] at hh
    rw [checkLP, support_eq ha hh.1] at h'
    exact branches_tighter h h'

theorem all_tighter : ∀ {ps : List (List ℕ × Option ℕ)} {certs : List (List Branch)},
    (∀ p ∈ ps, (0 :: p.1).Pairwise (· < ·)) →
    checkAll d b tn td cn cd ps certs = true →
    recheck d tn td cn' cd' certs = true →
    checkAll d b tn td cn' cd' ps certs = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp [checkAll] at h
  | _ :: _, [], _, h, _ => by simp [checkAll] at h
  | (E, c) :: ps, brs :: rest, hp, h, h' => by
    rw [checkAll, Bool.and_eq_true] at h ⊢
    rw [recheck, List.all_cons, Bool.and_eq_true] at h'
    exact ⟨lp_tighter (select := id) (hp _ List.mem_cons_self) h.1 h'.1,
      all_tighter (fun _ hx => hp _ (List.mem_cons_of_mem _ hx)) h.2 h'.2⟩

theorem doubles_tighter : ∀ {ps : List (List ℕ × Option ℕ)} {certs : List (List Branch)},
    (∀ p ∈ ps, (0 :: p.1).Pairwise (· < ·)) →
    checkDoubles d b tn td cn cd ps certs = true →
    recheckDoubles d tn td cn' cd' certs = true →
    checkDoubles d b tn td cn' cd' ps certs = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp [checkDoubles] at h
  | _ :: _, [], _, h, _ => by simp [checkDoubles] at h
  | (E, c) :: ps, brs :: rest, hp, h, h' => by
    rw [checkDoubles, Bool.and_eq_true] at h ⊢
    rw [recheckDoubles, List.all_cons, Bool.and_eq_true] at h'
    exact ⟨lp_tighter (select := doubleLabels d) (hp _ List.mem_cons_self) h.1 h'.1,
      doubles_tighter (fun _ hx => hp _ (List.mem_cons_of_mem _ hx)) h.2 h'.2⟩

private theorem lt_next : ∀ {P : List ℕ}, (0 :: P).Pairwise (· < ·) →
    ∀ x ∈ 0 :: P, x < Dense.Kernel.next P
  | [], _, x, hx => by simp at hx; simp [hx, Dense.Kernel.next]
  | [y], _, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [Dense.Kernel.next]
    · simp at hx
      simp [hx, Dense.Kernel.next]
  | y :: z :: zs, hp, x, hx => by
    obtain ⟨h0, hp⟩ := List.pairwise_cons.mp hp
    obtain ⟨hy, hp⟩ := List.pairwise_cons.mp hp
    have hn := lt_next (P := z :: zs) (List.pairwise_cons.mpr
      ⟨fun r hr => h0 _ (List.mem_cons_of_mem _ hr), hp⟩)
    change x < Dense.Kernel.next (z :: zs)
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact hn _ List.mem_cons_self
    · exact lt_trans (hy z List.mem_cons_self) (hn z (by simp))
    · exact hn _ (by simp)
    · exact hn _ (by simp [hx])

/-- A child adds one label strictly above all current labels. -/
theorem ordered_children {P Q : List ℕ} (hP : (0 :: P).Pairwise (· < ·))
    (h : Q ∈ children d b k top P) : (0 :: Q).Pairwise (· < ·) := by
  rw [children, List.mem_filterMap] at h
  obtain ⟨r, hr, he⟩ := h
  cases hok : extendsOK d b k top P r <;> simp only [hok, Bool.cond_false, Bool.cond_true,
    reduceCtorEq, Option.some.injEq] at he
  subst Q
  rw [← List.cons_append, List.pairwise_append]
  refine ⟨hP, by simp, ?_⟩
  intro x hx y hy
  obtain rfl := List.mem_singleton.mp hy
  exact (lt_next hP x hx).trans_le (List.mem_range'_1.mp hr).1

private theorem ordered_supports : ∀ {fuel : ℕ} {L : List (List ℕ)},
    (∀ P ∈ L, (0 :: P).Pairwise (· < ·)) →
      ∀ E ∈ supports d b k top fuel L, (0 :: E).Pairwise (· < ·)
  | 0, _, hL, E, hE => hL E hE
  | fuel + 1, L, hL, E, hE => by
    rw [supports, List.mem_append] at hE
    rcases hE with hE | hE
    · exact hL E hE
    refine ordered_supports (fuel := fuel) (fun Q hQ => ?_) E hE
    obtain ⟨P, hP, hQ⟩ := List.mem_flatMap.mp hQ
    exact ordered_children (hL _ hP) hQ

/-- Reuse every part of a passing certificate except the cap inequalities. -/
theorem check_tighter {certs : List (List Branch)}
    (h : check d b k top tn td cn cd certs = true)
    (h' : recheck d tn td cn' cd' certs = true) :
    check d b k top tn td cn' cd' certs = true := by
  refine all_tighter (ps := problems d b k top) ?_ h h'
  intro p hp
  rw [problems, List.mem_flatMap] at hp
  obtain ⟨E, hE, hp⟩ := hp
  have hA := ordered_supports (fun P hP => by simp at hP; simp [hP]) E hE
  cases ha : aperiodic d (reach d E k)
  · simp [ha] at hp
  · simp only [ha, Bool.cond_true, List.mem_map] at hp
    obtain ⟨_, _, rfl⟩ := hp
    exact hA

end Erdos361.Reciprocal.OuterSlack
