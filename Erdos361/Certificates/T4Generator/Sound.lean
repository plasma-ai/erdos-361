module

public import Erdos361.Certificates.T4Generator.Checker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Erdos361.Certificates.Dual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Soundness of the row 19 branch trees

A checked tree bounds the total of nonnegative window masses by the benchmark, given its base
rows, one true alternative at every split, and a closing bound at every donor leaf. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The real coefficient of window `q` in a row. -/
noncomputable def Row.coeff (r : Row) (q : ℕ) : ℝ := (r.pos.getD q 0 : ℝ) - r.neg.getD q 0

/-- The row holds for the masses of the first `size` windows. -/
def Row.Holds (size : ℕ) (z : ℕ → ℝ) (r : Row) : Prop :=
  ∑ q ∈ Finset.range size, r.coeff q * z q ≤ r.rhs.val

/-- Every window that the option names is at most its cap. -/
def OptionHolds (size : ℕ) (z : ℕ → ℝ) (caps : List NQ) : Prop :=
  ∀ q (hq : q < caps.length), q < size → z q ≤ (caps[q]'hq).val

/-- Some option of a split holds. -/
def Branches.Some (size : ℕ) (z : ℕ → ℝ) : Branches → Prop
  | .nil => False
  | .cons caps _ rest => OptionHolds size z caps ∨ rest.Some size z

mutual
  /-- The branch hypotheses of a tree: at each split the word row or one option holds, and a
  donor leaf bounds the total whenever its context rows hold. -/
  def Tree.Covered (size : ℕ) (z : ℕ → ℝ) (B : ℝ) : List Row → Tree → Prop
    | _, .leaf _ => True
    | ctx, .receiver _ => (∀ r ∈ ctx, r.Holds size z) → ∑ q ∈ Finset.range size, z q ≤ B
    | ctx, .split word rhs child options =>
      ((wordRow word rhs).Holds size z ∨ options.Some size z) ∧
        child.Covered size z B (ctx ++ [wordRow word rhs]) ∧ options.Covered size z B ctx
  /-- The branch hypotheses of every option branch of a split. -/
  def Branches.Covered (size : ℕ) (z : ℕ → ℝ) (B : ℝ) : List Row → Branches → Prop
    | _, .nil => True
    | ctx, .cons caps child rest =>
      child.Covered size z B (ctx ++ capRows caps) ∧ rest.Covered size z B ctx
end

/-- The real value of a kernel sum over dual entries. -/
theorem cast_dualSum (f : ℕ × NQ → NQ) : ∀ ps : List (ℕ × NQ),
    ((dualSum f ps).val : ℝ) = (ps.map fun p => ((f p).val : ℝ)).sum
  | [] => by simp [dualSum, NQ.val_ofNat]
  | p :: ps => by simp [dualSum, NQ.val_add, cast_dualSum f ps]

/-- A kernel comparison also holds between the real values. -/
theorem cast_le {a b : NQ} (h : NQ.le a b = true) : (a.val : ℝ) ≤ b.val := by
  exact_mod_cast (NQ.le_iff a b).mp h

/-- A unit row reads off one window, or nothing past the last window. -/
theorem sum_unitRow (size q : ℕ) (v : NQ) (z : ℕ → ℝ) :
    ∑ i ∈ Finset.range size, (unitRow q v).coeff i * z i = if q < size then z q else 0 := by
  have hcoeff (i : ℕ) : (unitRow q v).coeff i = if i = q then 1 else 0 := by
    unfold Row.coeff unitRow
    rcases lt_trichotomy i q with h | rfl | h
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h, h.ne]
    · simp [List.getD_eq_getElem?_getD]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp [h.ne', show i - q ≠ 0 by omega]
  simp_rw [hcoeff, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq', Finset.mem_range]

/-- The cap rows of a true option hold. -/
theorem capRows_holds {size : ℕ} {z : ℕ → ℝ} {caps : List NQ} (h : OptionHolds size z caps) :
    ∀ r ∈ capRows caps, r.Holds size z := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hr
  have hq' : q < caps.length := by simpa [capRows] using hq
  simp only [capRows, List.getElem_mapIdx]
  unfold Row.Holds
  rw [sum_unitRow]
  split
  · exact h q hq' (by assumption)
  · exact_mod_cast NQ.val_nonneg _

/-- A weighted difference of two sums over a list. -/
theorem sum_map_mul_sub {α : Type*} (l : List α) (w f g : α → ℝ) :
    (l.map fun p => w p * (f p - g p)).sum =
      (l.map fun p => f p * w p).sum - (l.map fun p => g p * w p).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- A checked dual leaf bounds the total of nonnegative masses satisfying its context. -/
theorem leafOK_sound {size : ℕ} {B : NQ} {ctx : List Row} {dual : List (ℕ × NQ)}
    (h : leafOK size B ctx dual = true) {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q)
    (hctx : ∀ r ∈ ctx, r.Holds size z) : ∑ q ∈ Finset.range size, z q ≤ B.val := by
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq] at h
  obtain ⟨⟨hidx, hload⟩, hcost⟩ := h
  have hsum := sum_le_of_dual dual size (fun p => (p.2.val : ℝ)) (fun p q => (rowAt ctx p.1).coeff q)
    (fun p => ((rowAt ctx p.1).rhs.val : ℝ)) z hz (fun p _ => by exact_mod_cast NQ.val_nonneg _)
    (fun p hp => by
      have hi := hidx p hp
      have hmem : rowAt ctx p.1 ∈ ctx := by
        simp only [rowAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some]
        exact List.getElem_mem hi
      exact hctx _ hmem)
    (fun q hq => by
      have h := cast_le (hload q hq)
      rw [NQ.val_add, NQ.val_ofNat, Nat.cast_one, Rat.cast_add, Rat.cast_one, cast_dualSum,
        cast_dualSum] at h
      simp only [NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast] at h
      have hsplit : (dual.map fun p => (p.2.val : ℝ) * (rowAt ctx p.1).coeff q).sum =
          (dual.map fun p => ((rowAt ctx p.1).pos.getD q 0 : ℝ) * p.2.val).sum -
            (dual.map fun p => ((rowAt ctx p.1).neg.getD q 0 : ℝ) * p.2.val).sum := by
        simp only [Row.coeff]
        exact sum_map_mul_sub dual _ _ _
      rw [hsplit]
      linarith)
  have hcost' := cast_le hcost
  rw [cast_dualSum] at hcost'
  simp only [NQ.val_mul, Rat.cast_mul] at hcost'
  exact hsum.trans hcost'

mutual
  /-- A checked tree bounds the total of nonnegative masses satisfying its context and
  branch hypotheses. -/
  theorem checkTree_sound {size : ℕ} {B : NQ} {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q) :
      ∀ (ctx : List Row) (t : Tree), checkTree size B ctx t = true →
        (∀ r ∈ ctx, r.Holds size z) → t.Covered size z B.val ctx →
          ∑ q ∈ Finset.range size, z q ≤ B.val
    | ctx, .leaf dual, h, hctx, _ => leafOK_sound h hz hctx
    | ctx, .receiver _, _, hctx, hcov => hcov hctx
    | ctx, .split word rhs child options, h, hctx, hcov => by
      simp only [checkTree, Bool.and_eq_true] at h
      obtain ⟨hsplit, hchild, hrest⟩ := hcov
      rcases hsplit with hword | hsome
      · refine checkTree_sound hz _ child h.1 ?_ hchild
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hctx r hr
        · rw [List.mem_singleton.mp hr]
          exact hword
      · exact checkBranches_sound hz ctx options h.2 hctx hrest hsome
  /-- A checked list of options bounds the total whenever one option holds. -/
  theorem checkBranches_sound {size : ℕ} {B : NQ} {z : ℕ → ℝ} (hz : ∀ q, 0 ≤ z q) :
      ∀ (ctx : List Row) (bs : Branches), checkBranches size B ctx bs = true →
        (∀ r ∈ ctx, r.Holds size z) → bs.Covered size z B.val ctx → bs.Some size z →
          ∑ q ∈ Finset.range size, z q ≤ B.val
    | _, .nil, _, _, _, hsome => hsome.elim
    | ctx, .cons caps child rest, h, hctx, hcov, hsome => by
      simp only [checkBranches, Bool.and_eq_true] at h
      rcases hsome with hcaps | hsome
      · refine checkTree_sound hz _ child h.1 ?_ hcov.1
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hctx r hr
        · exact capRows_holds hcaps r hr
      · exact checkBranches_sound hz ctx rest h.2 hctx hcov.2 hsome
end

/-- A checked cell bounds the total of nonnegative masses satisfying its base rows and
branch hypotheses. -/
theorem cell_sound {cutoff B : NQ} {c : Cell} (hc : cellOK cutoff B c = true) {z : ℕ → ℝ}
    (hz : ∀ q, 0 ≤ z q) (hbase : ∀ r ∈ c.base, r.row.Holds c.size z)
    (hcov : c.tree.Covered c.size z B.val c.rows) :
    ∑ q ∈ Finset.range c.size, z q ≤ B.val := by
  simp only [cellOK, Bool.and_eq_true] at hc
  refine checkTree_sound hz c.rows c.tree hc.1.1 ?_ hcov
  intro r hr
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
  exact hbase b hb

/-- The windows of a checked cell reach the minimum scale. -/
theorem cutoff_le_size {cutoff B : NQ} {c : Cell} (hc : cellOK cutoff B c = true) :
    (cutoff.val : ℝ) ≤ (c.size + 1 : ℕ) * (c.lo.val : ℝ) := by
  simp only [cellOK, Bool.and_eq_true] at hc
  have h := cast_le hc.1.2
  rwa [NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast] at h

/-- The scale interval of a checked cell is nonempty. -/
theorem lo_le_hi {cutoff B : NQ} {c : Cell} (hc : cellOK cutoff B c = true) :
    (c.lo.val : ℝ) ≤ c.hi.val := by
  simp only [cellOK, Bool.and_eq_true] at hc
  exact cast_le hc.2

/-- The maximum commutes with taking real values. -/
theorem cast_max (a b : NQ) : ((NQ.max a b).val : ℝ) = max (a.val : ℝ) (b.val : ℝ) := by
  rw [NQ.val_max, Rat.cast_max]

/-- A checked chain gives a cell at every scale from its start to its finish. -/
theorem chainOK_sound {finish : NQ} {a : ℝ} (ha : a ≤ (finish.val : ℝ)) :
    ∀ (cs : List Cell) (reach : NQ), (reach.val : ℝ) ≤ a → (reach.val : ℝ) < finish.val →
      chainOK finish reach cs = true → ∃ c ∈ cs, (c.lo.val : ℝ) ≤ a ∧ a ≤ c.hi.val := by
  intro cs
  induction cs with
  | nil =>
    intro reach _ hlt h
    exact absurd (cast_le h) (not_le.mpr hlt)
  | cons c cs ih =>
    intro reach hreach hlt h
    simp only [chainOK, Bool.and_eq_true] at h
    by_cases hhi : a ≤ (c.hi.val : ℝ)
    · exact ⟨c, by simp, (cast_le h.1).trans hreach, hhi⟩
    · have hnext : ((NQ.max reach c.hi).val : ℝ) ≤ a := by
        rw [cast_max]
        exact max_le hreach (le_of_not_ge hhi)
      have hnextlt : ((NQ.max reach c.hi).val : ℝ) < finish.val := by
        rw [cast_max]
        exact max_lt hlt ((lt_of_not_ge hhi).trans_le ha)
      obtain ⟨x, hx, hxa⟩ := ih _ hnext hnextlt h.2
      exact ⟨x, List.mem_cons_of_mem _ hx, hxa⟩

end Erdos361.Certificates.T4Generator
