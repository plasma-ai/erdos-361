module

public import Erdos361.Certificates.T6Order50.FastBits
public import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-! # Pruned odd-fiber search at order 50 -/

@[expose] public section

namespace Erdos361.Certificates.T6Order50

/-- Set the bits of `r + x` modulo 25 for all labels `x` in `xs`. -/
def addPairs (r : ℕ) (xs : List ℕ) (bits : ℕ) : ℕ :=
  xs.foldr (fun x mask => markBit mask ((r + x) % 25)) bits

/-- The bit mask of the doubled support modulo 25. -/
def doubleBits : List ℕ → ℕ
  | [] => 0
  | r :: xs => addPairs r (r :: xs) (doubleBits xs)

/-- Count the doubled residues stored in a bit mask. -/
def rank (bits : ℕ) : ℕ := countBits 25 bits

/-- Prune a partial odd support if it hits the target or has more than 17 doubled labels. -/
def keep (bits : ℕ) : Bool :=
  !readBit bits 10 && Nat.ble (rank bits) 17

/-- Enumerate reverse sorted extensions of the current odd support, with `left` labels to add. -/
def search (left next : ℕ) (odd : List ℕ) (bits : ℕ) : List (List ℕ) :=
  match left with
  | 0 => if rank bits = 17 then [odd] else []
  | left + 1 =>
    (List.range' next (26 - next - (left + 1))).flatMap fun r =>
      let updated := addPairs r (r :: odd) bits
      if keep updated then search left (r + 1) (r :: odd) updated else []

/-- The doubled residues as a finite set, for the monotonicity of pruning. -/
def doubledResidues (xs : List ℕ) : Finset ℕ :=
  ((List.range 25).filter (doubleBits xs).testBit).toFinset

/-- A bit is retained or is set by one of the added pairs. -/
theorem testBit_addPairs (r : ℕ) (xs : List ℕ) (bits i : ℕ) :
    (addPairs r xs bits).testBit i = true ↔
      bits.testBit i = true ∨ ∃ x ∈ xs, (r + x) % 25 = i := by
  induction xs with
  | nil => simp [addPairs]
  | cons x xs ih =>
    change (markBit (addPairs r xs bits) ((r + x) % 25)).testBit i = true ↔ _
    rw [testBit_markBit, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp only [List.mem_cons, exists_eq_or_imp]
    aesop

/-- Reading the doubled bit mask agrees with the pair-sum predicate. -/
theorem testBit_doubleBits (xs : List ℕ) (i : ℕ) :
    (doubleBits xs).testBit i = true ↔ ∃ x ∈ xs, ∃ y ∈ xs, (x + y) % 25 = i := by
  induction xs with
  | nil => simp [doubleBits]
  | cons x xs ih =>
    rw [doubleBits, testBit_addPairs, ih]
    constructor
    · rintro (⟨a, ha, b, hb, hab⟩ | ⟨b, hb, he⟩)
      · exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab⟩
      · exact ⟨x, by simp, b, hb, he⟩
    · intro ⟨a, ha, b, hb, he⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr ⟨b, hb, he⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inr ⟨a, ha, by simpa [Nat.add_comm] using he⟩
        · exact Or.inl ⟨a, ha, b, hb, he⟩

/-- The bit rank equals the cardinality of the doubled residues. -/
theorem rank_eq_card (xs : List ℕ) : rank (doubleBits xs) = (doubledResidues xs).card := by
  have hn := (List.nodup_range (n := 25)).filter (doubleBits xs).testBit
  rw [doubledResidues, List.toFinset_card_of_nodup hn, rank, countBits_eq_length]

/-- The bit-rank test is the cardinality bound on the doubled residues. -/
theorem keep_iff (xs : List ℕ) :
    keep (doubleBits xs) = true ↔
      (doubleBits xs).testBit 10 = false ∧ (doubledResidues xs).card ≤ 17 := by
  simp [keep, readBit_eq_testBit, rank_eq_card]

/-- Any subset of a support that passes the pruning test passes as well. -/
theorem keep_of_subset {xs ys : List ℕ} (hsub : xs ⊆ ys)
    (hkeep : keep (doubleBits ys) = true) : keep (doubleBits xs) = true := by
  rw [keep_iff] at hkeep ⊢
  have hb (r : ℕ) (hr : (doubleBits xs).testBit r = true) :
      (doubleBits ys).testBit r = true := by
    obtain ⟨x, hx, y, hy, he⟩ := (testBit_doubleBits xs r).mp hr
    exact (testBit_doubleBits ys r).mpr ⟨x, hsub hx, y, hsub hy, he⟩
  refine ⟨?_, (Finset.card_le_card ?_).trans hkeep.2⟩
  · cases h : (doubleBits xs).testBit 10 with
    | false => rfl
    | true =>
      have hfalse := hb 10 h
      simp [hkeep.1] at hfalse
  · intro r hr
    simp only [doubledResidues, List.mem_toFinset, List.mem_filter] at hr ⊢
    exact ⟨hr.1, hb r hr.2⟩

/-- A strict list of `k` labels at least `start` and below 25 needs at least `k` places. -/
theorem length_bound (xs : List ℕ) (start : ℕ) (hs : start ≤ 25)
    (hp : xs.Pairwise (· < ·)) (hl : ∀ x ∈ xs, start ≤ x ∧ x < 25) :
    start + xs.length ≤ 25 := by
  induction xs generalizing start with
  | nil => simpa using hs
  | cons x xs ih =>
    obtain ⟨hx, hx'⟩ := hl x (by simp)
    rw [List.pairwise_cons] at hp
    have hi := ih (x + 1) (by omega) hp.2 fun y hy =>
      ⟨hp.1 y hy, (hl y (by simp [hy])).2⟩
    simp only [List.length_cons]
    omega

/-- The pruned search includes every admissible sorted completion. -/
theorem search_complete (xs : List ℕ) (next : ℕ) (odd : List ℕ)
    (hp : xs.Pairwise (· < ·)) (hl : ∀ x ∈ xs, next ≤ x ∧ x < 25)
    (hk : keep (doubleBits (xs.reverse ++ odd)) = true)
    (hr : (doubledResidues (xs.reverse ++ odd)).card = 17) :
    xs.reverse ++ odd ∈ search xs.length next odd (doubleBits odd) := by
  induction xs generalizing next odd with
  | nil => simpa [search, rank_eq_card] using hr
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    obtain ⟨hx, hx'⟩ := hl x (by simp)
    have hlt (y : ℕ) (hy : y ∈ xs) : x + 1 ≤ y ∧ y < 25 :=
      ⟨hp.1 y hy, (hl y (by simp [hy])).2⟩
    have hlen := length_bound xs (x + 1) (by omega) hp.2 hlt
    have he : (x :: xs).reverse ++ odd = xs.reverse ++ x :: odd := by simp
    rw [he] at hk hr ⊢
    have hkeep : keep (doubleBits (x :: odd)) = true :=
      keep_of_subset (fun _ hy => List.mem_append_right _ hy) hk
    simp only [List.length_cons, search, List.mem_flatMap]
    refine ⟨x, List.mem_range'_1.mpr ⟨hx, by omega⟩, ?_⟩
    change xs.reverse ++ x :: odd ∈ if keep (doubleBits (x :: odd)) then _ else _
    rw [ite_eq_left hkeep]
    exact ih (x + 1) (x :: odd) hp.2 hlt hk hr

end Erdos361.Certificates.T6Order50
