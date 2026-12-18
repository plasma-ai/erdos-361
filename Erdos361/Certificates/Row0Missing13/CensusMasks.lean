module

public import Erdos361.Certificates.Row0Missing13.CensusChecker
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Data.ZMod.Basic
import Erdos361.Certificates.Kernel
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Residue masks and sumsets in the cyclic census -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row0Missing13.CensusKernel

/-- Decode a bit mask as a finite subset of the cyclic group. -/
def decode (e mask : ℕ) : Finset (ZMod e) :=
  (labels e mask).toFinset.image fun r : ℕ => (r : ZMod e)

/-- A label from the mask is a reduced residue. -/
theorem lt_of_mem_labels {e mask r : ℕ} (h : r ∈ labels e mask) : r < e := by
  exact List.mem_range.mp (List.mem_filter.mp h).1

/-- The bit at the reduced label gives membership in the decoded finset. -/
theorem mem_decode {e mask : ℕ} [NeZero e] {z : ZMod e} :
    z ∈ decode e mask ↔ mask.testBit z.val = true := by
  rw [decode, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' := List.mem_toFinset.mp hr
    rw [ZMod.val_cast_of_lt (lt_of_mem_labels hr')]
    exact (List.mem_filter.mp hr').2
  · intro hz
    exact ⟨z.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr z.val_lt, hz⟩),
      ZMod.natCast_zmod_val z⟩

/-- A reduced natural label belongs to its mask exactly when its bit is set. -/
theorem natCast_mem_decode {e mask r : ℕ} [NeZero e] (hr : r < e) :
    (r : ZMod e) ∈ decode e mask ↔ mask.testBit r = true := by
  rw [mem_decode, ZMod.val_cast_of_lt hr]

/-- The bit at a single label is its power of two. -/
theorem bit_eq (x : ℕ) : bit x = 2 ^ x := by
  rw [bit, nat_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul]

/-- The bit count is the length of the decoded label list. -/
theorem rank_eq_length (e mask : ℕ) : rank e mask = (labels e mask).length := by
  induction e generalizing mask with
  | zero => rfl
  | succ e ih =>
    have hrank : rank (e + 1) mask = mask % 2 + rank e (mask / 2) := rfl
    have hlabels : labels (e + 1) mask =
        (if mask.testBit 0 then [0] else []) ++ (labels e (mask / 2)).map Nat.succ := by
      have hbits : (mask / 2).testBit = fun i => mask.testBit (i + 1) :=
        funext (Nat.testBit_div_two mask)
      simp only [labels, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      split <;> simp [Function.comp_def, hbits]
    rw [hrank, ih, hlabels, List.length_append, List.length_map]
    rcases Nat.mod_two_eq_zero_or_one mask with h | h <;> simp [Nat.testBit_zero, h]

/-- The decoded finset has the number of visible bits. -/
theorem card_decode {e : ℕ} [NeZero e] (mask : ℕ) : (decode e mask).card = rank e mask := by
  rw [decode, Finset.card_image_of_injOn, List.toFinset_card_of_nodup, rank_eq_length]
  · exact List.nodup_range.filter _
  · intro x hx y hy h
    have he := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (lt_of_mem_labels (List.mem_toFinset.mp hx)),
      ZMod.val_cast_of_lt (lt_of_mem_labels (List.mem_toFinset.mp hy))] at he

/-- OR of masks is union of decoded sets. -/
theorem decode_or {e : ℕ} [NeZero e] (m n : ℕ) :
    decode e (Nat.lor m n) = decode e m ∪ decode e n := by
  ext z
  simp only [Finset.mem_union, mem_decode, nat_lor, Nat.testBit_or, Bool.or_eq_true]

/-- An empty mask decodes to the empty set. -/
theorem decode_zero {e : ℕ} [NeZero e] : decode e 0 = ∅ := by
  ext z
  simp [mem_decode]

/-- A set bit at a reduced label decodes to its singleton. -/
theorem decode_bit {e x : ℕ} [NeZero e] (hx : x < e) :
    decode e (bit x) = {(x : ZMod e)} := by
  ext z
  simp only [mem_decode, bit_eq, Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton]
  constructor
  · rintro rfl
    exact (ZMod.natCast_zmod_val z).symm
  · rintro rfl
    exact (ZMod.val_cast_of_lt hx).symm

/-- A list of reduced labels decodes to the finset of its residues. -/
theorem decode_maskOf {e : ℕ} [NeZero e] (xs : List ℕ) (hx : ∀ x ∈ xs, x < e) :
    decode e (maskOf xs) = xs.toFinset.image fun r : ℕ => (r : ZMod e) := by
  induction xs with
  | nil => simp [maskOf, decode_zero]
  | cons x xs ih =>
    rw [maskOf, decode_or, decode_bit (hx x (List.mem_cons_self)),
      ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)), List.toFinset_cons, Finset.image_insert,
      Finset.singleton_union]

/-- A reduced bit rotation gives translation of the decoded set. -/
theorem decode_rotate {e mask x : ℕ} [NeZero e] (hm : mask < 2 ^ e) (hx : x < e) :
    decode e (rotate e mask x) = (x : ZMod e) +ᵥ decode e mask := by
  ext z
  have hz := z.val_lt
  have htranslate : z ∈ (x : ZMod e) +ᵥ decode e mask ↔ z - (x : ZMod e) ∈ decode e mask := by
    rw [Finset.mem_vadd_finset]
    constructor
    · rintro ⟨y, hy, h⟩
      change (x : ZMod e) + y = z at h
      rwa [← h, add_comm, add_sub_cancel_right]
    · intro h
      exact ⟨_, h, by change (x : ZMod e) + (z - x) = z; abel⟩
  rw [htranslate]
  simp only [mem_decode, rotate, bit_eq, nat_mod, nat_lor, nat_shiftLeft, nat_shiftRight,
    Nat.sub_eq, Nat.testBit_mod_two_pow, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hz, decide_true, Bool.true_and]
  by_cases hle : x ≤ z.val
  · have hj : e ≤ e - x + z.val := by omega
    have hf : mask.testBit (e - x + z.val) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hj))
    have hadd : ((z.val - x : ℕ) : ZMod e) = z - x := by
      rw [Nat.cast_sub hle, ZMod.natCast_zmod_val]
    have hv : (z - (x : ZMod e)).val = z.val - x := by
      rw [← hadd, ZMod.val_cast_of_lt (by omega)]
    simp [hle, hf, hv]
  · have hadd : ((e - x + z.val : ℕ) : ZMod e) = z - x := by
      rw [Nat.cast_add, Nat.cast_sub hx.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
      ring
    have hv : (z - (x : ZMod e)).val = e - x + z.val := by
      rw [← hadd, ZMod.val_cast_of_lt (by omega)]
    simp [hle, hv]

/-- Rotated masks are below the order's bit limit. -/
theorem rotate_lt (e mask x : ℕ) : rotate e mask x < 2 ^ e := by
  unfold rotate
  rw [bit_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The sumset formed by using `n` copies of a set. -/
def power {G : Type*} [AddCommGroup G] [DecidableEq G] : ℕ → Finset G → Finset G
  | 0, _ => {0}
  | n + 1, A => power n A + A

/-- The first power is the support. -/
theorem power_one {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    power 1 A = A := by
  change (0 : Finset G) + A = A
  exact zero_add A

/-- The powers of a subset are included in the corresponding powers of the larger set. -/
theorem power_mono {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (h : A ⊆ B) (n : ℕ) : power n A ⊆ power n B := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih => exact Finset.add_subset_add ih h

/-- The `k + 1`-fold sumset of an insertion splits off the new label. -/
private theorem power_insert {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) (n : ℕ) :
    power (n + 1) (insert x A) = power (n + 1) A ∪ (x +ᵥ power n (insert x A)) := by
  induction n with
  | zero =>
    ext z
    show z ∈ power 1 (insert x A) ↔ z ∈ power 1 A ∪ (x +ᵥ power 0 (insert x A))
    rw [power_one, power_one, Finset.mem_union, Finset.mem_insert, Finset.mem_vadd_finset]
    constructor
    · rintro (rfl | hz)
      · exact Or.inr ⟨0, by simp [power], by rw [vadd_eq_add, add_zero]⟩
      · exact Or.inl hz
    · rintro (hz | ⟨y, hy, rfl⟩)
      · exact Or.inr hz
      · left
        have hy0 : y = 0 := by simpa [power] using hy
        rw [hy0, vadd_eq_add, add_zero]
  | succ n ih =>
    ext z
    rw [Finset.mem_union]
    constructor
    · intro hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
      rcases Finset.mem_insert.mp hv with rfl | hv
      · right
        exact Finset.mem_vadd_finset.mpr ⟨u, hu, add_comm _ _⟩
      · rw [ih, Finset.mem_union] at hu
        rcases hu with hu | hu
        · exact Or.inl (Finset.mem_add.mpr ⟨u, hu, v, hv, rfl⟩)
        · right
          obtain ⟨u', hu', rfl⟩ := Finset.mem_vadd_finset.mp hu
          exact Finset.mem_vadd_finset.mpr ⟨u' + v,
            Finset.mem_add.mpr ⟨u', hu', v, Finset.mem_insert_of_mem hv, rfl⟩,
            (add_assoc x u' v).symm⟩
    · rintro (hz | hz)
      · exact power_mono (Finset.subset_insert x A) _ hz
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_vadd_finset.mp hz
        exact Finset.mem_add.mpr ⟨u, hu, x, Finset.mem_insert_self _ _, add_comm _ _⟩

/-- The maintained masks are the first four powers of one support. -/
structure Represents {e : ℕ} (sums : Sums) (A : Finset (ZMod e)) : Prop where
  /-- The mask for the support decodes to the support. -/
  one : decode e sums.one = A
  /-- The second sumset decodes correctly. -/
  two : decode e sums.two = power 2 A
  /-- The third sumset decodes correctly. -/
  three : decode e sums.three = power 3 A
  /-- The fourth sumset decodes correctly. -/
  four : decode e sums.four = power 4 A
  /-- The support mask has no bits beyond the order. -/
  one_lt : sums.one < 2 ^ e
  /-- The double mask has no bits beyond the order. -/
  two_lt : sums.two < 2 ^ e
  /-- The triple mask has no bits beyond the order. -/
  three_lt : sums.three < 2 ^ e
  /-- The fourfold mask has no bits beyond the order. -/
  four_lt : sums.four < 2 ^ e

/-- The sumset update inserts the new residue in the support and updates its powers. -/
theorem Represents.extend {e x : ℕ} [NeZero e] {sums : Sums} {A : Finset (ZMod e)}
    (h : Represents sums A) (hx : x < e) :
    Represents (extend e sums x) (insert (x : ZMod e) A) := by
  have h₂ := power_insert A (x : ZMod e) 1
  have h₃ := power_insert A (x : ZMod e) 2
  have h₄ := power_insert A (x : ZMod e) 3
  rw [power_one] at h₂
  have hp : decode e (Nat.lor sums.one (bit x)) = insert (x : ZMod e) A := by
    rw [decode_or, h.one, decode_bit hx, Finset.union_comm, Finset.singleton_union]
  have hp' : Nat.lor sums.one (bit x) < 2 ^ e := Nat.or_lt_two_pow h.one_lt
    (by rw [bit_eq]; exact Nat.pow_lt_pow_right (by decide) hx)
  have hq : decode e (Nat.lor sums.two (rotate e (Nat.lor sums.one (bit x)) x)) =
      power 2 (insert (x : ZMod e) A) := by
    rw [decode_or, h.two, decode_rotate hp' hx, hp]
    exact h₂.symm
  have hq' : Nat.lor sums.two (rotate e (Nat.lor sums.one (bit x)) x) < 2 ^ e :=
    Nat.or_lt_two_pow h.two_lt (rotate_lt _ _ _)
  have ht : decode e (Nat.lor sums.three
      (rotate e (Nat.lor sums.two (rotate e (Nat.lor sums.one (bit x)) x)) x)) =
      power 3 (insert (x : ZMod e) A) := by
    rw [decode_or, h.three, decode_rotate hq' hx, hq]
    exact h₃.symm
  have ht' : Nat.lor sums.three
      (rotate e (Nat.lor sums.two (rotate e (Nat.lor sums.one (bit x)) x)) x) < 2 ^ e :=
    Nat.or_lt_two_pow h.three_lt (rotate_lt _ _ _)
  refine ⟨hp, hq, ht, ?_, hp', hq', ht', Nat.or_lt_two_pow h.four_lt (rotate_lt _ _ _)⟩
  change decode e (Nat.lor sums.four (rotate e (Nat.lor sums.three
    (rotate e (Nat.lor sums.two (rotate e (Nat.lor sums.one (bit x)) x)) x)) x)) = _
  rw [decode_or, h.four, decode_rotate ht' hx, ht]
  exact h₄.symm

end Erdos361.Certificates.Row0Missing13.CensusKernel
