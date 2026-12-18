module

public import Erdos361.Certificates.T6TripledWidths.OrdinaryCover
public import Erdos361.Certificates.T6TripledWidths.Cover
public import Erdos361.Certificates.Dense.Checker
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Erdos361.Certificates.Dense.Sound

/-! # Bridge between exhaustive triple-omission growth and the width tables -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T6TripledWidths

/-- Keys of ordinary and repaired cores, with order 50 taking its separate parity proof. -/
def knownKeys : List CoreKey := ordinaryCores.map OrdinaryCore.key ++
  (batches.map fun b => b.1.key) ++ (properBatches.map fun b => b.1.key)

/-- The recorded supports for a fixed order and target. -/
def supportsAt (d b : ℕ) : List (List ℕ) :=
  (knownKeys.filter fun c => decide (c.order = d ∧ c.target = b)).map CoreKey.support

/-- The search levels of sorted nonzero support labels, always including zero in triple tests. -/
def searchLevel (d b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => Dense.Kernel.grow d b (searchLevel d b k)

/-- Every leaf on a target-omitting search level has a width certificate in the table. -/
def levelCovered (d b k : ℕ) : Bool :=
  (searchLevel d b k).all fun l => (supportsAt d b).contains (0 :: l)

/-- Membership in the list of known keys gives an ordinary or repaired core record. -/
theorem knownKey_cases {key : CoreKey} (h : key ∈ knownKeys) :
    (∃ c ∈ ordinaryCores, c.key = key) ∨ (∃ b ∈ batches, b.1.key = key) ∨
      ∃ b ∈ properBatches, b.1.key = key := by
  simpa only [knownKeys, List.mem_append, List.mem_map, or_assoc] using h

/-- A checked search level covers any sorted support satisfying the same omissions. -/
theorem mem_knownKeys_of_search {d b k : ℕ} (hcheck : levelCovered d b k = true)
    {l : List ℕ} (hlen : l.length = k) (hsorted : l.Pairwise (· < ·))
    (hlabels : ∀ r ∈ l, 0 < r ∧ r < d)
    (hmiss : ∀ x ∈ 0 :: l, ∀ y ∈ 0 :: l, ∀ z ∈ 0 :: l, (x + y + z) % d ≠ b) :
    ⟨d, b, 0 :: l⟩ ∈ knownKeys := by
  have hlevel := Dense.mem_levels (searchLevel d b) rfl (fun _ => rfl) l hsorted hlabels hmiss
  rw [hlen] at hlevel
  have hsup := List.all_eq_true.mp hcheck l hlevel
  simp only [List.contains_iff_mem, supportsAt, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hsup
  obtain ⟨⟨e, t, support⟩, ⟨hmem, horder, htarget⟩, hsupp⟩ := hsup
  simp only at horder htarget hsupp
  rwa [horder, htarget, hsupp] at hmem

/-- A checked search level covers the cores of the given rank as finite sets of residues. -/
theorem coverFinset {d b k : ℕ} (hcheck : levelCovered d b k = true)
    {C : Finset ℕ} (hcard : C.card = k + 1) (hzero : 0 ∈ C) (hres : C ⊆ Finset.range d)
    (hmiss : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, (x + y + z) % d ≠ b) :
    ∃ l : List ℕ, l.toFinset = C ∧ ⟨d, b, l⟩ ∈ knownKeys := by
  let l := (C.erase 0).sort (· ≤ ·)
  have hlist : (0 :: l).toFinset = C := by
    rw [List.toFinset_cons, Finset.sort_toFinset, Finset.insert_erase hzero]
  have hlen : l.length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem hzero, hcard]
    omega
  have hlabels (r : ℕ) (hr : r ∈ l) : 0 < r ∧ r < d := by
    obtain ⟨hne, hrC⟩ := Finset.mem_erase.mp (Finset.mem_sort _ |>.mp hr)
    exact ⟨Nat.pos_of_ne_zero hne, Finset.mem_range.mp (hres hrC)⟩
  have hmem (x : ℕ) (hx : x ∈ 0 :: l) : x ∈ C := hlist ▸ List.mem_toFinset.mpr hx
  exact ⟨0 :: l, hlist, mem_knownKeys_of_search hcheck hlen (Dense.sort_pairwise _) hlabels
    (fun x hx y hy z hz => hmiss x (hmem x hx) y (hmem y hy) z (hmem z hz))⟩

/-- Transfer the checked coverage to a finite subset of the actual cyclic quotient. -/
theorem coverZMod {d b k : ℕ} [NeZero d] (hcheck : levelCovered d b k = true)
    {C : Finset (ZMod d)} (hcard : C.card = k + 1) (hzero : 0 ∈ C)
    (hmiss : (b : ZMod d) ∉ (C + C) + C) :
    ∃ l : List ℕ, l.toFinset = C.image ZMod.val ∧ ⟨d, b, l⟩ ∈ knownKeys := by
  have hcard' : (C.image ZMod.val).card = k + 1 :=
    (Finset.card_image_of_injective _ (ZMod.val_injective d)).trans hcard
  have hzero' : 0 ∈ C.image ZMod.val := Finset.mem_image.mpr ⟨0, hzero, ZMod.val_zero⟩
  have hrange : C.image ZMod.val ⊆ Finset.range d := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr x.val_lt
  have hpre (r : ℕ) (hr : r ∈ C.image ZMod.val) : (r : ZMod d) ∈ C := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    simpa only [ZMod.natCast_zmod_val] using hx
  refine coverFinset hcheck hcard' hzero' hrange fun x hx y hy z hz h => hmiss ?_
  have hcast := congrArg (fun n : ℕ => (n : ZMod d)) h
  simp only [ZMod.natCast_mod, Nat.cast_add] at hcast
  exact Finset.mem_add.mpr ⟨(x : ZMod d) + y,
    Finset.mem_add.mpr ⟨x, hpre x hx, y, hpre y hy, rfl⟩, z, hpre z hz, hcast⟩

end Erdos361.Certificates.T6TripledWidths
