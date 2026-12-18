module

public import Erdos361.Certificates.A15Powers.Checker
public import Erdos361.Certificates.T6TripledWidths.TripleSearch
import Erdos361.Certificates.Dense.Sound
import Mathlib.Data.Finset.Sort
import Lean.Elab.Tactic.Omega

/-!
# Cores of the mixed sixfold word on the 420 class

A violation of `2 z(s - 3a) + z(s - 4a) ≤ 14a/25` fixes a quotient of order `e` with inputs
`0 ∈ Y ⊆ X` whose word `2(2X + Y)` omits the target. Kneser and the complementary pairs
leave the ranks `mixedRanks`, and a unit carries the target to one of `mixedTargets e`.
The `T6TripledWidths` search reaches every `X ∋ 0` of the given size whose triple sums omit
the target. At each leaf, either `X` is listed or every
`Y` of the given size inside `X` has a word reaching the target. `mixed_listed` transfers a
passing search to `ZMod e`. The listed cores are scored by `A15Powers.supportScoreOK` with
`mixedGate`: tails of `2X` and `3X` from the sample `7/23 - 3 · 33/800` and widths counted at
`7/23`, with total `3e/55`.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T5bMixedSix

open A15Powers T6TripledWidths

/-- The ranks `(e, |X|, |Y|)` of a violating quotient. -/
def mixedRanks : List (ℕ × ℕ × ℕ) :=
  [(8, 2, 1), (9, 2, 2), (11, 3, 1), (13, 3, 2), (16, 3, 3), (16, 4, 1), (17, 4, 2), (19, 4, 3),
    (19, 5, 1), (23, 5, 3), (23, 6, 1)]

/-- The normalized targets of each order: `gcd(b, e)` for the targets `b` divisible by
`gcd(e, 420)`. -/
def mixedTargets : ℕ → List ℕ
  | 8 => [4]
  | 9 => [3]
  | 16 => [4, 8]
  | _ => [1]

/-- The gate counting the widths at `7/23` with the tails of `2X` and `3X` from the sample
`7/23 - 3 · 33/800`, least scale `33/800` and total `3e/55`. -/
def mixedGate (e b : ℕ) : Gate :=
  ⟨e, b, 6, 3, NQ.ofFrac 33 800, NQ.ofFrac 33 800, NQ.ofNat 0, NQ.ofFrac 7 23,
    NQ.ofFrac (3 * e) 55, some (NQ.ofFrac 3323 18400)⟩

/-- The binary mask of the listed residues. Each step uses the mask once, so the kernel
evaluates it in linear time. -/
def maskOf (l : List ℕ) : ℕ := l.foldl (fun m i => Nat.lor m (Nat.shiftLeft 1 i)) 0

/-- The sums of two lists modulo `e`. -/
def sumList (e : ℕ) (L M : List ℕ) : List ℕ := L.flatMap fun x => M.map fun y => (x + y) % e

/-- No two members of `L`, equal or not, sum to `b` modulo `e`. -/
def pairMisses (e b : ℕ) (L : List ℕ) : Bool :=
  Nat.beq (Nat.land (maskOf L) (maskOf (L.map fun h => (b + e - h) % e))) 0

/-- A leaf of the search: the word `4X` reaches the target, the support is listed, or every
`Y` of size `k` inside it has a word `2(2X + Y)` reaching the target. -/
def mixedLeaf (e b k : ℕ) (cores : List (List ℕ)) (xs : List ℕ) : Bool :=
  !pairMisses e b (sumList e (0 :: xs) (0 :: xs)) || cores.any (sameSet (0 :: xs)) ||
    (List.sublistsLen (k - 1) xs).all fun ys =>
      !pairMisses e b (sumList e (sumList e (0 :: xs) (0 :: xs)) (0 :: ys))

/-- Every support of `j` residues containing zero is listed or has no `Y` of size `k` whose
word omits the target. -/
def mixedSearch (e b j k : ℕ) (cores : List (List ℕ)) : Bool :=
  tripleSearch e b (mixedLeaf e b k cores) (j - 1) 1 [] (initBits e b)

/-- The listed cores of one order and target. -/
def casesAt (cases : List (ℕ × ℕ × List ℕ × List Choice)) (e b : ℕ) : List (List ℕ) :=
  (cases.filter fun c => c.1 == e && c.2.1 == b).map fun c => c.2.2.1

private theorem rankChecked : ∀ (e j k : Fin 25), 0 < e.val → ¬ e.val ∣ 420 → 1 ≤ k.val →
    k.val ≤ j.val → 14 * e.val < 25 * (2 * j.val + k.val) →
    2 * (2 * j.val + k.val - 2) + (if e.val % 2 = 0 then 2 else 1) ≤ e.val →
    (e.val, j.val, k.val) ∈ mixedRanks := by
  decide +kernel

/-- **The ranks.** Outside the divisors of 420, the violation `14e < 25(2j + k)` and the
Kneser bound `2(2j + k - 2) + f ≤ e` leave the listed ranks. -/
theorem mixed_rank {e j k : ℕ} (he : 0 < e) (hD : ¬ e ∣ 420) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hviol : 14 * e < 25 * (2 * j + k))
    (hkneser : 2 * (2 * j + k - 2) + (if e % 2 = 0 then 2 else 1) ≤ e) :
    (e, j, k) ∈ mixedRanks := by
  have hf : 1 ≤ (if e % 2 = 0 then 2 else 1) := by split <;> omega
  have he' : e < 25 := by omega
  exact rankChecked ⟨e, he'⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ he hD hk hkj hviol hkneser

private theorem ranksChecked : mixedRanks.all (fun r =>
    decide (25 * (2 * r.2.1 + r.2.2 - 1) ≤ 14 * r.1) &&
    (mixedTargets r.1).all (fun t => decide (0 < t ∧ t < r.1)) &&
    (List.range r.1).all fun v => !(decide (0 < v) && v % Nat.gcd r.1 420 == 0) ||
      (List.range r.1).any fun u => Nat.gcd u r.1 == 1 && (mixedTargets r.1).contains (u * v % r.1)) =
      true := by
  decide +kernel

/-- Every rank has excess at most one fiber: `2j + k - 1 ≤ 14e/25`. -/
theorem mixed_rank_excess {e j k : ℕ} (h : (e, j, k) ∈ mixedRanks) : 25 * (2 * j + k - 1) ≤ 14 * e := by
  have := List.all_eq_true.mp ranksChecked _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1

/-- The normalized targets lie strictly between zero and the order. -/
theorem mixed_target_bounds {e j k t : ℕ} (h : (e, j, k) ∈ mixedRanks) (ht : t ∈ mixedTargets e) :
    0 < t ∧ t < e := by
  have := List.all_eq_true.mp ranksChecked _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact this.1.2 t ht

/-- A unit carries every nonzero target divisible by `gcd(e, 420)` to a normalized target. -/
theorem exists_normalizer {e j k : ℕ} [NeZero e] (h : (e, j, k) ∈ mixedRanks) (b : ZMod e)
    (hb : b ≠ 0) (hdvd : Nat.gcd e 420 ∣ b.val) :
    ∃ u t : ℕ, IsUnit (u : ZMod e) ∧ t ∈ mixedTargets e ∧ (u : ZMod e) * b = t := by
  have hall := List.all_eq_true.mp ranksChecked _ h
  simp only [Bool.and_eq_true, List.all_eq_true] at hall
  have hv := hall.2 b.val (List.mem_range.mpr (ZMod.val_lt b))
  have hpos : 0 < b.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero b).mpr hb)
  have hmod : b.val % Nat.gcd e 420 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp only [hpos, decide_true, hmod, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hv
  obtain ⟨u, -, hu, ht⟩ := hv
  refine ⟨u, u * b.val % e, (ZMod.isUnit_iff_coprime u e).mpr hu, ht, ?_⟩
  rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]

/-- The mask of a list extends the mask it starts from. -/
private theorem testBit_foldl (l : List ℕ) (m i : ℕ) :
    (l.foldl (fun m i => Nat.lor m (Nat.shiftLeft 1 i)) m).testBit i = true ↔
      m.testBit i = true ∨ i ∈ l := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    change (m ||| 1 <<< x).testBit i = true ∨ i ∈ l ↔ _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((h | rfl) | h) <;> simp_all
    · rintro (h | rfl | h) <;> simp_all

/-- Reading the mask of a list. -/
theorem testBit_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = true ↔ i ∈ l := by
  rw [maskOf, testBit_foldl]
  simp

/-- The members of a list of sums are reduced. -/
theorem lt_of_mem_sumList {e x : ℕ} [NeZero e] {L M : List ℕ} (hx : x ∈ sumList e L M) : x < e := by
  simp only [sumList, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨y, -, z, -, rfl⟩ := hx
  exact Nat.mod_lt _ (NeZero.pos e)

/-- A member of a list of sums is a sum in the quotient. -/
theorem cast_of_mem_sumList {e x : ℕ} {L M : List ℕ} (hx : x ∈ sumList e L M) :
    ∃ y ∈ L, ∃ z ∈ M, (x : ZMod e) = y + z := by
  simp only [sumList, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  exact ⟨y, hy, z, hz, by rw [ZMod.natCast_mod, Nat.cast_add]⟩

/-- A failed pair test exhibits two members summing to the target in the quotient. -/
theorem exists_pair_of_pairMisses {e b : ℕ} {L : List ℕ} (hL : ∀ x ∈ L, x < e)
    (h : pairMisses e b L = false) : ∃ x ∈ L, ∃ y ∈ L, (x : ZMod e) + y = b := by
  have hne : Nat.land (maskOf L) (maskOf (L.map fun h => (b + e - h) % e)) ≠ 0 := by
    intro h0
    rw [pairMisses, h0] at h
    exact Bool.noConfusion h
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
  change (maskOf L &&& maskOf (L.map fun h => (b + e - h) % e)).testBit i = true at hi
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskOf, testBit_maskOf, List.mem_map] at hi
  obtain ⟨hiL, x, hx, rfl⟩ := hi
  refine ⟨x, hx, _, hiL, ?_⟩
  rw [ZMod.natCast_mod, Nat.cast_sub (by have := hL x hx; omega), Nat.cast_add, ZMod.natCast_self]
  ring

private theorem toFinset_eq_of_sameSet {l m : List ℕ} (h : sameSet l m = true) :
    l.toFinset = m.toFinset := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext x
  simp only [List.mem_toFinset]
  exact ⟨h.1 x, h.2 x⟩

/-- **Listed cores.** If the search passes, every `X` of `j` residues modulo `e` with some
`0 ∈ Y ⊆ X` of `k` residues whose word `2(2X + Y)` omits the target is listed. -/
theorem mixed_listed {e b j k : ℕ} [NeZero e] {cores : List (List ℕ)}
    (hcheck : mixedSearch e b j k cores = true) (hb : b < e) {X Y : Finset (ZMod e)}
    (hX : X.card = j) (hY : Y.card = k) (hY₀ : 0 ∈ Y) (hYX : Y ⊆ X)
    (hmiss : (b : ZMod e) ∉ (X + X + Y) + (X + X + Y)) :
    ∃ c ∈ cores, c.toFinset.image (Nat.cast : ℕ → ZMod e) = X := by
  classical
  have hX₀ : (0 : ZMod e) ∈ X := hYX hY₀
  let F := X.image ZMod.val
  let l := (F.erase 0).sort (· ≤ ·)
  have hF₀ : (0 : ℕ) ∈ F := Finset.mem_image.mpr ⟨0, hX₀, ZMod.val_zero⟩
  have hlist : (0 :: l).toFinset = F := by
    rw [List.toFinset_cons, Finset.sort_toFinset, Finset.insert_erase hF₀]
  have hcardF : F.card = j := (Finset.card_image_of_injective _ (ZMod.val_injective e)).trans hX
  have hlen : l.length = j - 1 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem hF₀, hcardF]
  have hlabels (r : ℕ) (hr : r ∈ l) : 0 < r ∧ r < e := by
    obtain ⟨hne, hrF⟩ := Finset.mem_erase.mp ((Finset.mem_sort _).mp hr)
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hrF
    exact ⟨Nat.pos_of_ne_zero hne, w.val_lt⟩
  let L := 0 :: l.reverse
  have hL (r : ℕ) : r ∈ L ↔ r ∈ F := by
    rw [← hlist, List.mem_toFinset]
    simp [L]
  have hval (x : ZMod e) : x ∈ X ↔ x.val ∈ L := by
    rw [hL]
    exact ⟨fun h => Finset.mem_image_of_mem _ h, fun h => by
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      rwa [← ZMod.val_injective e he]⟩
  have hcast (r : ℕ) (hr : r ∈ L) : (r : ZMod e) ∈ X := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ((hL r).mp hr)
    simpa only [ZMod.natCast_zmod_val] using hy
  have hinner {x y z : ZMod e} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ Y) : x + y + z ∈ X + X + Y :=
    Finset.mem_add.mpr ⟨x + y, Finset.mem_add.mpr ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
  have hbad (x : ℕ) (hx : x ∈ 0 :: l) (y : ℕ) (hy : y ∈ 0 :: l) (z : ℕ) (hz : z ∈ 0 :: l) :
      (x + y + z) % e ≠ b := by
    have hm (w : ℕ) (hw : w ∈ 0 :: l) : (w : ZMod e) ∈ X := hcast w (by simpa [L] using hw)
    intro h
    have hc := congrArg (fun n : ℕ => (n : ZMod e)) h
    simp only [ZMod.natCast_mod, Nat.cast_add] at hc
    apply hmiss
    refine Finset.mem_add.mpr ⟨(x : ZMod e) + y + 0, hinner (hm x hx) (hm y hy) hY₀,
      (z : ZMod e) + 0 + 0, hinner (hm z hz) hX₀ hY₀, ?_⟩
    rw [← hc]
    ring
  have hleaf := tripleSearch_root hb hcheck hlen (Dense.sort_pairwise _) hlabels hbad
  have himg : L.toFinset.image (Nat.cast : ℕ → ZMod e) = X := by
    ext x
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hcast r hr
    · intro hx
      exact ⟨x.val, (hval x).mp hx, ZMod.natCast_zmod_val x⟩
  have hpair (x : ℕ) (hx : x ∈ sumList e L L) : (x : ZMod e) ∈ X + X + Y := by
    obtain ⟨y, hy, z, hz, hyz⟩ := cast_of_mem_sumList hx
    rw [hyz, ← add_zero ((y : ZMod e) + z)]
    exact hinner (hcast y hy) (hcast z hz) hY₀
  unfold mixedLeaf at hleaf
  rcases Bool.or_eq_true _ _ |>.mp hleaf with hfirst | hall
  · rcases Bool.or_eq_true _ _ |>.mp hfirst with hfour | hlisted
    · exfalso
      obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair_of_pairMisses (fun x hx => lt_of_mem_sumList hx)
        (by simpa using hfour)
      exact hmiss (hxy ▸ Finset.add_mem_add (hpair x hx) (hpair y hy))
    · obtain ⟨c, hc, hsame⟩ := List.any_eq_true.mp hlisted
      exact ⟨c, hc, (congrArg (fun s : Finset ℕ => s.image (Nat.cast : ℕ → ZMod e))
        (toFinset_eq_of_sameSet hsame)).symm.trans himg⟩
  · exfalso
    -- The nonzero residues of `Y`, in the order of the search's list.
    let ys := l.reverse.filter fun v : ℕ => decide ((v : ZMod e) ∈ Y)
    have hnodup : l.reverse.Nodup := List.nodup_reverse.mpr (Finset.sort_nodup _ _)
    have hys : ys.toFinset = (Y.erase 0).image ZMod.val := by
      ext v
      simp only [ys, List.mem_toFinset, List.mem_filter, List.mem_reverse, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hv, hvY⟩
        obtain ⟨hv₀, hv₁⟩ := hlabels v hv
        refine ⟨v, ⟨fun h => ?_, hvY⟩, ZMod.val_natCast_of_lt hv₁⟩
        have := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hv₁, ZMod.val_zero] at this
        omega
      · rintro ⟨y, ⟨hy₀, hyY⟩, rfl⟩
        refine ⟨?_, by simpa only [ZMod.natCast_zmod_val] using hyY⟩
        have hF : y.val ∈ F.erase 0 := Finset.mem_erase.mpr
          ⟨(ZMod.val_ne_zero y).mpr hy₀, Finset.mem_image_of_mem _ (hYX hyY)⟩
        exact (Finset.mem_sort _).mpr hF
    have hylen : ys.length = k - 1 := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _), hys,
        Finset.card_image_of_injective _ (ZMod.val_injective e), Finset.card_erase_of_mem hY₀, hY]
    have hmem : ys ∈ List.sublistsLen (k - 1) l.reverse :=
      List.mem_sublistsLen.mpr ⟨List.filter_sublist, hylen⟩
    have hyY (v : ℕ) (hv : v ∈ 0 :: ys) : (v : ZMod e) ∈ Y := by
      rcases List.mem_cons.mp hv with rfl | hv
      · simpa using hY₀
      · exact of_decide_eq_true (List.mem_filter.mp hv).2
    have hH (x : ℕ) (hx : x ∈ sumList e (sumList e L L) (0 :: ys)) : (x : ZMod e) ∈ X + X + Y := by
      obtain ⟨y, hy, z, hz, hyz⟩ := cast_of_mem_sumList hx
      obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := cast_of_mem_sumList hy
      rw [hyz, hy]
      exact hinner (hcast y₁ hy₁) (hcast y₂ hy₂) (hyY z hz)
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair_of_pairMisses (fun x hx => lt_of_mem_sumList hx)
      (by simpa using List.all_eq_true.mp hall ys hmem)
    exact hmiss (hxy ▸ Finset.add_mem_add (hH x hx) (hH y hy))

end Erdos361.Certificates.T5bMixedSix
