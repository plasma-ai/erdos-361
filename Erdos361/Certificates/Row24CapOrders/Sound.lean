module

public import Erdos361.Certificates.Row24CapOrders.Checker
public import Erdos361.Certificates.Row24CapOrders.Rows
public import Mathlib.Data.Finset.Sort
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Soundness of the checker of the small-order pair cap of row 24

`bound_of_blocks`: if the blocks of an index `e` list the cores of `Kernel.cores` and pass
`blockOK` at two points `p₀`, `p₁` that describe a cell at the cutoffs `s₀ < s₁`, then every
branch `(C, Π)` of that index has objective at most `(5s - 1)/11` for every `s ∈ [s₀, s₁]`:
nonnegative masses `μ` that satisfy the rows `BranchRows` of the branch at `s` have
`(μ 0 + ∑_{r ∈ Π} μ r)/e ≤ (5s - 1)/11`.

The proof finds the certificate of a branch from the labels of `C` and `Π` and applies it by
`sum_le_of_dual_finset`, with one variable for each label of `0 :: Π`. Each certified row is an
instance of a row of `BranchRows` with right side `realRhs` at `s`. That right side is a convex
function of `s`, so it is at most the chord between its values at `s₀` and `s₁`, and each of
those is at most the checked `Nat` right side at its point. The target `(5s - 1)/11` is affine,
so the two checked costs bound the objective at `s`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24CapOrders

namespace Kernel

/-- `mem` decides membership. -/
theorem mem_iff (x : ℕ) (l : List ℕ) : mem x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons y l ih =>
    rw [mem, Bool.or_eq_true, ih, List.mem_cons]
    cases h : Nat.beq x y
    · simp [Nat.ne_of_beq_eq_false h]
    · simp [Nat.eq_of_beq_eq_true h]

/-- `count` counts copies. -/
theorem count_eq (x : ℕ) (l : List ℕ) : count x l = l.count x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [count, cond_beq, List.count_cons, ih]
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]

/-- `sum` is `List.sum`. -/
theorem sum_eq (l : List ℕ) : sum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [sum, List.sum_cons, ih, Nat.add_eq]

/-- `reflect e b x` is the label of `b - x`. -/
theorem natCast_reflect (e b x : ℕ) [NeZero e] :
    ((reflect e b x : ℕ) : ZMod e) = b - x := by
  have he : ((e - 1 : ℕ) : ZMod e) = -1 := by
    rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [show reflect e b x = (b + (e - 1) * x) % e from rfl, ZMod.natCast_mod]
  push_cast [he]
  ring

/-- The load of a label, divided by the common denominator, is the weighted sum of the
coefficients. -/
theorem load_div (rows : List Row) (scale t : ℕ) :
    (rows.map fun r => ((r.weight : ℝ) / scale) * (coeff r t : ℝ)).sum =
      (load t rows : ℝ) / scale := by
  induction rows with
  | nil => simp [load]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, load, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

/-- The weighted chords of the right sides are the chord of the two costs. -/
theorem cost_chord (e : ℕ) (p₀ p₁ : Point) (l : ℝ) (rows : List Row) (scale : ℕ) :
    (rows.map fun r => ((r.weight : ℝ) / scale) *
      (l * ((rhs e p₀ r.family r.word.length : ℝ) / p₀.unit) +
        (1 - l) * ((rhs e p₁ r.family r.word.length : ℝ) / p₁.unit))).sum =
      l * ((cost e p₀ rows : ℝ) / (p₀.unit * scale)) +
        (1 - l) * ((cost e p₁ rows : ℝ) / (p₁.unit * scale)) := by
  induction rows with
  | nil => simp [cost]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, cost, cost, Nat.add_eq, Nat.mul_eq, Nat.add_eq,
      Nat.mul_eq]
    push_cast
    ring

/-- Truncated subtraction is the positive part of the difference. -/
theorem cast_sub (x y : ℕ) : ((Nat.sub x y : ℕ) : ℝ) = max 0 ((x : ℝ) - y) := by
  rcases le_total y x with h | h
  · rw [Nat.sub_eq, Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

end Kernel

/-- The right side of a row of a family with a word of length `k` at the index `e`, with the
constant `1` scaled to `u`. At `u = 1` these are the right sides of `BranchRows`. -/
noncomputable def realRhs (e : ℕ) (u s c a₀ : ℝ) : Family → ℕ → ℝ
  | .pack, _ => s - a₀
  | .dense, _ => if e = 11 then max (s - (u - 2 * s) / 2) (s / 2 - a₀ / 4)
      else max (s - (3 * u - 4 * s) / 11 / 2) (s / 2 - a₀ / 4)
  | .tail, k => k * s - u + c
  | .zero, k => s + max 0 (k * s - u) + max 0 (c - s)
  | .receiver, k => k * s - u + max 0 (c - s) + max 0 (u - (k - 1) * s - a₀)

/-- A point describes the cell `(c, a₀)` at the cutoff `s`: its unit is positive, its cutoff,
ceiling and least scale are exact, its dense-zero bounds are at least those of `BranchRows`, and
its target is at most `(5s - 1)/11`. -/
structure PointAt (p : Point) (s c a₀ : ℝ) : Prop where
  unit_pos : 0 < p.unit
  s_eq : (p.s : ℝ) = p.unit * s
  c_eq : (p.c : ℝ) = p.unit * c
  a0_eq : (p.a0 : ℝ) = p.unit * a₀
  dense11 : p.unit * max (s - (1 - 2 * s) / 2) (s / 2 - a₀ / 4) ≤ p.dense11
  dense13 : p.unit * max (s - (3 - 4 * s) / 11 / 2) (s / 2 - a₀ / 4) ≤ p.dense13
  target : (p.target : ℝ) ≤ p.unit * ((5 * s - 1) / 11)

/-- The right sides are homogeneous of degree one. -/
theorem realRhs_smul (e : ℕ) {t : ℝ} (ht : 0 ≤ t) (u s c a₀ : ℝ) (f : Family) (k : ℕ) :
    realRhs e (t * u) (t * s) (t * c) (t * a₀) f k = t * realRhs e u s c a₀ f k := by
  have hmax (x y : ℝ) : max (t * x) (t * y) = t * max x y := (mul_max_of_nonneg x y ht).symm
  have hpos (x : ℝ) : max 0 (t * x) = t * max 0 x := by
    rw [← hmax, mul_zero]
  cases f with
  | pack => simp only [realRhs]; ring
  | dense =>
    simp only [realRhs]
    split_ifs <;> rw [← hmax] <;> congr 1 <;> ring
  | tail => simp only [realRhs]; ring
  | zero =>
    simp only [realRhs]
    rw [show (k : ℝ) * (t * s) - t * u = t * (k * s - u) by ring,
      show t * c - t * s = t * (c - s) by ring, hpos, hpos]
    ring
  | receiver =>
    simp only [realRhs]
    rw [show t * c - t * s = t * (c - s) by ring,
      show t * u - ((k : ℝ) - 1) * (t * s) - t * a₀ = t * (u - (k - 1) * s - a₀) by ring,
      hpos, hpos]
    ring

/-- The maximum of two affine functions lies below its chord. -/
theorem max_le_chord {l x y x₀ y₀ x₁ y₁ : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1)
    (hx : x = l * x₀ + (1 - l) * x₁) (hy : y = l * y₀ + (1 - l) * y₁) :
    max x y ≤ l * max x₀ y₀ + (1 - l) * max x₁ y₁ := by
  have hl' : 0 ≤ 1 - l := by linarith
  refine max_le ?_ ?_
  · rw [hx]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hl₀)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hl')
  · rw [hy]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hl₀)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hl')

/-- Every right side lies below its chord between two cutoffs. -/
theorem realRhs_le_chord (e : ℕ) {l s₀ s₁ : ℝ} (c a₀ : ℝ) (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1)
    (f : Family) (k : ℕ) :
    realRhs e 1 (l * s₀ + (1 - l) * s₁) c a₀ f k ≤
      l * realRhs e 1 s₀ c a₀ f k + (1 - l) * realRhs e 1 s₁ c a₀ f k := by
  have h0 : (0 : ℝ) = l * 0 + (1 - l) * 0 := by ring
  cases f with
  | pack => simp only [realRhs]; linarith
  | dense =>
    simp only [realRhs]
    split_ifs
    · exact max_le_chord hl₀ hl₁ (by ring) (by ring)
    · exact max_le_chord hl₀ hl₁ (by ring) (by ring)
  | tail => simp only [realRhs]; linarith
  | zero =>
    simp only [realRhs]
    have h₁ := max_le_chord (x := 0) (y := (k : ℝ) * (l * s₀ + (1 - l) * s₁) - 1) (x₀ := 0)
      (y₀ := (k : ℝ) * s₀ - 1) (x₁ := 0) (y₁ := (k : ℝ) * s₁ - 1) hl₀ hl₁ h0 (by ring)
    have h₂ := max_le_chord (x := 0) (y := c - (l * s₀ + (1 - l) * s₁)) (x₀ := 0)
      (y₀ := c - s₀) (x₁ := 0) (y₁ := c - s₁) hl₀ hl₁ h0 (by ring)
    linarith
  | receiver =>
    simp only [realRhs]
    have h₁ := max_le_chord (x := 0) (y := c - (l * s₀ + (1 - l) * s₁)) (x₀ := 0)
      (y₀ := c - s₀) (x₁ := 0) (y₁ := c - s₁) hl₀ hl₁ h0 (by ring)
    have h₂ := max_le_chord (x := 0) (y := 1 - ((k : ℝ) - 1) * (l * s₀ + (1 - l) * s₁) - a₀)
      (x₀ := 0) (y₀ := 1 - ((k : ℝ) - 1) * s₀ - a₀) (x₁ := 0) (y₁ := 1 - ((k : ℝ) - 1) * s₁ - a₀)
      hl₀ hl₁ h0 (by ring)
    linarith

/-- At a point, every right side of a row with a nonempty word lies below the checked one. -/
theorem realRhs_le_rhs {e : ℕ} {p : Point} {s c a₀ : ℝ} (hp : PointAt p s c a₀) (f : Family)
    {k : ℕ} (hk : 1 ≤ k) :
    realRhs e 1 s c a₀ f k ≤ (Kernel.rhs e p f k : ℝ) / p.unit := by
  have hu : (0 : ℝ) < p.unit := by exact_mod_cast hp.unit_pos
  rw [le_div_iff₀ hu, mul_comm, ← realRhs_smul e hu.le, mul_one, ← hp.s_eq, ← hp.c_eq,
    ← hp.a0_eq]
  cases f with
  | pack =>
    simp only [realRhs, Kernel.rhs, Kernel.cast_sub]
    exact le_max_right _ _
  | dense =>
    simp only [realRhs, Kernel.rhs, cond_beq]
    split_ifs
    · refine le_trans (le_of_eq ?_) hp.dense11
      rw [hp.s_eq, hp.a0_eq, mul_max_of_nonneg _ _ hu.le]
      congr 1 <;> ring
    · refine le_trans (le_of_eq ?_) hp.dense13
      rw [hp.s_eq, hp.a0_eq, mul_max_of_nonneg _ _ hu.le]
      congr 1 <;> ring
  | tail =>
    simp only [realRhs, Kernel.rhs, Kernel.cast_sub, Nat.add_eq, Nat.mul_eq, Nat.cast_add,
      Nat.cast_mul]
    exact (le_of_eq (by ring)).trans (le_max_right _ _)
  | zero =>
    simp only [realRhs, Kernel.rhs, Kernel.cast_sub, Nat.add_eq, Nat.mul_eq, Nat.cast_add,
      Nat.cast_mul]
    exact le_rfl
  | receiver =>
    simp only [realRhs, Kernel.rhs, Kernel.cast_sub, Nat.add_eq, Nat.mul_eq, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [max_eq_right (sub_nonneg.mpr hk')]
    refine (le_of_eq ?_).trans (le_max_right _ _)
    rw [sub_sub]
    ring

variable {e : ℕ} [NeZero e]

/-- The values of a set of residues, as an increasing list. -/
def labels (S : Finset (ZMod e)) : List ℕ := (S.image ZMod.val).sort (· ≤ ·)

omit [NeZero e] in
/-- The members of `labels S` are the values of the members of `S`. -/
theorem mem_labels {S : Finset (ZMod e)} {x : ℕ} : x ∈ labels S ↔ ∃ r ∈ S, r.val = x := by
  rw [labels, Finset.mem_sort, Finset.mem_image]

/-- The members of `labels S` are below `e`. -/
theorem lt_of_mem_labels {S : Finset (ZMod e)} {x : ℕ} (hx : x ∈ labels S) : x < e := by
  obtain ⟨r, -, rfl⟩ := mem_labels.mp hx
  exact ZMod.val_lt r

/-- A label of `S` is the value of a member of `S`. -/
theorem natCast_mem_of_mem_labels {S : Finset (ZMod e)} {x : ℕ} (hx : x ∈ labels S) :
    (x : ZMod e) ∈ S := by
  obtain ⟨r, hr, rfl⟩ := mem_labels.mp hx
  rwa [ZMod.natCast_zmod_val]

omit [NeZero e] in
/-- A value below `e` whose residue lies in `S` is a label of `S`. -/
theorem mem_labels_of_natCast_mem {S : Finset (ZMod e)} {x : ℕ} (hx : x < e)
    (h : (x : ZMod e) ∈ S) : x ∈ labels S :=
  mem_labels.mpr ⟨x, h, ZMod.val_cast_of_lt hx⟩

omit [NeZero e] in
/-- The labels of a set are increasing. -/
theorem labels_pairwise (S : Finset (ZMod e)) : (labels S).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

/-- The number of labels of a set is its size. -/
theorem length_labels (S : Finset (ZMod e)) : (labels S).length = S.card := by
  rw [labels, Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective e)]

omit [NeZero e] in
/-- The labels of a set, as a finite set, are the values of its members. -/
theorem toFinset_labels (S : Finset (ZMod e)) : (labels S).toFinset = S.image ZMod.val :=
  Finset.sort_toFinset _ _

/-- An increasing list whose members lie in an increasing list is a sublist of it. -/
theorem sublist_of_subset {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (h : l₁ ⊆ l₂) : l₁.Sublist l₂ :=
  List.sublist_of_subperm_of_pairwise (List.subperm_of_subset h₁.nodup h) h₁ h₂

/-- The labels of a valid set `C` form a core. -/
theorem labels_mem_cores {bn : ℕ} {C : Finset (ZMod e)} (h0 : (0 : ZMod e) ∈ C)
    (hcard : 2 * C.card + 1 = e) (hC : Disjoint C (C.image fun c => (bn : ZMod e) - c)) :
    labels C ∈ Kernel.cores e bn := by
  rw [Kernel.cores, List.mem_filter, List.mem_sublists]
  refine ⟨sublist_of_subset (labels_pairwise C) List.pairwise_lt_range fun x hx =>
    List.mem_range.mpr (lt_of_mem_labels hx), ?_⟩
  simp only [Kernel.validCore, Bool.and_eq_true, Kernel.mem_iff, Nat.beq_eq, List.all_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true]
  refine ⟨⟨mem_labels_of_natCast_mem (Nat.pos_of_neZero e) (by simpa using h0), ?_⟩, ?_⟩
  · rw [Nat.mul_eq, Nat.add_eq, length_labels, hcard]
  · intro x hx hr
    have hc := natCast_mem_of_mem_labels hx
    have hr' := natCast_mem_of_mem_labels hr
    rw [Kernel.natCast_reflect] at hr'
    exact Finset.disjoint_left.mp hC hr' (Finset.mem_image_of_mem _ hc)

/-- The labels of a valid set `Π` form a sublist of the allowed labels. -/
theorem labels_mem_allowed {bn : ℕ} {C Q : Finset (ZMod e)}
    (hQ : Disjoint Q (C.image fun c => (bn : ZMod e) - c)) (h0Q : (0 : ZMod e) ∉ Q) :
    labels Q ∈ (Kernel.allowed e bn (labels C)).sublists := by
  rw [List.mem_sublists]
  refine sublist_of_subset (labels_pairwise Q) (List.pairwise_lt_range.filter _) fun x hx => ?_
  have hxQ := natCast_mem_of_mem_labels hx
  rw [Kernel.allowed, List.mem_filter, List.mem_range]
  refine ⟨lt_of_mem_labels hx, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Kernel.mem_iff, Nat.beq_eq]
  refine ⟨fun h => h0Q (by rwa [h, Nat.cast_zero] at hxQ), fun hr => ?_⟩
  have hc := natCast_mem_of_mem_labels hr
  rw [Kernel.natCast_reflect] at hc
  exact Finset.disjoint_left.mp hQ hxQ (Finset.mem_image.mpr ⟨_, hc, sub_sub_cancel _ _⟩)

/-- A sum over the members of a list of labels is a sum over any set that contains them,
weighted by multiplicity. -/
theorem sum_map_eq_sum_count {K : Type*} [CommSemiring K] {w : List ℕ} {L : Finset ℕ}
    (hw : ∀ x ∈ w, x ∈ L) (f : ℕ → K) : (w.map f).sum = ∑ x ∈ L, (w.count x : K) * f x := by
  classical
  rw [Finset.sum_list_map_count w f]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (fun x hx => hw x (List.mem_toFinset.mp hx)) fun x _ hx => ?_
  rw [List.count_eq_zero_of_not_mem (by simpa using hx), Nat.cast_zero, zero_mul]

/-- A word of labels, as a function on its positions with values in `ZMod e`. -/
def word (w : List ℕ) : Fin w.length → ZMod e := fun i => (w[i.1] : ZMod e)

omit [NeZero e] in
/-- The masses of a word of labels. -/
theorem sum_word {K : Type*} [AddCommMonoid K] (μ : ZMod e → K) (w : List ℕ) :
    ∑ i, μ (word w i) = (w.map fun x : ℕ => μ x).sum :=
  Fin.sum_univ_fun_getElem w fun x => μ x

omit [NeZero e] in
/-- The sum of a word of labels. -/
theorem sum_word_eq (w : List ℕ) : ∑ i, word (e := e) w i = (Kernel.sum w : ZMod e) := by
  rw [Kernel.sum_eq, Nat.cast_list_sum]
  exact Fin.sum_univ_fun_getElem w fun x => (x : ZMod e)

/-- Every row that passes `rowOK` holds, with right side `realRhs`, for masses that satisfy the
rows of the branch. -/
theorem row_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {s c a₀ : ℝ} {μ : ZMod e → ℝ} (hrows : BranchRows e b C Q s c a₀ μ) {r : Row}
    (hr : Kernel.rowOK e bn (labels C) (labels Q) r = true) :
    1 ≤ r.word.length ∧ ∑ t ∈ (0 :: labels Q).toFinset, (Kernel.coeff r t : ℝ) * μ t ≤
      realRhs e 1 s c a₀ r.family r.word.length := by
  obtain ⟨family, w, weight⟩ := r
  -- A word over the labels of `Π` lies in `Π`, and its masses are a sum over `0 :: Π`.
  have hwQ : (∀ x ∈ w, x ∈ labels Q) → ∀ i, word w i ∈ Q := fun h i =>
    natCast_mem_of_mem_labels (h _ (List.getElem_mem _))
  have hsum : (∀ x ∈ w, x ∈ labels Q) →
      ∑ t ∈ (0 :: labels Q).toFinset, (w.count t : ℝ) * μ t = ∑ i, μ (word w i) := fun h => by
    rw [sum_word, sum_map_eq_sum_count (L := (0 :: labels Q).toFinset) fun x hx => by
      simp [h x hx]]
  have htarget : Nat.beq (Nat.mod (Kernel.sum w) e) bn = true → ∑ i, word w i = b := fun h => by
    rw [sum_word_eq, ← ZMod.natCast_mod, ← hb]
    exact congrArg _ (Nat.eq_of_beq_eq_true h)
  -- A one-label row on the zero label.
  have hzero (hw : w = [0]) : ∑ t ∈ (0 :: labels Q).toFinset, (w.count t : ℝ) * μ t = μ 0 := by
    subst hw
    rw [← sum_map_eq_sum_count (L := (0 :: labels Q).toFinset) fun x hx => by
      rw [List.mem_singleton.mp hx]
      simp]
    simp
  cases family with
  | pack =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Kernel.mem_iff] at hr
    obtain ⟨hlen, hmem⟩ := hr
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu := hmem u (List.mem_singleton_self u)
    have hP' : μ u ≤ s - a₀ := by
      refine hrows.pack _ ?_
      rcases List.mem_cons.mp hu with rfl | hu
      · simp
      · exact Finset.mem_insert_of_mem (natCast_mem_of_mem_labels hu)
    refine ⟨by simp, ?_⟩
    simp only [Kernel.coeff, Kernel.count_eq, realRhs]
    rw [← sum_map_eq_sum_count (L := (0 :: labels Q).toFinset) fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact List.mem_toFinset.mpr hu]
    simpa using hP'
  | dense =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, List.all_eq_true]
      at hr
    obtain ⟨⟨he, hlen⟩, hmem⟩ := hr
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu : u = 0 := hmem u (List.mem_singleton_self u)
    subst hu
    refine ⟨by simp, ?_⟩
    simp only [Kernel.coeff, Kernel.count_eq, realRhs]
    rw [hzero rfl]
    rcases he with rfl | rfl
    · simpa using hrows.dense11 rfl
    · simpa using hrows.dense13 rfl
  | tail =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, hw⟩, hc⟩ := hr
    have hc' := natCast_mem_of_mem_labels hc
    rw [Kernel.natCast_reflect, hb, ← sum_word_eq] at hc'
    refine ⟨Nat.le_of_succ_le h1, ?_⟩
    simp only [Kernel.coeff, Kernel.count_eq, realRhs]
    rw [hsum hw]
    exact hrows.tail _ _ h1 h2 (hwQ hw) hc'
  | zero =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, hw⟩, hb'⟩ := hr
    refine ⟨h1, ?_⟩
    simp only [Kernel.coeff, Kernel.count_eq, cond_beq, Nat.add_eq, Nat.cast_add, add_mul,
      Finset.sum_add_distrib, realRhs]
    rw [hsum hw]
    have h0 : ∑ t ∈ (0 :: labels Q).toFinset, (((if t = 0 then 1 else 0 : ℕ) : ℝ) * μ t) =
        μ 0 := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht => by simp [ht]]
      simp
    rw [h0]
    linarith [hrows.zero _ _ h1 h2 (hwQ hw) (htarget hb')]
  | receiver =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.any_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨⟨h1, h2⟩, hw⟩, hb'⟩, x, hx, hxC⟩ := hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    refine ⟨Nat.le_of_succ_le h1, ?_⟩
    simp only [Kernel.coeff, Kernel.count_eq, realRhs]
    rw [hsum hw]
    exact hrows.receiver _ _ h1 h2 (hwQ hw) (htarget hb')
      ⟨⟨i, by omega⟩, natCast_mem_of_mem_labels hxC⟩

/-- A branch certificate that passes `branchOK` at two points describing a cell at the cutoffs
`s₀ < s₁` bounds the objective of its branch by `(5s - 1)/11` for `s ∈ [s₀, s₁]`. -/
theorem branchOK_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {p₀ p₁ : Point}
    {s₀ s₁ s c a₀ : ℝ} (hp₀ : PointAt p₀ s₀ c a₀) (hp₁ : PointAt p₁ s₁ c a₀) (hs : s₀ < s₁)
    (hs₀ : s₀ ≤ s) (hs₁ : s ≤ s₁) {C Q : Finset (ZMod e)}
    {br : Branch} (hbr : branchOK e bn p₀ p₁ (labels C) br = true) (hlabels : br.labels = labels Q)
    (h0Q : (0 : ZMod e) ∉ Q) {μ : ZMod e → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    (hrows : BranchRows e b C Q s c a₀ μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ (5 * s - 1) / 11 := by
  classical
  simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, List.all_eq_true]
    at hbr
  obtain ⟨⟨⟨⟨hscale, hrowsOK⟩, hloads⟩, hcost₀⟩, hcost₁⟩ := hbr
  rw [hlabels] at hrowsOK hloads
  -- The position of `s` on the chord from `s₁` to `s₀`.
  have hd : 0 < s₁ - s₀ := by linarith
  obtain ⟨l, hl₀, hl₁, rfl⟩ : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ s = l * s₀ + (1 - l) * s₁ :=
    ⟨(s₁ - s) / (s₁ - s₀), div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith),
      by linear_combination div_mul_cancel₀ (s₁ - s) hd.ne'⟩
  have hl' : 0 ≤ 1 - l := by linarith
  -- The objective is the total mass of the variables `0 :: Π`.
  have hobj : μ 0 + ∑ r ∈ Q, μ r = ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod e) := by
    have h0 : (0 : ℕ) ∉ (labels Q).toFinset := fun h =>
      h0Q (by simpa using natCast_mem_of_mem_labels (List.mem_toFinset.mp h))
    rw [List.toFinset_cons, Finset.sum_insert h0, toFinset_labels,
      Finset.sum_image fun x _ y _ h => ZMod.val_injective e h, Nat.cast_zero]
    simp only [ZMod.natCast_zmod_val]
  have hscale' : (0 : ℝ) < br.scale := by exact_mod_cast hscale
  have hdual : ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod e) ≤ (br.rows.map fun r =>
      ((r.weight : ℝ) / br.scale) *
        (l * ((Kernel.rhs e p₀ r.family r.word.length : ℝ) / p₀.unit) +
          (1 - l) * ((Kernel.rhs e p₁ r.family r.word.length : ℝ) / p₁.unit))).sum :=
    sum_le_of_dual_finset br.rows (0 :: labels Q).toFinset (fun r => (r.weight : ℝ) / br.scale)
      (fun r t => (Kernel.coeff r t : ℝ))
      (fun r => l * ((Kernel.rhs e p₀ r.family r.word.length : ℝ) / p₀.unit) +
        (1 - l) * ((Kernel.rhs e p₁ r.family r.word.length : ℝ) / p₁.unit))
      (fun t => μ (t : ZMod e)) (fun t _ => hμ _) (fun r _ => by positivity)
      (fun r hr => by
        obtain ⟨hk, hrow⟩ := row_sound hb hrows (hrowsOK r hr)
        refine hrow.trans ((realRhs_le_chord e c a₀ hl₀ hl₁ _ _).trans ?_)
        exact add_le_add (mul_le_mul_of_nonneg_left (realRhs_le_rhs hp₀ _ hk) hl₀)
          (mul_le_mul_of_nonneg_left (realRhs_le_rhs hp₁ _ hk) hl')) fun t ht => by
        rw [Kernel.load_div, le_div_iff₀ hscale', one_mul]
        exact_mod_cast hloads t (List.mem_toFinset.mp ht)
  rw [Kernel.cost_chord] at hdual
  -- Each checked cost is at most `e` times the target at its end.
  have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_neZero e
  have hend {p : Point} {s' : ℝ} (hp : PointAt p s' c a₀)
      (hcost : Kernel.cost e p br.rows ≤ e * (p.target * br.scale)) :
      (Kernel.cost e p br.rows : ℝ) / (p.unit * br.scale) ≤ e * ((5 * s' - 1) / 11) := by
    have hu : (0 : ℝ) < p.unit := by exact_mod_cast hp.unit_pos
    rw [div_le_iff₀ (mul_pos hu hscale')]
    have hc : (Kernel.cost e p br.rows : ℝ) ≤ e * (p.target * br.scale) := by exact_mod_cast hcost
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp.target hscale'.le) he.le]
  rw [hobj, div_le_iff₀ he]
  linarith [mul_le_mul_of_nonneg_left (hend hp₀ hcost₀) hl₀,
    mul_le_mul_of_nonneg_left (hend hp₁ hcost₁) hl']

/-- Blocks that list the cores of `Kernel.cores` and pass `blockOK` at two points describing a
cell at the cutoffs `s₀ < s₁` bound the objective of every branch of the index by
`(5s - 1)/11` for `s ∈ [s₀, s₁]`. -/
theorem bound_of_blocks {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {p₀ p₁ : Point}
    {s₀ s₁ s c a₀ : ℝ} (hp₀ : PointAt p₀ s₀ c a₀) (hp₁ : PointAt p₁ s₁ c a₀) (hs : s₀ < s₁)
    (hs₀ : s₀ ≤ s) (hs₁ : s ≤ s₁) {blocks : List Block}
    (hcores : blocks.map Block.core = Kernel.cores e bn)
    (hok : blocks.all (blockOK e bn p₀ p₁) = true) {C Q : Finset (ZMod e)} {μ : ZMod e → ℝ}
    (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => b - c)) (hQ : Disjoint Q (C.image fun c => b - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hrows : BranchRows e b C Q s c a₀ μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ (5 * s - 1) / 11 := by
  subst hb
  have hcore : labels C ∈ blocks.map Block.core := hcores ▸ labels_mem_cores h0 hcard hC
  obtain ⟨blk, hblk, hcore⟩ := List.mem_map.mp hcore
  have hblk' := List.all_eq_true.mp hok blk hblk
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk'
  obtain ⟨hlist, hbranches⟩ := hblk'
  rw [hcore] at hlist hbranches
  have hmem : labels Q ∈ blk.branches.map Branch.labels := hlist ▸ labels_mem_allowed hQ h0Q
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  exact branchOK_sound rfl hp₀ hp₁ hs hs₀ hs₁ (hbranches br hbr) hlabels h0Q hμ hrows

end Erdos361.Certificates.Row24CapOrders
