module

public import Erdos361.Certificates.LowBandsDense.Sound
public import Erdos361.Certificates.LowBandsDense.Tree

/-!
# Soundness of checks split into subtrees

`Passes L` states that every LP of every support of `L` passes with some branch certificates.
A piece gives it from a passing `checkAll` (`passes_of_checkAll`); a node joins its own LPs and
the pieces grown from its children (`passes_tsupports_children`, `passes_tsupports_append`).
`mem_tsupports` shows that pruning keeps every support with an LP, and
`exists_check_of_passes` turns the passing LPs of the whole tree into a passing `check`.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Kernel

/-- Every LP of every support of `L` passes with some branch certificates. -/
def Passes (d b k : ℕ) (top : Bool) (tn td cn cd : ℕ) (L : List (List ℕ)) : Prop :=
  ∀ E ∈ L, ∀ p ∈ lps d b k top [E], ∃ brs : List Branch,
    branchesOK d b tn td cn cd (0 :: p.1) p.2 (subsets (0 :: p.1)) brs = true

variable {d b k : ℕ} {top prune : Bool} {tn td cn cd : ℕ}

/-! ## Joining pieces -/

/-- A passing check of the LPs of a list passes every LP of its supports. -/
theorem passes_of_checkAll {L : List (List ℕ)} {certs : List (List Branch)}
    (h : checkAll d b tn td cn cd (lps d b k top L) certs = true) :
    Passes d b k top tn td cn cd L := by
  intro E hE p hp
  unfold lps at hp
  rw [List.flatMap_singleton] at hp
  exact branchesOK_of_checkAll h p (List.mem_flatMap.mpr ⟨E, hE, hp⟩)

/-- No roots grow no supports. -/
theorem tsupports_nil : ∀ fuel : ℕ, tsupports d b k top prune fuel [] = []
  | 0 => rfl
  | fuel + 1 => tsupports_nil fuel

/-- The supports grown from concatenated roots are those grown from either part. -/
theorem mem_tsupports_append : ∀ {fuel : ℕ} {L L' : List (List ℕ)} {E : List ℕ},
    E ∈ tsupports d b k top prune fuel (L ++ L') →
      E ∈ tsupports d b k top prune fuel L ∨ E ∈ tsupports d b k top prune fuel L'
  | 0, _, _, _, h => List.mem_append.mp h
  | fuel + 1, L, L', E, h => by
    rw [tsupports, List.flatMap_append, List.mem_append, List.mem_append] at h
    rw [tsupports, tsupports, List.mem_append, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · rcases mem_tsupports_append h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-- **Concatenated roots.** -/
theorem passes_tsupports_append {fuel : ℕ} {L L' : List (List ℕ)}
    (h : Passes d b k top tn td cn cd (tsupports d b k top prune fuel L))
    (h' : Passes d b k top tn td cn cd (tsupports d b k top prune fuel L')) :
    Passes d b k top tn td cn cd (tsupports d b k top prune fuel (L ++ L')) := fun E hE =>
  (mem_tsupports_append hE).elim (h E) (h' E)

/-- **No roots.** -/
theorem passes_tsupports_nil {fuel : ℕ} :
    Passes d b k top tn td cn cd (tsupports d b k top prune fuel []) := by
  intro E hE
  rw [tsupports_nil] at hE
  exact absurd hE List.not_mem_nil

/-- **A node of the tree:** its own LPs and the supports grown from its children. -/
theorem passes_tsupports_children {fuel : ℕ} {P : List ℕ} {L : List (List ℕ)}
    (hc : tchildren d b k top prune P = L) (hP : Passes d b k top tn td cn cd [P])
    (hL : Passes d b k top tn td cn cd (tsupports d b k top prune fuel L)) :
    Passes d b k top tn td cn cd (tsupports d b k top prune (fuel + 1) [P]) := by
  intro E hE
  rw [tsupports, List.mem_append, List.flatMap_singleton, hc] at hE
  rcases hE with hE | hE
  · exact hP E hE
  · exact hL E hE

/-! ## Pruning -/

/-- The bits of a rotation grow with the bits of the mask. -/
theorem testBit_rotate_mono {x y a : ℕ} (h : ∀ i, x.testBit i = true → y.testBit i = true)
    (i : ℕ) (hi : (rotate d x a).testBit i = true) : (rotate d y a).testBit i = true := by
  have hx : ((x <<< a ||| x >>> (d - a)) &&& full d).testBit i = true := hi
  show ((y <<< a ||| y >>> (d - a)) &&& full d).testBit i = true
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
  obtain ⟨hx | hx, hf⟩ := hx
  · exact ⟨Or.inl ⟨hx.1, h _ hx.2⟩, hf⟩
  · exact ⟨Or.inr (h _ hx), hf⟩

/-- The reached residues grow with the labels. -/
theorem testBit_reach_mono {E E' : List ℕ} (hE : ∀ a ∈ E, a ∈ E') :
    ∀ j i : ℕ, (reach d E j).testBit i = true → (reach d E' j).testBit i = true
  | 0, _, h => h
  | j + 1, i, h => by
    rw [reach, testBit_step, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨a, ha, h⟩
    · exact Or.inl (testBit_reach_mono hE j i h)
    · exact Or.inr ⟨a, hE a ha, testBit_rotate_mono (testBit_reach_mono hE j) i h⟩

/-- Sums reaching every residue still do with more labels. -/
theorem reach_eq_full_mono (hd : 0 < d) {E E' : List ℕ} (hE : ∀ a ∈ E, a ∈ E')
    (h : reach d E k = full d) : reach d E' k = full d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_full]
  by_cases hi : i < d
  · rw [decide_eq_true hi]
    exact testBit_reach_mono hE k i (by rw [h, testBit_full, decide_eq_true hi])
  · rw [decide_eq_false hi]
    cases hR : (reach d E' k).testBit i
    · rfl
    · exact absurd (low_reach hd E' k i hR) hi

/-- All residues of an order at least two are periodic. -/
theorem aperiodic_full (hd : 2 ≤ d) : aperiodic d (full d) = false := by
  have hlow : Low d (full d) := fun j hj => by rwa [testBit_full, decide_eq_true_eq] at hj
  have hrot : rotate d (full d) 1 = full d := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_rotate (a := 1) hlow (by omega), testBit_full, testBit_full,
      decide_eq_true (Nat.mod_lt _ (by omega : 0 < d)), Bool.and_true]
  have hmem : 1 ∈ List.range' 1 (Nat.sub d 1) :=
    List.mem_range'_1.mpr ⟨le_rfl, by show 1 < 1 + (d - 1); omega⟩
  rw [aperiodic, List.all_eq_false]
  exact ⟨1, hmem, by simp [hrot]⟩

/-- A support with an LP has aperiodic sums. -/
theorem aperiodic_of_mem_lps {E : List ℕ} {p : List ℕ × Option ℕ}
    (h : p ∈ lps d b k top [E]) : aperiodic d (reach d E k) = true := by
  obtain ⟨E', hE', hp⟩ := List.mem_flatMap.mp h
  rw [List.mem_singleton] at hE'
  subst hE'
  cases ha : aperiodic d (reach d E' k)
  · simp [ha] at hp
  · rfl

/-- A child extends its parent by one label. -/
theorem exists_eq_append_of_mem_children {P Q : List ℕ} (h : Q ∈ children d b k top P) :
    ∃ r, Q = P ++ [r] := by
  simp only [children, List.mem_filterMap] at h
  obtain ⟨r, -, hr⟩ := h
  cases hok : extendsOK d b k top P r <;> simp only [hok, Bool.cond_false, Bool.cond_true,
    reduceCtorEq, Option.some.injEq] at hr
  exact ⟨r, hr.symm⟩

/-- **Pruned supports.** A support grown from `L` whose sums, when pruning, do not reach every
residue is grown from `L'` too, if `L'` holds every such root of `L`. -/
theorem mem_tsupports (hd : 0 < d) : ∀ {fuel : ℕ} {L L' : List (List ℕ)},
    (∀ E ∈ L, (prune = true → reach d E k ≠ full d) → E ∈ L') →
      ∀ {E : List ℕ}, E ∈ supports d b k top fuel L → (prune = true → reach d E k ≠ full d) →
        E ∈ tsupports d b k top prune fuel L'
  | 0, _, _, hL, E, hE, hfull => hL E hE hfull
  | fuel + 1, L, L', hL, E, hE, hfull => by
    rw [supports, List.mem_append] at hE
    rw [tsupports, List.mem_append]
    rcases hE with hE | hE
    · exact Or.inl (hL E hE hfull)
    refine Or.inr (mem_tsupports hd (fun Q hQ hQfull => ?_) hE hfull)
    obtain ⟨P, hP, hQ⟩ := List.mem_flatMap.mp hQ
    obtain ⟨r, rfl⟩ := exists_eq_append_of_mem_children hQ
    have hPfull : prune = true → reach d P k ≠ full d := fun hp hPk =>
      hQfull hp (reach_eq_full_mono hd (fun a ha => List.mem_append_left _ ha) hPk)
    refine List.mem_flatMap.mpr ⟨P, hL P hP hPfull, ?_⟩
    cases prune
    · exact hQ
    · refine List.mem_filter.mpr ⟨hQ, ?_⟩
      have hne := hQfull rfl
      cases hb : Nat.beq (reach d (P ++ [r]) k) (full d)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hne

/-! ## The whole tree -/

/-- A list of LPs that each pass with some certificates passes with their list. -/
theorem exists_checkAll : ∀ {ps : List (List ℕ × Option ℕ)},
    (∀ p ∈ ps, ∃ brs : List Branch,
      branchesOK d b tn td cn cd (0 :: p.1) p.2 (subsets (0 :: p.1)) brs = true) →
    ∃ certs, checkAll d b tn td cn cd ps certs = true
  | [], _ => ⟨[], rfl⟩
  | (E, c) :: ps, h => by
    obtain ⟨brs, hbrs⟩ := h (E, c) List.mem_cons_self
    obtain ⟨certs, hcerts⟩ := exists_checkAll fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact ⟨brs :: certs, by rw [checkAll, hbrs, hcerts, Bool.and_self]⟩

/-- **The whole tree.** If every LP of the supports grown from the empty support passes, the
check of the order and target passes with some certificates. -/
theorem exists_check_of_passes (hd : 2 ≤ d)
    (h : Passes d b k top tn td cn cd (tsupports d b k top prune d [[]])) :
    ∃ certs, check d b k top tn td cn cd certs = true := by
  refine exists_checkAll fun p hp => ?_
  rw [problems, List.mem_flatMap] at hp
  obtain ⟨E, hE, hp⟩ := hp
  have hpE : p ∈ lps d b k top [E] := List.mem_flatMap.mpr ⟨E, List.mem_singleton_self E, hp⟩
  have hfull : prune = true → reach d E k ≠ full d := fun _ hR => by
    have := aperiodic_of_mem_lps hpE
    rw [hR, aperiodic_full hd] at this
    exact Bool.false_ne_true this
  exact h E (mem_tsupports (by omega) (fun E hE _ => hE) hE hfull) p hpE

end Erdos361.Certificates.LowBandsDense.Kernel
