module

public import Erdos361.Certificates.Row26Doubled.Ordinary
public import Mathlib.Data.List.Sublists

/-!
# Row 26 doubled gate: the census at the special orders

At orders `9, 13, 17, 19` the checker considers every saturated tail `T` and every prefix
support `E` among its allowed labels. The targets are `3, 6` at order `9` and the normalized
target `1` at the primes. Each label width is the cutoff `7/23` minus the strongest repeated-tail
floor, cut by the pure symmetric width and by the pair width `2 · 7/23 - ℓ`, in units of `1/Q`.
The search prunes a branch once its optimistic width fits the budget. Each leaf above the
budget either has a stored word of distinct labels meeting the tail, whose cost below `ℓ`
reduces the width sum, or is a reflected support treated separately.
-/

@[expose] public section

open scoped List

namespace Erdos361.Certificates.Row26Doubled

/-- Test whether a word with residue `x` has its complementary label in the tail. -/
def tailHit (e b : ℕ) (T : List ℕ) (x : ℕ) : Bool :=
  T.any fun t => (x + t) % e == b

/-- The first positive multiplicity of a label that meets the tail. -/
def tailMultiplicity (e b : ℕ) (T : List ℕ) (r : ℕ) : ℕ :=
  ((List.range' 1 e).find? fun h => tailHit e b T (h * r)).getD 0

/-- The first pure target hit whose reciprocal may lie in the prefix. -/
def pureMultiplicity (e b r : ℕ) : ℕ :=
  ((List.range' 4 (e - 3)).find? fun h => h * r % e == b).getD 0

/-- The minimum and the repeated-tail first-height floor together. -/
def labelFloor (e b : ℕ) (T : List ℕ) (r : ℕ) : ℕ :=
  max minimumUnits (budgetUnits / tailMultiplicity e b T r)

/-- The width of a label in a pair meeting the tail. -/
def pairUnits : ℕ := 2 * cutoffUnits - budgetUnits

/-- Pure target reflection cuts the label width about the reciprocal. -/
def pureWidth (e b r floor : ℕ) : ℕ :=
  let h := pureMultiplicity e b r
  let reciprocal := unitScale / h
  if h = 0 then cutoffUnits - floor else max (cutoffUnits - reciprocal) (reciprocal - floor)

/-- Combine the bounds on the width of an occupied label. -/
def labelWidth (e b : ℕ) (T E : List ℕ) (r : ℕ) : ℕ :=
  let floor := labelFloor e b T r
  let w := min (cutoffUnits - floor) (pureWidth e b r floor)
  if E.any (fun s => tailHit e b T (r + s)) then min w pairUnits else w

/-- The possible prefix labels: nonzero and outside the reflected tail. -/
def allowedLabels (e b : ℕ) (T : List ℕ) : List ℕ :=
  (List.range' 1 (e - 1)).filter fun r => !tailHit e b T r

/-- A saturated tail containing zero and omitting the target from its pair sums. -/
def tailValid (e b : ℕ) (T : List ℕ) : Bool :=
  T.contains 0 && 2 * T.length + 1 == e && T.all fun r => !tailHit e b T r

/-- The zero-class width and the label widths. -/
def widthTotal (e b : ℕ) (T E : List ℕ) : ℕ :=
  (cutoffUnits - minimumUnits) + (E.map (labelWidth e b T E)).sum

/-- A word of distinct prefix labels meeting the tail whose cost shortfall below `ℓ`, taken
from the label widths, brings the width sum within the budget. -/
def lossValid (e b : ℕ) (T E word : List ℕ) : Bool :=
  decide word.Nodup && word.all (E.contains ·) && tailHit e b T word.sum &&
    decide (widthTotal e b T E + (word.map fun r => cutoffUnits - labelWidth e b T E r).sum ≤
      e * capUnits + budgetUnits)

/-- The width sum with every pending label priced against the labels already chosen. -/
def optimisticWidth (e b : ℕ) (T chosen pending : List ℕ) : ℕ :=
  widthTotal e b T chosen + (pending.map (labelWidth e b T chosen)).sum

/-- Check every continuation of the chosen labels, stopping once the optimistic width fits. -/
def checkContinuations (e b : ℕ) (T : List ℕ) (leaf : List ℕ → List ℕ → Bool) :
    List ℕ → List ℕ → Bool
  | chosen, [] => decide (widthTotal e b T chosen ≤ e * capUnits) || leaf T chosen
  | chosen, r :: rs =>
    if optimisticWidth e b T chosen (r :: rs) ≤ e * capUnits then true
    else checkContinuations e b T leaf chosen rs &&
      checkContinuations e b T leaf (chosen ++ [r]) rs

/-- Check the valid tails `0 :: rest` and their prefix supports over a list of rests. -/
def checkRests (e b : ℕ) (leaf : List ℕ → List ℕ → Bool) (rests : List (List ℕ)) : Bool :=
  (((rests.map (0 :: ·))).filter (tailValid e b)).all fun T =>
    checkContinuations e b T leaf [] (allowedLabels e b T)

/-- Check every valid tail and its prefix supports. -/
def checkSpecialWith (e b : ℕ) (leaf : List ℕ → List ℕ → Bool) : Bool :=
  checkRests e b leaf (List.sublistsLen ((e - 3) / 2) (List.range' 1 (e - 1)))

/-- The census over a concatenation of rests is the conjunction of the two censuses. -/
theorem checkRests_append (e b : ℕ) (leaf : List ℕ → List ℕ → Bool) (xs ys : List (List ℕ)) :
    checkRests e b leaf (xs ++ ys) = (checkRests e b leaf xs && checkRests e b leaf ys) := by
  simp only [checkRests, List.map_append, List.filter_append, List.all_append]

/-- A leaf closed by a stored loss word or listed as reflected. -/
def specialLeaf (words : List (ℕ × ℕ × List ℕ × List ℕ × List ℕ))
    (reflected : List (ℕ × ℕ × List ℕ × List ℕ)) (e b : ℕ) (T E : List ℕ) : Bool :=
  words.any (fun w => w.1 == e && w.2.1 == b && w.2.2.1 == T && w.2.2.2.1 == E &&
    lossValid e b T E w.2.2.2.2) ||
  reflected.any fun w => w.1 == e && w.2.1 == b && w.2.2.1 == T && w.2.2.2 == E

private theorem labelWidth_antitone {e b r : ℕ} {T A B : List ℕ} (hAB : A ⊆ B) :
    labelWidth e b T B r ≤ labelWidth e b T A r := by
  unfold labelWidth
  by_cases hA : A.any (fun s => tailHit e b T (r + s)) = true
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hA
    have hB : B.any (fun s => tailHit e b T (r + s)) = true :=
      List.any_eq_true.mpr ⟨s, hAB hs, h⟩
    simp only [ite_eq_left hA, ite_eq_left hB, le_refl]
  · by_cases hB : B.any (fun s => tailHit e b T (r + s)) = true
    · simp only [ite_eq_right hA, ite_eq_left hB, min_le_left]
    · simp only [ite_eq_right hA, ite_eq_right hB, le_refl]

private theorem list_sum_map_mono {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun a ha => h a (by simp [ha]))

private theorem list_sum_map_sublist {xs ys : List ℕ} (h : xs <+ ys) (f : ℕ → ℕ) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction h with
  | slnil => simp
  | cons a h ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a h ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem width_le_optimistic {e b : ℕ} {T chosen extra pending : List ℕ}
    (hsub : extra <+ pending) :
    widthTotal e b T (chosen ++ extra) ≤ optimisticWidth e b T chosen pending := by
  have hmono (r : ℕ) : labelWidth e b T (chosen ++ extra) r ≤ labelWidth e b T chosen r :=
    labelWidth_antitone fun _ h => List.mem_append_left _ h
  unfold widthTotal optimisticWidth
  simp only [widthTotal, List.map_append, List.sum_append]
  have ha := list_sum_map_mono (l := chosen) fun r _ => hmono r
  have hb := list_sum_map_mono (l := extra) fun r _ => hmono r
  have hc := list_sum_map_sublist hsub (labelWidth e b T chosen)
  omega

private theorem checkContinuations_sound {e b : ℕ} {T : List ℕ}
    {leaf : List ℕ → List ℕ → Bool} {chosen extra pending : List ℕ}
    (hcheck : checkContinuations e b T leaf chosen pending = true) (hsub : extra <+ pending) :
    widthTotal e b T (chosen ++ extra) ≤ e * capUnits ∨ leaf T (chosen ++ extra) = true := by
  induction pending generalizing chosen extra with
  | nil =>
    obtain rfl := List.eq_nil_of_sublist_nil hsub
    simp only [List.append_nil]
    simpa only [checkContinuations, Bool.or_eq_true, decide_eq_true_eq] using hcheck
  | cons r rs ih =>
    by_cases hfit : optimisticWidth e b T chosen (r :: rs) ≤ e * capUnits
    · exact Or.inl ((width_le_optimistic hsub).trans hfit)
    · simp only [checkContinuations, ite_eq_right hfit, Bool.and_eq_true] at hcheck
      rcases List.sublist_cons_iff.mp hsub with hskip | ⟨rest, rfl, hr⟩
      · exact ih hcheck.1 hskip
      · simpa only [List.append_assoc, List.singleton_append] using ih hcheck.2 hr

/-- Every valid tail and prefix support passes the width budget or is a leaf of the census. -/
theorem special_budget_or_leaf {e b : ℕ} {T E : List ℕ} {leaf : List ℕ → List ℕ → Bool}
    (hcheck : checkSpecialWith e b leaf = true) (hT : T <+ List.range e)
    (hvalid : tailValid e b T = true) (hE : E <+ allowedLabels e b T) :
    widthTotal e b T E ≤ e * capUnits ∨ leaf T E = true := by
  have hv := hvalid
  simp only [tailValid, Bool.and_eq_true, beq_iff_eq] at hv
  have hzero : 0 ∈ T := List.contains_iff_mem.mp hv.1.1
  have hrank := hv.1.2
  have hrange : List.range e = 0 :: List.range' 1 (e - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    simp only [List.range_eq_range', List.range'_succ, Nat.zero_add, Nat.succ_sub_one]
  have hcandidates :
      T ∈ (List.sublistsLen ((e - 3) / 2) (List.range' 1 (e - 1))).map (0 :: ·) := by
    rw [hrange] at hT
    rcases List.sublist_cons_iff.mp hT with hskip | ⟨rest, rfl, hsub⟩
    · have h := (List.mem_range'_1.mp (hskip.subset hzero)).1
      omega
    · have hlen : rest.length = (e - 3) / 2 := by simp only [List.length_cons] at hrank; omega
      exact List.mem_map.mpr ⟨rest, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, rfl⟩
  have hmem := List.mem_filter.mpr ⟨hcandidates, hvalid⟩
  unfold checkSpecialWith checkRests at hcheck
  simpa only [List.nil_append] using
    checkContinuations_sound (chosen := []) (List.all_eq_true.mp hcheck T hmem) hE

/-- Read a closed leaf: a valid loss word or a listed reflected support. -/
theorem specialLeaf_cases {words : List (ℕ × ℕ × List ℕ × List ℕ × List ℕ)}
    {reflected : List (ℕ × ℕ × List ℕ × List ℕ)} {e b : ℕ} {T E : List ℕ}
    (h : specialLeaf words reflected e b T E = true) :
    (∃ word, lossValid e b T E word = true) ∨ (e, b, T, E) ∈ reflected := by
  simp only [specialLeaf, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨w, -, hw⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hw
    exact Or.inl ⟨_, hw.2⟩
  · obtain ⟨⟨e', b', T', E'⟩, hw, hk⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hk
    exact Or.inr hw

end Erdos361.Certificates.Row26Doubled
