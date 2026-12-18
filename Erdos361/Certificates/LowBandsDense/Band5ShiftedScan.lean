module

public import Erdos361.Certificates.LowBandsDense.Levels
public import Erdos361.Certificates.LowBandsDense.LevelSound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exhaustive shifted supports for the Band 5 join -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5ShiftedScan

open Kernel

/-- The normalized target of a word completed by two copies of the dense label. -/
def shiftedTarget (d b r : ℕ) : ℕ := (b + 2 * d - 2 * r) % d

/-- Enumerate supports by their increasing positive labels. The existing top enumeration
prunes a branch as soon as it reaches the shifted target in at most three terms. -/
def shiftedCases (d b r : ℕ) : List (List ℕ) :=
  let c := shiftedTarget d b r
  (supports d c 3 true d [[]]).filter fun E =>
    let R := reach d E 3
    (0 :: E).contains r && !hit R c && aperiodic d R

private theorem cast_shiftedTarget {d b : ℕ} [NeZero d] (r : ZMod d) :
    (shiftedTarget d b r.val : ZMod d) = (b : ZMod d) - (r + r) := by
  have hr := ZMod.val_lt r
  rw [shiftedTarget, ZMod.natCast_mod, Nat.cast_sub (by omega)]
  push_cast
  rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
  ring

/-- Every aperiodic shifted support occurs in the checked enumeration. -/
theorem mem_shiftedCases_of_support {d b : ℕ} [NeZero d] {A : Finset (ZMod d)}
    (hA : Support d 3 A) {r : ZMod d} (hr : r ∈ A)
    (hmiss : ¬ WordSum A 3 ((b : ZMod d) - (r + r))) :
    labelList A ∈ shiftedCases d b r.val := by
  let c := shiftedTarget d b r.val
  have hc : ¬ WordSum A 3 (c : ZMod d) := by rwa [cast_shiftedTarget r]
  have hnohit {E : List ℕ} (hE : ∀ j ∈ E, j ∈ labelList A) : hit (reach d E 3) c = false := by
    cases hh : hit (reach d E 3) c
    · rfl
    · exact (hc (wordSum_of_hit hA.zero_mem hE hh)).elim
  have hmem : labelList A ∈ supports d c 3 true d [[]] :=
    labelList_mem_supports hA.zero_mem (by decide) hA.card fun P j Q hEQ => by
      have hprefix : ∀ i ∈ P ++ [j], i ∈ labelList A := fun i hi => by
        rw [hEQ]
        exact List.mem_append.mpr ((List.mem_append.mp hi).imp_right fun h =>
          List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
      rw [extendsOK, prefix_size hA.zero_mem hA.card hEQ, hnohit hprefix]
      rfl
  apply List.mem_filter.mpr
  refine ⟨hmem, ?_⟩
  have hlabel := (mem_iff_val hA.zero_mem r).mp hr
  have hhit : hit (reach d (labelList A) 3) (shiftedTarget d b r.val) = false :=
    hnohit (fun _ h => h)
  dsimp only
  rw [List.contains_iff_mem.mpr hlabel, hhit, aperiodic_reach hA]
  rfl

/-- An admissible upper bound for two labels from a word with a smaller first coefficient. -/
theorem pair_le_of_budget {x y U V C h k : ℝ} (hx : x ≤ U) (hy : y ≤ V) (hy0 : 0 ≤ y)
    (hh : 0 < h) (hhk : h ≤ k) (hxy : h * x + k * y ≤ C) :
    x + y ≤ min (U + V) (min (C / h) (U + (C - h * U) / k)) := by
  have hk : 0 < k := hh.trans_le hhk
  refine le_min (add_le_add hx hy) (le_min ?_ ?_)
  · rw [le_div_iff₀ hh]
    nlinarith [mul_le_mul_of_nonneg_right hhk hy0]
  · have hstep := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hx) (sub_nonneg.mpr hhk)
    have hout : k * (x + y - U) ≤ C - h * U := by nlinarith
    have := (le_div_iff₀ hk).mpr (by linarith : (x + y - U) * k ≤ C - h * U)
    linarith

/-- Search for enough savings from disjoint pairs. The first label is either matched with one
later label or passed over. -/
def matchingCovers (gain : ℕ → ℕ → ℕ) : ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | 0, _, _ + 1 => false
  | _ + 1, [], _ + 1 => false
  | fuel + 1, i :: A, need + 1 =>
    A.any (fun j => gain i j != 0 && matchingCovers gain fuel (A.erase j) (need + 1 - gain i j)) ||
      matchingCovers gain fuel A (need + 1)

private theorem sum_map_le_of_pointwise {m u : ℕ → ℝ} {A : List ℕ}
    (h : ∀ i ∈ A, m i ≤ u i) : (A.map m).sum ≤ (A.map u).sum := by
  induction A with
  | nil => simp
  | cons i A ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- A successful matching reduces the sum of the individual caps by the requested saving. -/
theorem matchingCovers_sound {gain : ℕ → ℕ → ℕ} {fuel need : ℕ} {A : List ℕ}
    {m u : ℕ → ℝ} (hA : A.Nodup) (hm : ∀ i ∈ A, m i ≤ u i)
    (hp : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → m i + m j + gain i j ≤ u i + u j)
    (h : matchingCovers gain fuel A need = true) : (A.map m).sum + need ≤ (A.map u).sum := by
  induction fuel generalizing A need with
  | zero =>
    cases need with
    | zero => simpa using sum_map_le_of_pointwise hm
    | succ k => simp [matchingCovers] at h
  | succ fuel ih =>
    cases need with
    | zero => simpa using sum_map_le_of_pointwise hm
    | succ k =>
      cases A with
      | nil => simp [matchingCovers] at h
      | cons i A =>
        have htail (B : List ℕ) (hB : B ⊆ A) :
            (∀ j ∈ B, m j ≤ u j) ∧
              (∀ j ∈ B, ∀ l ∈ B, j ≠ l → m j + m l + gain j l ≤ u j + u l) :=
          ⟨fun j hj => hm j (List.mem_cons_of_mem _ (hB hj)),
            fun j hj l hl hne => hp j (List.mem_cons_of_mem _ (hB hj)) l (List.mem_cons_of_mem _ (hB hl)) hne⟩
        obtain ⟨hi, hAn⟩ := List.nodup_cons.mp hA
        simp only [matchingCovers, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨j, hj, -, hmatch⟩ | hmatch
        · obtain ⟨hmt, hpt⟩ := htail (A.erase j) List.erase_subset
          have hrest := ih (hAn.erase j) hmt hpt hmatch
          have hpair := hp i List.mem_cons_self j (List.mem_cons_of_mem _ hj) fun he => hi (he ▸ hj)
          have hneed : ((k + 1 : ℕ) : ℝ) ≤ (gain i j : ℝ) + ((k + 1 - gain i j : ℕ) : ℝ) := by
            exact_mod_cast (show k + 1 ≤ gain i j + (k + 1 - gain i j) by omega)
          have hperm := List.perm_cons_erase hj
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            (hperm.map m).sum_eq, (hperm.map u).sum_eq]
          simp only [List.map_cons, List.sum_cons]
          linarith
        · obtain ⟨hmt, hpt⟩ := htail A fun _ h => h
          have hrest := ih hAn hmt hpt hmatch
          have hsingle := hm i List.mem_cons_self
          simp only [List.map_cons, List.sum_cons]
          linarith

/-- The certificate measures masses in units of the cutoff divided by 100800. -/
def units : ℕ := 100800

def ceilDiv (n d : ℕ) : ℕ := (n + d - 1) / d

private theorem le_ceilDiv {n d : ℕ} (hd : 0 < d) : (n : ℝ) / d ≤ (ceilDiv n d : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have hmul : n ≤ ceilDiv n d * d := by
    have hmod := Nat.mod_lt (n + d - 1) hd
    have heq := Nat.mod_add_div (n + d - 1) d
    unfold ceilDiv
    rw [Nat.mul_comm ((n + d - 1) / d) d]
    omega
  exact_mod_cast hmul

def missingMultiple (d A i : ℕ) : Option ℕ :=
  (List.range' 1 d).find? fun h => !hit A ((h * i) % d)

def spanUpper (d A i : ℕ) : ℕ :=
  match missingMultiple d A i with
  | some h => ceilDiv (units * (h - 1)) h
  | none => units

def pureLevUpper (span h : ℕ) : ℕ :=
  let width := if h ≤ 3 then ceilDiv ((4 - h) * span + 5 * units / 8) 4
    else ceilDiv (5 * units) (8 * h)
  max (ceilDiv span 2) (max width (units - 21 * units / (4 * h)))

/-- The pure-word cap at a prescribed span, before testing the self-pair. -/
def upperFromSpan (d b r i span : ℕ) : ℕ :=
  let c := shiftedTarget d b r
  (List.range' 1 (2 * d + 8)).foldl (fun cap h =>
    let j := (h * i) % d
    let cap := if j == c && i != 0 then min cap (ceilDiv ((4 * h - 13) * units) (4 * h)) else cap
    if 2 ≤ h ∧ j = b then min cap (pureLevUpper span h) else cap) span

/-- Individual mass cap from the first absent multiple, the pure words and the self-pair. -/
def individualUpper (d b r A triple i : ℕ) : ℕ :=
  let cap := upperFromSpan d b r i (spanUpper d A i)
  if hit triple (shiftedTarget d b i) then min cap (units / 2) else cap

def orderedPairUpper (U V h k C : ℕ) : ℕ :=
  if h * U ≤ C then U + min V (ceilDiv (C - h * U) k) else ceilDiv C h

def budgetPairUpper (U V h k C : ℕ) : ℕ :=
  if h ≤ k then orderedPairUpper U V h k C else orderedPairUpper V U k h C

private theorem orderedPairUpper_sound {U V h k C : ℕ} {x y : ℝ}
    (hx : x ≤ U) (hy : y ≤ V) (hy0 : 0 ≤ y) (hh : 0 < h) (hhk : h ≤ k)
    (hxy : (h : ℝ) * x + (k : ℝ) * y ≤ C) :
    x + y ≤ (orderedPairUpper U V h k C : ℝ) := by
  have hk := hh.trans_le hhk
  have hle := pair_le_of_budget hx hy hy0 (Nat.cast_pos.mpr hh) (Nat.cast_le.mpr hhk) hxy
  unfold orderedPairUpper
  by_cases hb : h * U ≤ C
  · rw [ite_eq_left hb, Nat.cast_add, Nat.cast_min, add_min]
    refine le_min (hle.trans (min_le_left _ _)) ?_
    have hrest : ((C - h * U : ℕ) : ℝ) = (C : ℝ) - h * U := by rw [Nat.cast_sub hb, Nat.cast_mul]
    refine (hle.trans ((min_le_right _ _).trans (min_le_right _ _))).trans
      (add_le_add_right ?_ _)
    rw [← hrest]
    exact le_ceilDiv hk
  · rw [ite_eq_right hb]
    exact (hle.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (le_ceilDiv hh)

/-- The integer pair budget rounds the bound upwards. -/
theorem budgetPairUpper_sound {U V h k C : ℕ} {x y : ℝ}
    (hx : x ≤ U) (hy : y ≤ V) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hh : 0 < h) (hk : 0 < k)
    (hxy : (h : ℝ) * x + (k : ℝ) * y ≤ C) :
    x + y ≤ (budgetPairUpper U V h k C : ℝ) := by
  unfold budgetPairUpper
  by_cases hhk : h ≤ k
  · rw [ite_eq_left hhk]
    exact orderedPairUpper_sound hx hy hy0 hh hhk hxy
  · rw [ite_eq_right hhk, add_comm]
    exact orderedPairUpper_sound hy hx hx0 hk (le_of_not_ge hhk) (by linarith)

/-- The two-label cap using closure, the complementary phase pair and short shifted words. -/
def pairUpper (d b r A triple i j U V : ℕ) : ℕ :=
  let initial := if !hit A ((i + j) % d) || hit triple ((b + 2 * d - i - j) % d) then
    min (U + V) units else U + V
  (List.range' 1 7).foldl (fun cap h =>
    (List.range' 1 (8 - h)).foldl (fun cap k =>
      let t := (h * i + k * j) % d
      let cap := if !hit A t then min cap (budgetPairUpper U V h k ((h + k - 1) * units)) else cap
      if i != 0 && j != 0 && t == shiftedTarget d b r then
        min cap (budgetPairUpper U V h k ((4 * (h + k) - 13) * units / 4)) else cap) cap) initial

private theorem le_cast_foldl {α : Type*} {v : ℝ} {step : ℕ → α → ℕ} {init : ℕ} {L : List α}
    (hinit : v ≤ init) (hstep : ∀ (cap : ℕ) q, q ∈ L → v ≤ cap → v ≤ step cap q) :
    v ≤ ((L.foldl step init : ℕ) : ℝ) := by
  induction L generalizing init with
  | nil => exact hinit
  | cons q L ih =>
    exact ih (hstep init q List.mem_cons_self hinit) fun cap r hr h =>
      hstep cap r (List.mem_cons_of_mem _ hr) h

/-- Rounding the span supplied by the first absent multiple preserves its bound. -/
theorem spanUpper_sound {d A i : ℕ} {w : ℝ} (hbox : w ≤ units)
    (hmiss : ∀ h : ℕ, 0 < h → hit A ((h * i) % d) = false →
      w ≤ (units : ℝ) * ((h : ℝ) - 1) / h) : w ≤ (spanUpper d A i : ℝ) := by
  unfold spanUpper
  split
  · rename_i h heq
    have heq' : (List.range' 1 d).find? (fun h => !hit A ((h * i) % d)) = some h := heq
    have hr := List.mem_range'_1.mp (List.mem_of_find?_eq_some heq')
    have htest := List.find?_some heq'
    have hh : 0 < h := by omega
    refine (hmiss h hh (by simpa using htest)).trans ?_
    have hceil := le_ceilDiv (n := units * (h - 1)) hh
    rwa [Nat.cast_mul, Nat.cast_sub hr.1, Nat.cast_one] at hceil
  · exact hbox

/-- The individual cap keeps the bound supplied by every tested pure word and the self-pair. -/
theorem individualUpper_sound {d b r A triple i : ℕ} {m : ℝ}
    (hspan : m ≤ spanUpper d A i)
    (hshift : ∀ h : ℕ, 0 < h → (h * i) % d = shiftedTarget d b r → i ≠ 0 →
      m ≤ (ceilDiv ((4 * h - 13) * units) (4 * h) : ℝ))
    (hlev : ∀ h : ℕ, 2 ≤ h → (h * i) % d = b →
      m ≤ (pureLevUpper (spanUpper d A i) h : ℝ))
    (hhalf : hit triple (shiftedTarget d b i) = true → m ≤ (units / 2 : ℕ)) :
    m ≤ (individualUpper d b r A triple i : ℝ) := by
  unfold individualUpper upperFromSpan
  dsimp only
  let fold := (List.range' 1 (2 * d + 8)).foldl (fun cap h =>
    let j := h * i % d
    let cap := if j == shiftedTarget d b r && i != 0 then
      min cap (ceilDiv ((4 * h - 13) * units) (4 * h)) else cap
    if 2 ≤ h ∧ j = b then min cap (pureLevUpper (spanUpper d A i) h) else cap) (spanUpper d A i)
  have hfold : m ≤ (fold : ℝ) := by
    apply le_cast_foldl hspan
    intro cap h hh hcap
    have hpos : 0 < h := by have := (List.mem_range'_1.mp hh).1; omega
    have hshifted : m ≤ (if (h * i % d == shiftedTarget d b r && i != 0) then
      min cap (ceilDiv ((4 * h - 13) * units) (4 * h)) else cap : ℕ) := by
      split
      · rename_i htest
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at htest
        rw [Nat.cast_min]
        exact le_min hcap (hshift h hpos htest.1 htest.2)
      · exact hcap
    dsimp only
    split
    · rename_i htest
      rw [Nat.cast_min]
      exact le_min hshifted (hlev h htest.1 htest.2)
    · exact hshifted
  split
  · rename_i htest
    rw [Nat.cast_min]
    exact le_min hfold (hhalf htest)
  · exact hfold

/-- Each tested word supplies a valid upper bound for the same pair of masses. -/
theorem pairUpper_sound {d b r A triple i j U V : ℕ} {x y : ℝ}
    (hx : x ≤ U) (hy : y ≤ V) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hpair : hit A ((i + j) % d) = false ∨ hit triple ((b + 2 * d - i - j) % d) = true →
      x + y ≤ units)
    (hclosure : ∀ h k : ℕ, 0 < h → 0 < k → h + k ≤ 8 → hit A ((h * i + k * j) % d) = false →
      (h : ℝ) * x + (k : ℝ) * y ≤ ((h + k - 1) * units : ℕ))
    (hshift : ∀ h k : ℕ, 0 < h → 0 < k → h + k ≤ 8 →
      i ≠ 0 → j ≠ 0 → (h * i + k * j) % d = shiftedTarget d b r →
      (h : ℝ) * x + (k : ℝ) * y ≤ ((4 * (h + k) - 13) * units / 4 : ℕ)) :
    x + y ≤ (pairUpper d b r A triple i j U V : ℝ) := by
  unfold pairUpper
  apply le_cast_foldl
  · split
    · rename_i h
      rw [Nat.cast_min, Nat.cast_add]
      refine le_min (add_le_add hx hy) (hpair ?_)
      simpa only [Bool.or_eq_true, Bool.not_eq_true'] using h
    · push_cast
      exact add_le_add hx hy
  intro cap h hh hcap
  apply le_cast_foldl hcap
  intro cap' k hk hcap'
  have hh' := List.mem_range'_1.mp hh
  have hk' := List.mem_range'_1.mp hk
  have hh0 : 0 < h := by omega
  have hk0 : 0 < k := by omega
  have hhk : h + k ≤ 8 := by omega
  have hfirst : x + y ≤ (if !hit A ((h * i + k * j) % d) then
      min cap' (budgetPairUpper U V h k ((h + k - 1) * units)) else cap' : ℕ) := by
    split
    · rename_i h
      rw [Nat.cast_min]
      exact le_min hcap' (budgetPairUpper_sound hx hy hx0 hy0 hh0 hk0
        (hclosure _ _ hh0 hk0 hhk (by simpa using h)))
    · exact hcap'
  dsimp only
  split
  · rename_i h
    rw [Nat.cast_min]
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc] at h
    exact le_min hfirst (budgetPairUpper_sound hx hy hx0 hy0 hh0 hk0
      (hshift _ _ hh0 hk0 hhk h.1 h.2.1 h.2.2))
  · exact hfirst

def coarseUpper (d e : ℕ) (A : List ℕ) (upper : ℕ → ℕ) : ℕ :=
  (List.range e).foldl (fun cap k =>
    let cls := A.filter fun i => i % e == k
    let box := if A.any fun i => i % e == (2 * k) % e then
      (d / e) * (units / 2) else (d / e) * (13 * units / 32)
    cap + min (cls.map upper).sum box) 0

/-- Compute the preliminary bound in integer units. -/
def passesPreliminary (d b r : ℕ) (E : List ℕ) : Bool :=
  let A := 0 :: E
  let budget := d * units / 8
  if A.length * units ≤ budget then true else
    let mask := reach d E 1
    let triple := reach d E 3
    let upper := individualUpper d b r mask triple
    let total := (A.map upper).sum
    if total ≤ budget then true else
      if (List.range' 1 (d - 1)).any (fun e => d % e == 0 && b % e != 0 &&
          decide (coarseUpper d e A upper ≤ budget)) then true else
        let gain := fun i j => upper i + upper j - pairUpper d b r mask triple i j (upper i) (upper j)
        matchingCovers gain A.length A (total - budget)

/-- The physical mass bounds used by the preliminary comparison, in the integer scale of
`units`. The coarse bound uses the sum of the tighter cap at each projected label. -/
structure PreliminaryCaps (d b r : ℕ) (E : List ℕ) (m : ℕ → ℝ) : Prop where
  box : ∀ i ∈ 0 :: E, m i ≤ units
  single : ∀ i ∈ 0 :: E, m i ≤ individualUpper d b r (reach d E 1) (reach d E 3) i
  pair : ∀ i ∈ 0 :: E, ∀ j ∈ 0 :: E, i ≠ j → m i + m j ≤
    pairUpper d b r (reach d E 1) (reach d E 3) i j
      (individualUpper d b r (reach d E 1) (reach d E 3) i)
      (individualUpper d b r (reach d E 1) (reach d E 3) j)
  coarse : ∀ e : ℕ, 0 < e → e < d → d % e = 0 → b % e ≠ 0 →
    ((0 :: E).map m).sum ≤ coarseUpper d e (0 :: E) (individualUpper d b r (reach d E 1) (reach d E 3))

/-- The preliminary certificate bounds the sum of the physical masses by the scaled baseline. -/
theorem passesPreliminary_sound {d b r : ℕ} {E : List ℕ} {m : ℕ → ℝ}
    (hA : (0 :: E).Nodup) (hc : PreliminaryCaps d b r E m)
    (hpass : passesPreliminary d b r E = true) :
    ((0 :: E).map m).sum ≤ (d * units / 8 : ℕ) := by
  let A := 0 :: E
  let budget := d * units / 8
  let upper := individualUpper d b r (reach d E 1) (reach d E 3)
  let total := (A.map upper).sum
  have htotal : (total : ℝ) = (A.map fun i : ℕ => (upper i : ℝ)).sum := by
    simp only [total, Nat.cast_list_sum, List.map_map]
    rfl
  have hsingle : (A.map m).sum ≤ (total : ℝ) := htotal ▸ sum_map_le_of_pointwise hc.single
  change (A.map m).sum ≤ budget
  by_cases hbox : A.length * units ≤ budget
  · have h : (A.map m).sum ≤ (A.map fun _ : ℕ => (units : ℝ)).sum :=
      sum_map_le_of_pointwise hc.box
    have hscore : (A.map m).sum ≤ (A.length : ℝ) * units := by simpa using h
    exact hscore.trans (by exact_mod_cast hbox)
  by_cases hsum : total ≤ budget
  · exact hsingle.trans (Nat.cast_le.mpr hsum)
  let coarsePass := (List.range' 1 (d - 1)).any (fun e => d % e == 0 && b % e != 0 &&
    decide (coarseUpper d e A upper ≤ budget))
  by_cases hcoarse : coarsePass = true
  · obtain ⟨e, he, htest⟩ := List.any_eq_true.mp hcoarse
    have he' := List.mem_range'_1.mp he
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at htest
    exact (hc.coarse e (by omega) (by omega) htest.1.1 htest.1.2).trans (Nat.cast_le.mpr htest.2)
  let gain := fun i j => upper i + upper j -
    pairUpper d b r (reach d E 1) (reach d E 3) i j (upper i) (upper j)
  have hmatch : matchingCovers gain A.length A (total - budget) = true := by
    change (if A.length * units ≤ budget then true else if total ≤ budget then true else
      if coarsePass then true else matchingCovers gain A.length A (total - budget)) = true at hpass
    simpa only [ite_eq_right hbox, ite_eq_right hsum, ite_eq_right hcoarse] using hpass
  have hgain : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → m i + m j + gain i j ≤ (upper i : ℝ) + upper j := by
    intro i hi j hj hij
    let pair := pairUpper d b r (reach d E 1) (reach d E 3) i j (upper i) (upper j)
    change m i + m j + (↑(upper i + upper j - pair) : ℝ) ≤ _
    by_cases hp : pair ≤ upper i + upper j
    · have hpair : m i + m j ≤ (pair : ℝ) := hc.pair i hi j hj hij
      rw [Nat.cast_sub hp, Nat.cast_add]
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hp), Nat.cast_zero, add_zero]
      exact add_le_add (hc.single i hi) (hc.single j hj)
  have h := matchingCovers_sound hA hc.single hgain hmatch
  rw [← htotal, Nat.cast_sub (le_of_not_ge hsum)] at h
  linarith

/-- The supports that need a dual certificate, recorded by their residue masks. -/
def uncoveredMasks (d b r : ℕ) : List ℕ :=
  ((shiftedCases d b r).filter fun E => !passesPreliminary d b r E).map fun E => reach d E 1

/-- The exhaustive check leaves each real support to the preliminary bound or a recorded dual. -/
theorem passes_or_mem_uncovered {d b : ℕ} [NeZero d] {A : Finset (ZMod d)}
    (hA : Support d 3 A) {r : ZMod d} (hr : r ∈ A)
    (hmiss : ¬ WordSum A 3 ((b : ZMod d) - (r + r))) :
    passesPreliminary d b r.val (labelList A) = true ∨
      reach d (labelList A) 1 ∈ uncoveredMasks d b r.val := by
  cases hpass : passesPreliminary d b r.val (labelList A)
  · exact Or.inr (List.mem_map.mpr ⟨labelList A, List.mem_filter.mpr
      ⟨mem_shiftedCases_of_support hA hr hmiss, by simp [hpass]⟩, rfl⟩)
  · exact Or.inl rfl

end Erdos361.Certificates.LowBandsDense.Band5ShiftedScan
