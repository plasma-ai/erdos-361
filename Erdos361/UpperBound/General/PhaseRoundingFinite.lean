module

public import Erdos361.UpperBound.General.PhaseRounding
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite phase rounding

Reflection in a forbidden sum and compression of the two ranges of representatives give a finite
bound on the rounding error. -/

@[expose] public section

open scoped BigOperators

namespace Erdos361

/-- The first `A.card` nonnegative integers have the least possible sum. -/
private theorem natFinset_sum_ge_triangle (A : Finset ℕ) :
    (A.card : ℝ) * ((A.card : ℝ) - 1) / 2 ≤ ∑ p ∈ A, (p : ℝ) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert p A hp ih =>
    have hnot : p ∉ A := fun h => (lt_irrefl p) (hp p h)
    have hcard : A.card ≤ p := by
      simpa only [Finset.card_range] using
        (Finset.card_le_card (show A ⊆ Finset.range p from
          fun z hz => Finset.mem_range.mpr (hp z hz)))
    have hcard' : (A.card : ℝ) ≤ p := by exact_mod_cast hcard
    rw [Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one, Finset.sum_insert hnot]
    nlinarith only [ih, hcard']

/-- Remove the gap above the first band before applying the triangular lower bound. -/
private theorem sum_ge_of_two_ranges {h : ℕ} (C : Finset ℕ)
    (hl : ∀ p ∈ C, p ≤ h → 2 * p < h) :
    (C.card : ℝ) * ((C.card : ℝ) - 1) / 2 +
      (h : ℝ) / 2 * max 0 ((C.card : ℝ) - (h : ℝ) / 2 - 1 / 2) ≤ ∑ p ∈ C, (p : ℝ) := by
  let L := (h + 1) / 2
  let d := h + 1 - L
  let f (p : ℕ) := if p ≤ h then p else p - d
  let r := (C.filter fun p => ¬ p ≤ h).card
  have hlo (p : ℕ) (hp : p ∈ C) (hle : p ≤ h) : p < L := by
    have := hl p hp hle
    dsimp [L]
    omega
  have hhi (p : ℕ) (hgt : ¬ p ≤ h) : L ≤ p - d := by
    dsimp [d, L]
    omega
  have hfinj : Set.InjOn f C := by
    intro p hp q hq heq
    by_cases hp' : p ≤ h <;> by_cases hq' : q ≤ h
    · simpa only [f, ite_eq_left hp', ite_eq_left hq'] using heq
    · simp only [f, ite_eq_left hp', ite_eq_right hq'] at heq
      have := hlo p hp hp'
      have := hhi q hq'
      omega
    · simp only [f, ite_eq_right hp', ite_eq_left hq'] at heq
      have := hhi p hp'
      have := hlo q hq hq'
      omega
    · simp only [f, ite_eq_right hp', ite_eq_right hq'] at heq
      have hdp : d ≤ p := (Nat.sub_le _ _).trans (by omega)
      have hdq : d ≤ q := (Nat.sub_le _ _).trans (by omega)
      omega
  have htri := natFinset_sum_ge_triangle (C.image f)
  rw [Finset.card_image_of_injOn hfinj, Finset.sum_image hfinj] at htri
  have hlowCard : (C.filter fun p => p ≤ h).card ≤ L := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card (show (C.filter fun p => p ≤ h) ⊆ Finset.range L from by
        intro p hp
        obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_range.mpr (hlo p hp hle)))
  have hcardNat : C.card ≤ L + r := by
    have := Finset.card_filter_add_card_filter_not (s := C) (fun p => p ≤ h)
    dsimp [r]
    omega
  have hcard : (C.card : ℝ) ≤ (L : ℝ) + r := by exact_mod_cast hcardNat
  have hLNat : 2 * L ≤ h + 1 := by dsimp [L]; omega
  have hdNat : h ≤ 2 * d := by dsimp [d, L]; omega
  have hL : (L : ℝ) ≤ (h : ℝ) / 2 + 1 / 2 := by
    have h' : (2 : ℝ) * L ≤ (h : ℝ) + 1 := by exact_mod_cast hLNat
    linarith only [h']
  have hd : (h : ℝ) / 2 ≤ d := by
    have h' : (h : ℝ) ≤ (2 : ℝ) * d := by exact_mod_cast hdNat
    linarith only [h']
  have hr : max 0 ((C.card : ℝ) - (h : ℝ) / 2 - 1 / 2) ≤ (r : ℝ) :=
    max_le (Nat.cast_nonneg _) (by linarith only [hcard, hL])
  have hloss := mul_le_mul hd hr (le_max_left _ _) (Nat.cast_nonneg d)
  have hsplit : (∑ p ∈ C, (p : ℝ)) = (∑ p ∈ C, (f p : ℝ)) + (d : ℝ) * r := by
    calc
      _ = ∑ p ∈ C, ((f p : ℝ) + if ¬ p ≤ h then (d : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hle : p ≤ h
        · simp [f, hle]
        · have hdp : d ≤ p := (Nat.sub_le _ _).trans (by omega)
          simp only [f, ite_eq_right hle, ite_eq_left hle, Nat.cast_sub hdp, sub_add_cancel]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [r, nsmul_eq_mul, mul_comm]
  linarith only [htri, hloss, hsplit]

/-- Reflection in `h` on the representatives `0, …, x-1` of the residue classes. -/
private def gridReflect (x h p : ℕ) : ℕ :=
  if p ≤ h then h - p else x + h - p

/-- Reflection preserves each band and adds to `h` in the first band or `h+x` in the second. -/
private theorem gridReflect_spec {x h p : ℕ} (hh : h < x) (hp : p < x) :
    (gridReflect x h p ≤ h ↔ p ≤ h) ∧ gridReflect x h p < x ∧
      p + gridReflect x h p = if p ≤ h then h else h + x := by
  unfold gridReflect
  split_ifs <;> omega

/-- Reflection is an involution on the grid. -/
private theorem gridReflect_involutive {x h p : ℕ} (hh : h < x) (hp : p < x) :
    gridReflect x h (gridReflect x h p) = p := by
  obtain ⟨hside, hgrid, hsum⟩ := gridReflect_spec hh hp
  have hswap := (gridReflect_spec hh hgrid).2.2
  simp only [hside] at hswap
  omega

/-- An occupied grid that omits both representatives of the reflected sum has density
at most one half. Its rounding cost is bounded by the phase correction plus `1/2`. -/
theorem reflectedGrid_rounding {x h : ℕ} (hx : 0 < x) (hh : h < x) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p < x)
    (hpair : ∀ p ∈ A, ∀ r ∈ A, p + r ≠ h ∧ p + r ≠ h + x) :
    2 * A.card ≤ x ∧
      (A.card : ℝ) - (∑ p ∈ A, (p : ℝ)) / (x : ℝ) ≤
        (x : ℝ) * phaseRounding ((A.card : ℝ) / x) ((h : ℝ) / x) + 1 / 2 := by
  let R := gridReflect x h
  have hRinj : Set.InjOn R A := by
    intro p hp r hr heq
    have h := congrArg R heq
    simpa only [R, gridReflect_involutive hh (hA p hp), gridReflect_involutive hh (hA r hr)] using h
  have hout (p : ℕ) (hp : p ∈ A) : R p ∉ A := by
    intro hRp
    have hsum := (gridReflect_spec hh (hA p hp)).2.2
    have hno := hpair p hp (R p) hRp
    by_cases hbranch : p ≤ h
    · exact hno.1 (by simpa only [R, ite_eq_left hbranch] using hsum)
    · exact hno.2 (by simpa only [R, ite_eq_right hbranch] using hsum)
  have hdisj : Disjoint A (A.image R) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp him
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp him
    exact hout r hr hp
  have hcard : 2 * A.card ≤ x := by
    have hsub : A ∪ A.image R ⊆ Finset.range x := by
      intro p hp
      apply Finset.mem_range.mpr
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hA p hp
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
        exact (gridReflect_spec hh (hA r hr)).2.1
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hRinj,
      Finset.card_range, ← two_mul] at hc
  let fold (p : ℕ) := min p (R p)
  have hfold : Set.InjOn fold A := by
    intro p hp r hr heq
    by_cases hp' : p ≤ R p <;> by_cases hr' : r ≤ R r
    · simpa only [fold, min_eq_left hp', min_eq_left hr'] using heq
    · have hpR : p = R r := by
        simpa only [fold, min_eq_left hp', min_eq_right (le_of_not_ge hr')] using heq
      exact (hout r hr (hpR ▸ hp)).elim
    · have hRp : R p = r := by
        simpa only [fold, min_eq_right (le_of_not_ge hp'), min_eq_left hr'] using heq
      exact (hout p hp (hRp.symm ▸ hr)).elim
    · exact hRinj hp hr (by
        simpa only [fold, min_eq_right (le_of_not_ge hp'), min_eq_right (le_of_not_ge hr')] using heq)
  let C := A.image fold
  have hlow : ∀ p ∈ C, p ≤ h → 2 * p < h := by
    intro p hp hle
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hside, _, hsum⟩ := gridReflect_spec hh (hA z hz)
    have hne : z ≠ R z := fun heq => hout z hz (heq ▸ hz)
    have hz' : z ≤ h := by
      by_contra hz'
      have hRz : ¬ R z ≤ h := fun h => hz' (hside.mp h)
      exact (not_lt_of_ge hle) (lt_min (lt_of_not_ge hz') (lt_of_not_ge hRz))
    rw [ite_eq_left hz'] at hsum
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simp only [fold, min_eq_left hlt.le]
      change z + R z = h at hsum
      omega
    · simp only [fold, min_eq_right hlt.le]
      change z + R z = h at hsum
      omega
  have hestimate := sum_ge_of_two_ranges C hlow
  have hCcard : C.card = A.card := Finset.card_image_of_injOn hfold
  rw [hCcard] at hestimate
  have hfoldSum : (∑ p ∈ C, (p : ℝ)) ≤ ∑ p ∈ A, (p : ℝ) := by
    change (∑ p ∈ A.image fold, (p : ℝ)) ≤ _
    rw [Finset.sum_image hfold]
    exact Finset.sum_le_sum fun p _ => by exact_mod_cast min_le_left p (R p)
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hh' : (h : ℝ) < x := by exact_mod_cast hh
  have hcard' : (2 : ℝ) * A.card ≤ x := by exact_mod_cast hcard
  let k : ℝ := A.card
  let H : ℝ := (h : ℝ) / 2
  have hH : 0 ≤ H := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hmax : max 0 (k - H) ≤ max 0 (k - H - 1 / 2) + 1 / 2 :=
    max_le (by linarith only [le_max_left (0 : ℝ) (k - H - 1 / 2)])
      (by linarith only [le_max_right (0 : ℝ) (k - H - 1 / 2)])
  have hdiff := mul_le_mul_of_nonneg_left hmax hH
  have hmoment : k ^ 2 / 2 + H * max 0 (k - H) ≤ (∑ p ∈ A, (p : ℝ)) + (x : ℝ) / 2 := by
    change k * (k - 1) / 2 + H * max 0 (k - H - 1 / 2) ≤ _ at hestimate
    change 2 * k ≤ (x : ℝ) at hcard'
    have hh'' : 2 * H < (x : ℝ) := by dsimp [H]; linarith only [hh']
    nlinarith only [hestimate, hfoldSum, hdiff, hcard', hh'']
  have hscale : (x : ℝ) * phaseRounding (k / x) ((h : ℝ) / x) =
      k - (k ^ 2 / 2 + H * max 0 (k - H)) / (x : ℝ) := by
    have hmax' : max 0 (k / x - ((h : ℝ) / x) / 2) = max 0 (k - H) / (x : ℝ) := by
      have hterm : k / x - ((h : ℝ) / x) / 2 = (k - H) / (x : ℝ) := by
        dsimp [H]
        ring
      rw [hterm, ← max_div_div_right hx'.le, zero_div]
    unfold phaseRounding
    rw [hmax']
    dsimp [H]
    field_simp
    ring
  refine ⟨hcard, ?_⟩
  change k - (∑ p ∈ A, (p : ℝ)) / (x : ℝ) ≤
    (x : ℝ) * phaseRounding (k / x) ((h : ℝ) / x) + 1 / 2
  rw [hscale]
  have hquot := div_le_div_of_nonneg_right hmoment hx'.le
  have hhalf : ((x : ℝ) / 2) / (x : ℝ) = 1 / 2 := by field_simp
  simp only [add_div, hhalf] at hquot ⊢
  linarith only [hquot]

/-- The nonnegative offsets from `E` of the occupied sites in the last window. -/
noncomputable def lastWindowOffsets (S : AddSubmonoid ℕ) (x E : ℕ) : Finset ℕ := by
  classical
  exact ((lastWindow x E).filter (· ∈ S)).image (fun z => E - z)

/-- There is one last-window offset per occupied phase. -/
theorem lastWindowOffsets_card {S : AddSubmonoid ℕ} {x E : ℕ} (hx : x ∈ S) (hx₀ : 0 < x) :
    (lastWindowOffsets S x E).card = (rowResidues S x E).card := by
  classical
  have h : Set.InjOn (fun z : ℕ => E - z) ((lastWindow x E).filter (· ∈ S)) := by
    intro u hu v hv heq
    have huE := (Shared.mem_lastWindow.mp (Finset.mem_filter.mp hu).1).1
    have hvE := (Shared.mem_lastWindow.mp (Finset.mem_filter.mp hv).1).1
    change E - u = E - v at heq
    omega
  rw [lastWindowOffsets, Finset.card_image_of_injOn h, (Shared.projectedPrefixCard S x E hx hx₀).1]

/-- The forbidden reflected phase at cutoff `E`, with subtraction in `ZMod x`. -/
def targetPhaseOffset (n x E : ℕ) : ℕ := (2 * (E : ZMod x) - (n : ZMod x)).val

/-- The forbidden phase is a representative on the period grid. -/
theorem targetPhaseOffset_lt {n x E : ℕ} (hx : 0 < x) : targetPhaseOffset n x E < x := by
  let _ : NeZero x := ⟨hx.ne'⟩
  exact ZMod.val_lt _

/-- The phase representative is the signed remainder of `2 * E - n`. -/
theorem targetPhaseOffset_eq_emod {n x E : ℕ} (hx : 0 < x) :
    (targetPhaseOffset n x E : ℤ) = (2 * (E : ℤ) - (n : ℤ)) % (x : ℤ) := by
  let _ : NeZero x := ⟨hx.ne'⟩
  let j : ℤ := 2 * (E : ℤ) - (n : ℤ)
  have h : (j : ZMod x) = 2 * (E : ZMod x) - (n : ZMod x) := by
    dsimp only [j]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_two, Int.cast_natCast]
  have hval := ZMod.val_intCast (n := x) j
  rw [h] at hval
  exact hval

/-- The offsets lie on the period grid and omit both integer representatives
of the forbidden reflected sum. -/
theorem lastWindowOffsets_omission {S : AddSubmonoid ℕ} {n x E : ℕ}
    (hn : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hbudget : 2 * E + 1 ≤ n + x) :
    let A := lastWindowOffsets S x E
    let h := targetPhaseOffset n x E
    (∀ p ∈ A, p < x) ∧ (∀ p ∈ A, ∀ r ∈ A, p + r ≠ h ∧ p + r ≠ h + x) := by
  classical
  let _ : NeZero x := ⟨hx₀.ne'⟩
  intro A h
  have hlift (p : ℕ) (hp : p ∈ A) : ∃ u, u ∈ S ∧ u ≤ E ∧ E < u + x ∧ p = E - u := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨huW, huS⟩ := Finset.mem_filter.mp hu
    obtain ⟨huE, huB⟩ := Shared.mem_lastWindow.mp huW
    exact ⟨u, huS, huE, huB, rfl⟩
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨u, _, huE, huB, rfl⟩ := hlift p hp
    omega
  · intro p hp r hr
    obtain ⟨u, huS, huE, _, hpu⟩ := hlift p hp
    obtain ⟨v, hvS, hvE, _, hrv⟩ := hlift r hr
    have hpE : (p : ZMod x) + (u : ZMod x) = (E : ZMod x) := by
      rw [← Nat.cast_add, show p + u = E by omega]
    have hrE : (r : ZMod x) + (v : ZMod x) = (E : ZMod x) := by
      rw [← Nat.cast_add, show r + v = E by omega]
    have hh : (h : ZMod x) = 2 * (E : ZMod x) - (n : ZMod x) := ZMod.natCast_zmod_val _
    have hmiss : (u : ZMod x) + (v : ZMod x) ≠ (n : ZMod x) := by
      intro heq
      have h := Shared.wordOmission S n x 2 (fun _ => E) hn hx hx₀
        (by simpa only [Fin.sum_univ_two, two_mul] using hbudget)
      apply h
      refine (OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨![(u : ZMod x), (v : ZMod x)], ?_, ?_⟩
      · intro i
        fin_cases i
        · exact natCast_mem_rowResidues huS huE
        · exact natCast_mem_rowResidues hvS hvE
      · simpa [Fin.sum_univ_two] using heq
    have hforbid (heq : (p : ZMod x) + (r : ZMod x) = (h : ZMod x)) : False := by
      apply hmiss
      rw [hh] at heq
      linear_combination hpE + hrE - heq
    constructor <;> intro heq <;> apply hforbid
    · rw [← Nat.cast_add, heq]
    · rw [← Nat.cast_add, heq, Nat.cast_add, ZMod.natCast_self, add_zero]

end Erdos361
