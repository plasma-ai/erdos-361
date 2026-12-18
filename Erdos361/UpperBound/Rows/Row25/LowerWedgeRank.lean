module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeWords
import Erdos361.Certificates.Row3Grid.Sound
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Rows.Row25.TopQuotients
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! # The W32 rank check in a bounded quotient

The check ranges over compatible proper divisors of the quotient order. A unit
relabels any compatible target as one of these divisors. The credit bounds the
weighted rank, nesting orders the ranks, inherited repeats remove labels, and
the smaller stabilizer quotients bound the growth between slots.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row25

open Shared

/-- The rank vectors with decreasing entries and a weighted credit limit. -/
def lowerWedgeRankVectors : List ℕ → ℕ → ℕ → List (List ℕ)
  | [], _, _ => [[]]
  | h :: hs, credit, previous =>
      (List.range (min (credit / h) previous + 1)).flatMap fun r =>
        (lowerWedgeRankVectors hs (credit - h * r) r).map (r :: ·)

/-- Physical hypotheses sufficient to enumerate a rank vector. -/
def LowerWedgeRankVector : List ℕ → ℕ → ℕ → List ℕ → Prop
  | [], _, _, rs => rs = []
  | h :: hs, credit, previous, r :: rs =>
      0 < h ∧ h * r ≤ credit ∧ r ≤ previous ∧ LowerWedgeRankVector hs (credit - h * r) r rs
  | _ :: _, _, _, [] => False

/-- Total omission credit and decreasing supports give the recursive
admissibility used by the finite enumeration. -/
theorem lowerWedgeRankVector_of_credit {h r : List ℕ} {credit previous : ℕ}
    (hlength : h.length = r.length) (hpos : ∀ k ∈ h, 0 < k)
    (hcredit : (List.zipWith (· * ·) h r).sum ≤ credit)
    (hdecr : r.Pairwise (fun i j => j ≤ i)) (hprev : ∀ k ∈ r, k ≤ previous) :
    LowerWedgeRankVector h credit previous r := by
  induction h generalizing r credit previous with
  | nil =>
      have hnil : r = [] := List.length_eq_zero_iff.mp hlength.symm
      exact hnil
  | cons k hs ih =>
      cases r with
      | nil => simp at hlength
      | cons j rs =>
          have hj := hprev j List.mem_cons_self
          have hp := hpos k List.mem_cons_self
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlength
          change k * j + (List.zipWith (· * ·) hs rs).sum ≤ credit at hcredit
          have horder := List.pairwise_cons.mp hdecr
          exact ⟨hp, by omega, hj, ih hlength
            (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) (by omega) horder.2 horder.1⟩

/-- The enumeration contains every vector allowed by credit and nesting. -/
theorem lowerWedgeRankVectors_complete {h rs : List ℕ} {credit previous : ℕ}
    (hadm : LowerWedgeRankVector h credit previous rs) :
    rs ∈ lowerWedgeRankVectors h credit previous := by
  induction h generalizing rs credit previous with
  | nil =>
      change rs = [] at hadm
      simp [hadm, lowerWedgeRankVectors]
  | cons h hs ih =>
      cases rs with
      | nil => exact False.elim hadm
      | cons r rs =>
          obtain ⟨hh, hcredit, hprev, hrest⟩ := hadm
          have hdiv : r ≤ credit / h :=
            (Nat.le_div_iff_mul_le hh).2 (by simpa [Nat.mul_comm] using hcredit)
          apply List.mem_flatMap.mpr
          refine ⟨r, List.mem_range.mpr (Nat.lt_succ_of_le (le_min hdiv hprev)), ?_⟩
          exact List.mem_map.mpr ⟨rs, ih hrest, rfl⟩

/-- Distribute a requested number of copies among a finite set of slot
capacities, including every smaller count up to their total. -/
private theorem lowerWedge_allocate {ι : Type*} (I : Finset ι) (capacity : ι → ℕ) {k : ℕ}
    (hk : k ≤ ∑ i ∈ I, capacity i) :
    ∃ q : ι → ℕ, (∀ i ∈ I, q i ≤ capacity i) ∧ (∑ i ∈ I, q i) = k := by
  classical
  induction I using Finset.induction_on generalizing k with
  | empty =>
      have hz : k = 0 := by simpa using hk
      exact ⟨fun _ => 0, by simp, by simp [hz]⟩
  | @insert i I hi ih =>
      rw [Finset.sum_insert hi] at hk
      have hrest : k - min k (capacity i) ≤ ∑ j ∈ I, capacity j := by
        rcases le_total k (capacity i) with h | h
        · rw [min_eq_left h, Nat.sub_self]
          exact Nat.zero_le _
        · rw [min_eq_right h]
          omega
      obtain ⟨q, hq, hs⟩ := ih hrest
      refine ⟨fun j => if j = i then min k (capacity i) else q j, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp
        · simpa only [ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))] using hq j hj
      · rw [Finset.sum_insert hi, ite_eq_left rfl]
        have heq : (∑ j ∈ I, if j = i then min k (capacity i) else q j) = ∑ j ∈ I, q j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          exact ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))
        rw [heq, hs]
        have := min_le_left k (capacity i)
        omega

/-- Inherited copies give the unary repeat exclusion throughout the available
total, not only at its maximal multiplicity. -/
theorem lowerWedge_inheritedRepeat {S : AddSubmonoid ℕ} {n e h T : ℕ} {E : Fin h → ℕ}
    (hmiss : (n : ZMod e) ∉ sumFinset (fun i => rowResidues S e (E i)))
    (capacity : Fin h → ℕ) (hcap : ∀ i, capacity i * T ≤ E i)
    {r : ZMod e} (hr : r ∈ rowResidues S e T) {k : ℕ} (hk : k ≤ ∑ i, capacity i) :
    k • r ≠ (n : ZMod e) := by
  obtain ⟨q, hq, hsum⟩ := lowerWedge_allocate Finset.univ capacity hk
  have hfit (i : Fin h) : q i * T ≤ E i :=
    (Nat.mul_le_mul_right T (hq i (Finset.mem_univ i))).trans (hcap i)
  simpa only [hsum] using lowerWedge_repeat_ne hmiss hr q hfit

/-- The number of nonzero labels whose first `copies` repeats miss the target. -/
def lowerWedgeRepeatCap (e b copies : ℕ) : ℕ :=
  ((Finset.range e).filter fun r => r ≠ 0 ∧
    ∀ k ∈ Finset.range (min e copies), ((k + 1) * r) % e ≠ b).card

/-- A support with the inherited repeat omissions uses at most the checked
number of nonzero labels. This works directly in the actual target residue. -/
theorem lowerWedge_repeatRank {e n copies : ℕ} [NeZero e]
    {A : Finset (ZMod e)} (hzero : (0 : ZMod e) ∈ A)
    (hmiss : ∀ r ∈ A, ∀ k < min e copies, (k + 1) • r ≠ (n : ZMod e)) :
    A.card - 1 ≤ lowerWedgeRepeatCap e (n % e) copies := by
  classical
  have hsub : (A.erase 0).image ZMod.val ⊆
      (Finset.range e).filter (fun r => r ≠ 0 ∧
        ∀ k ∈ Finset.range (min e copies), ((k + 1) * r) % e ≠ n % e) := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩
    refine ⟨(ZMod.val_ne_zero z).mpr (Finset.ne_of_mem_erase hz), ?_⟩
    intro k hk heq
    apply hmiss z (Finset.mem_of_mem_erase hz) k (Finset.mem_range.mp hk)
    apply ZMod.val_injective e
    have hcast : (((k + 1) * z.val : ℕ) : ZMod e) = (k + 1) • z := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul]
    rw [← hcast, ZMod.val_natCast, ZMod.val_natCast]
    exact heq
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (ZMod.val_injective e), Finset.card_erase_of_mem hzero] at hcard
  exact hcard

/-- The actual residue satisfies the compatibility test when `4620` divides
the omitted target and the quotient order does not. -/
theorem lowerWedge_targetCompatible {e n : ℕ} (he : 0 < e) (h4620 : 4620 ∣ n) (hmiss : ¬ e ∣ n) :
    n % e ≠ 0 ∧ n % e < e ∧ Nat.gcd e 4620 ∣ n % e := by
  refine ⟨fun h => hmiss (Nat.dvd_of_mod_eq_zero h), Nat.mod_lt _ he, ?_⟩
  exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left e 4620)).mpr ((Nat.gcd_dvd_right e 4620).trans h4620)

/-- The arithmetic test for a smaller quotient giving the inherited growth. -/
def lowerWedgeGrowthOK (e b repeats receiving incoming : ℕ) : Bool :=
  (List.range (e + 1)).any fun d =>
    decide (1 < d ∧ d ∣ e ∧ ¬ d ∣ b) &&
      decide (e / d * (repeats * (((incoming + 1) * d + e - 1) / e - 1) + 1) ≤ receiving + 1)

/-- The smaller quotients of inherited copies supply the growth witness. -/
theorem lowerWedgeGrowthOK_of_supports {e n j : ℕ} [NeZero e] {A B : Finset (ZMod e)}
    (hA : (0 : ZMod e) ∈ A) (hB : (0 : ZMod e) ∈ B) (hj : 1 ≤ j) (hfit : j • A ⊆ B)
    (hmiss : (n : ZMod e) ∉ B) :
    lowerWedgeGrowthOK e (n % e) j (B.card - 1) (A.card - 1) = true := by
  obtain ⟨d, hd₀, hd, hdn, hgrowth⟩ := lowerWedge_growth hA hj hfit hmiss
  have hd₁ : 1 < d := by
    by_contra! hh
    have hd' : d = 1 := by omega
    exact hdn (hd' ▸ one_dvd n)
  have hdv : ¬ d ∣ n % e := fun h => hdn ((Nat.dvd_mod_iff hd).mp h)
  have hAcard := Finset.card_pos.mpr ⟨0, hA⟩
  have hBcard := Finset.card_pos.mpr ⟨0, hB⟩
  unfold lowerWedgeGrowthOK
  apply List.any_eq_true.mpr
  refine ⟨d, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (NeZero.ne e)) hd)), ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hd₁, hd, hdv⟩, by simpa only [Nat.sub_add_cancel hAcard, Nat.sub_add_cancel hBcard]
    using hgrowth⟩

/-- A scalar rank certificate for one word and order. The inheritance matrix,
repeat limits, and fixed-point charge are checked by the physical word proof. -/
structure LowerWedgeRankCell where
  order : ℕ
  multiplicities : List ℕ
  inheritance : List (List ℕ)
  repeatLimits : List ℕ
  hosts : List ℚ
  fixedCharge : ℕ
  cap : ℚ

/-- Test all pairwise growth inequalities for the given vector. -/
def lowerWedgeGrowthRowsOK (L : LowerWedgeRankCell) (b : ℕ) (r : List ℕ) : Bool :=
  (List.range r.length).all fun i =>
    (List.range r.length).all fun j =>
      let k := ((L.inheritance[i]?).getD [])[j]?.getD 0
      decide (j ≤ i ∨ k ≤ 1) ||
        lowerWedgeGrowthOK L.order b k (r[i]?.getD 0) (r[j]?.getD 0)

/-- The weighted nonzero width for this rank vector. -/
def lowerWedgeRankCost (L : LowerWedgeRankCell) (r : List ℕ) : ℚ :=
  ((List.range r.length).map fun i =>
    ((L.multiplicities[i]?.getD 0 : ℕ) : ℚ) * ((r[i]?.getD 0 : ℕ) : ℚ) *
      (L.hosts[i]?).getD 0).sum

private theorem rankCost_le_uniform {weights r : List ℕ} {credit previous : ℕ} {H : ℚ}
    (hH : 0 ≤ H) (host : ℕ → ℚ) (hhost : ∀ i, host i ≤ H)
    (hr : LowerWedgeRankVector weights credit previous r) :
    ((List.range r.length).map fun i =>
      ((weights[i]?.getD 0 : ℕ) : ℚ) * ((r[i]?.getD 0 : ℕ) : ℚ) * host i).sum ≤
      (credit : ℚ) * H := by
  induction weights generalizing r credit previous host with
  | nil =>
    change r = [] at hr
    subst r
    simpa using mul_nonneg (Nat.cast_nonneg (α := ℚ) credit) hH
  | cons w weights ih =>
    cases r with
    | nil => exact False.elim hr
    | cons v rs =>
      obtain ⟨-, hcredit, -, hrest⟩ := hr
      have hfirst := mul_le_mul_of_nonneg_left (hhost 0)
        (mul_nonneg (Nat.cast_nonneg (α := ℚ) w) (Nat.cast_nonneg (α := ℚ) v))
      have htail := ih (host := fun i => host (i + 1)) (fun i => hhost (i + 1)) hrest
      rw [Nat.cast_sub hcredit, Nat.cast_mul] at htail
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.sum_cons]
      linarith only [hfirst, htail]

private theorem le_foldl_max (xs : List ℚ) (a x : ℚ) (hx : x ≤ a ∨ x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simpa using hx
  | cons y ys ih =>
    change x ≤ ys.foldl max (max a y)
    apply ih
    rcases hx with hx | hx
    · exact Or.inl (hx.trans (le_max_left _ _))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr hx

/-- Relabeling by an additive automorphism preserves the repeat exclusions. -/
private theorem lowerWedgeRepeatCap_le {e b c : ℕ} [NeZero e] (hb : b < e)
    (σ : ZMod e ≃+ ZMod e) (hσ : σ (b : ZMod e) = c) (copies : ℕ) :
    lowerWedgeRepeatCap e b copies ≤ lowerWedgeRepeatCap e c copies := by
  unfold lowerWedgeRepeatCap
  refine Finset.card_le_card_of_injOn (fun r => (σ (r : ZMod e)).val) ?_ ?_
  · intro r hr
    obtain ⟨hr, hr₀, hmiss⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_, ?_⟩
    · rw [ZMod.val_ne_zero, σ.map_ne_zero_iff, ← ZMod.val_ne_zero,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)]
      exact hr₀
    · intro k hk heq
      apply hmiss k hk
      have h : (((k + 1) * r : ℕ) : ZMod e) = b := by
        apply σ.injective
        rw [Nat.cast_mul, ← nsmul_eq_mul, map_nsmul, hσ, nsmul_eq_mul,
          ← ZMod.natCast_zmod_val (σ r), ← Nat.cast_mul, ← ZMod.natCast_mod, heq]
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb] at h
  · intro r hr s hs h
    have heq := σ.injective (ZMod.val_injective e h)
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)] using
      congrArg ZMod.val heq

/-- A smaller quotient missing the target also misses any divisor of it. -/
private theorem lowerWedgeGrowthRowsOK_of_dvd {L : LowerWedgeRankCell} {b c : ℕ} {r : List ℕ}
    (hcb : c ∣ b) (h : lowerWedgeGrowthRowsOK L b r = true) :
    lowerWedgeGrowthRowsOK L c r = true := by
  simp only [lowerWedgeGrowthRowsOK, List.all_eq_true, Bool.or_eq_true_iff, lowerWedgeGrowthOK,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  intro i hi j hj
  rcases h i hi j hj with h | ⟨d, hd, ⟨hd₁, hde, hdb⟩, hgrowth⟩
  · exact Or.inl h
  · exact Or.inr ⟨d, hd, ⟨hd₁, hde, fun h => hdb (h.trans hcb)⟩, hgrowth⟩

/-- Try the uniform host bound, then test target constraints only for vectors over the cap. -/
def lowerWedgeRankOK (L : LowerWedgeRankCell) : Bool :=
  let credit := L.order - 2 - L.fixedCharge
  decide ((credit : ℚ) * L.hosts.foldl max 0 ≤ L.cap) ||
  let targets := (List.range L.order).filter fun b => decide (b ∣ L.order ∧ Nat.gcd L.order 4620 ∣ b)
  (lowerWedgeRankVectors L.multiplicities credit L.order).all fun r =>
    if lowerWedgeRankCost L r ≤ L.cap then true else
      targets.all fun b =>
        let repeatOK := (List.range r.length).all fun i =>
          decide (r[i]?.getD 0 ≤ lowerWedgeRepeatCap L.order b (L.repeatLimits[i]?.getD 0))
        !(repeatOK && lowerWedgeGrowthRowsOK L b r)

/-- A checked rank cell bounds the scalar width for any actually admissible vector. -/
theorem lowerWedgeRankOK_sound {L : LowerWedgeRankCell} {b : ℕ} {r : List ℕ}
    (hcheck : lowerWedgeRankOK L = true) (hb₀ : b ≠ 0) (hb : b < L.order)
    (hdiv : Nat.gcd L.order 4620 ∣ b)
    (hr : LowerWedgeRankVector L.multiplicities (L.order - 2 - L.fixedCharge) L.order r)
    (hrepeat : ∀ i < r.length, r[i]?.getD 0 ≤ lowerWedgeRepeatCap L.order b (L.repeatLimits[i]?.getD 0))
    (hgrowth : lowerWedgeGrowthRowsOK L b r = true) :
    lowerWedgeRankCost L r ≤ L.cap := by
  unfold lowerWedgeRankOK at hcheck
  rcases Bool.or_eq_true_iff.mp hcheck with hbound | hcheck
  · have hH : 0 ≤ L.hosts.foldl max 0 := le_foldl_max L.hosts 0 0 (Or.inl le_rfl)
    have hhost (i : ℕ) : (L.hosts[i]?).getD 0 ≤ L.hosts.foldl max 0 := by
      cases hi : L.hosts[i]? with
      | none => exact hH
      | some x => exact le_foldl_max L.hosts 0 x (Or.inr (List.mem_of_getElem? hi))
    exact (rankCost_le_uniform hH (fun i => (L.hosts[i]?).getD 0) hhost hr).trans
      (decide_eq_true_eq.mp hbound)
  by_contra hcost
  have h := List.all_eq_true.mp hcheck r (lowerWedgeRankVectors_complete hr)
  rw [ite_eq_right hcost] at h
  let _ : NeZero L.order := ⟨(Nat.zero_lt_of_lt hb).ne'⟩
  obtain ⟨c, hce, _, ⟨u, rfl⟩, hbc⟩ := ZMod.eq_unit_mul_divisor (b : ZMod L.order)
  have hcb : c ∣ b := by
    have h := congrArg (ZMod.castHom hce (ZMod c)) hbc
    rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, mul_zero] at h
    exact (ZMod.natCast_eq_zero_iff _ _).mp h
  have hclt := (Nat.le_of_dvd (Nat.pos_of_ne_zero hb₀) hcb).trans_lt hb
  have hgc : Nat.gcd L.order 4620 ∣ c := by
    let ψ := ZMod.castHom (Nat.gcd_dvd_left L.order 4620) (ZMod (Nat.gcd L.order 4620))
    have h := congrArg ψ hbc
    rw [map_natCast, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    exact (u.isUnit.map ψ).mul_left_cancel (by rw [← h, mul_zero])
  have hc := List.all_eq_true.mp h c (List.mem_filter.mpr
    ⟨List.mem_range.mpr hclt, decide_eq_true_eq.mpr ⟨hce, hgc⟩⟩)
  let σ : ZMod L.order ≃+ ZMod L.order := { u.mulLeft with map_add' := mul_add _ }
  have hσ : σ.symm (b : ZMod L.order) = c := σ.symm_apply_eq.mpr hbc
  have hrepeat' : ((List.range r.length).all fun i =>
      decide (r[i]?.getD 0 ≤ lowerWedgeRepeatCap L.order c (L.repeatLimits[i]?.getD 0))) = true := by
    exact List.all_eq_true.mpr fun i hi => decide_eq_true_eq.mpr
      ((hrepeat i (List.mem_range.mp hi)).trans (lowerWedgeRepeatCap_le hb σ.symm hσ _))
  have hgrowth' := lowerWedgeGrowthRowsOK_of_dvd hcb hgrowth
  simp only [hrepeat', hgrowth', Bool.and_self, Bool.not_true, Bool.false_eq_true] at hc

/-- Interpret the finite certificate on actual projected supports. The
cutoff proof supplies the repeat and inheritance budgets for these supports. -/
theorem lowerWedgeRankOK_of_supports {L : LowerWedgeRankCell} {n : ℕ} [NeZero L.order]
    {r : List ℕ} (hcheck : lowerWedgeRankOK L = true)
    (h4620 : 4620 ∣ n) (hmiss : ¬ L.order ∣ n)
    (hr : LowerWedgeRankVector L.multiplicities (L.order - 2 - L.fixedCharge) L.order r)
    (A : ℕ → Finset (ZMod L.order))
    (hzero : ∀ i < r.length, (0 : ZMod L.order) ∈ A i)
    (hrank : ∀ i < r.length, r[i]?.getD 0 = (A i).card - 1)
    (hrepeat : ∀ i < r.length, ∀ z ∈ A i, ∀ k < min L.order (L.repeatLimits[i]?.getD 0),
      (k + 1) • z ≠ (n : ZMod L.order))
    (hfit : ∀ i < r.length, ∀ j < r.length, i < j →
      (((L.inheritance[i]?).getD [])[j]?.getD 0) • A j ⊆ A i)
    (hmissA : ∀ i < r.length, (n : ZMod L.order) ∉ A i) :
    lowerWedgeRankCost L r ≤ L.cap := by
  have he : 0 < L.order := Nat.pos_of_ne_zero (NeZero.ne L.order)
  obtain ⟨hb₀, hb, hdiv⟩ := lowerWedge_targetCompatible he h4620 hmiss
  apply lowerWedgeRankOK_sound hcheck hb₀ hb hdiv hr
  · intro i hi
    rw [hrank i hi]
    exact lowerWedge_repeatRank (hzero i hi) (hrepeat i hi)
  · unfold lowerWedgeGrowthRowsOK
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    let k := ((L.inheritance[i]?).getD [])[j]?.getD 0
    change (decide (j ≤ i ∨ k ≤ 1) ||
      lowerWedgeGrowthOK L.order (n % L.order) k (r[i]?.getD 0) (r[j]?.getD 0)) = true
    by_cases hb : j ≤ i ∨ k ≤ 1
    · simp [hb]
    · have hij : i < j := lt_of_not_ge fun h => hb (Or.inl h)
      have hk : 1 ≤ k := (lt_of_not_ge fun h => hb (Or.inr h)).le
      have h := lowerWedgeGrowthOK_of_supports (hzero j hj') (hzero i hi') hk
        (hfit i hi' j hj' hij) (hmissA i hi')
      rw [hrank i hi', hrank j hj', h, Bool.or_true]

/-- Combine the certified nonzero rank cost with the weighted zero-fiber
cap in the same actual quotient. The per-window premise is supplied by the
finite or limiting host-width lemma. -/
theorem lowerWedge_scalar_le_of_rank {L : LowerWedgeRankCell} {r : List ℕ}
    (he : 0 < L.order) (hnonzero : lowerWedgeRankCost L r ≤ L.cap)
    (m q : ℕ → ℝ) (zeroCap : ℝ)
    (hhost : ∀ i < r.length, (L.order : ℝ) * m i ≤
      (r[i]?.getD 0 : ℝ) * (L.hosts[i]?.getD 0 : ℝ) + q i)
    (hzero : (∑ i ∈ Finset.range r.length, (L.multiplicities[i]?.getD 0 : ℝ) * q i) ≤ zeroCap) :
    (∑ i ∈ Finset.range r.length, (L.multiplicities[i]?.getD 0 : ℝ) * m i) ≤
      ((L.cap : ℝ) + zeroCap) / L.order := by
  have hc := (Rat.cast_le (K := ℝ)).mpr hnonzero
  have hc' : (∑ i ∈ Finset.range r.length, (L.multiplicities[i]?.getD 0 : ℝ) *
      (r[i]?.getD 0 : ℝ) * (L.hosts[i]?.getD 0 : ℝ)) ≤ (L.cap : ℝ) := by
    simpa only [lowerWedgeRankCost, Rat.cast_list_sum, List.map_map, Function.comp_def,
      Rat.cast_mul, Rat.cast_natCast, Certificates.Row3Grid.sum_range_list] using hc
  have hsum := Finset.sum_le_sum (s := Finset.range r.length) fun i hi =>
    mul_le_mul_of_nonneg_left (hhost i (Finset.mem_range.mp hi))
      (Nat.cast_nonneg (L.multiplicities[i]?.getD 0) : (0 : ℝ) ≤ _)
  have hsum' : (L.order : ℝ) *
      (∑ i ∈ Finset.range r.length, (L.multiplicities[i]?.getD 0 : ℝ) * m i) ≤
      (∑ i ∈ Finset.range r.length, (L.multiplicities[i]?.getD 0 : ℝ) *
        (r[i]?.getD 0 : ℝ) * (L.hosts[i]?.getD 0 : ℝ)) +
      ∑ i ∈ Finset.range r.length, (L.multiplicities[i]?.getD 0 : ℝ) * q i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simpa only [mul_left_comm, mul_add, mul_assoc] using hsum
  apply (le_div_iff₀ (Nat.cast_pos.mpr he : (0 : ℝ) < L.order)).mpr
  rw [mul_comm]
  linarith only [hsum', hc', hzero]

/-- Discharge one bounded-order scalar from the real host widths and the
selected zero-fiber pair. The exact cost of this pair is checked with the
envelope at the cell corners. -/
theorem lowerWedge_scalar_le_of_rank_and_pair {L : LowerWedgeRankCell} {r : List ℕ}
    (he : 0 < L.order) (hnonzero : lowerWedgeRankCost L r ≤ L.cap)
    (m q w : ℕ → ℝ) {limit : ℝ}
    (hhost : ∀ i < r.length, (L.order : ℝ) * m i ≤
      (r[i]?.getD 0 : ℝ) * (L.hosts[i]?.getD 0 : ℝ) + q i)
    (hq : ∀ i < r.length, q i ≤ w i)
    (hzero : (∑ i ∈ Finset.range r.length, (L.multiplicities[i]?.getD 0 : ℝ) * w i) ≤
        (L.order : ℝ) * limit - L.cap ∨
      ∃ i < r.length, ∃ j < r.length, i ≠ j ∧ ∃ B : ℝ, q i + q j ≤ B ∧
        (∑ k ∈ Finset.range r.length, (L.multiplicities[k]?.getD 0 : ℝ) * w k) -
          min (L.multiplicities[i]?.getD 0 : ℝ) (L.multiplicities[j]?.getD 0 : ℝ) *
            (w i + w j - B) ≤ (L.order : ℝ) * limit - L.cap) :
    (∑ i ∈ Finset.range r.length, (L.multiplicities[i]?.getD 0 : ℝ) * m i) ≤ limit := by
  let h (i : ℕ) : ℝ := L.multiplicities[i]?.getD 0
  have hh (i : ℕ) : 0 ≤ h i := Nat.cast_nonneg _
  have hzero' : (∑ i ∈ Finset.range r.length, h i * q i) ≤ (L.order : ℝ) * limit - L.cap := by
    rcases hzero with hcost | ⟨i, hi, j, hj, hij, B, hB, hcost⟩
    · refine (Finset.sum_le_sum fun i hi => ?_).trans hcost
      exact mul_le_mul_of_nonneg_left (hq i (Finset.mem_range.mp hi)) (hh i)
    · exact (lowerWedge_weightedZero (Finset.range r.length) (Finset.mem_range.mpr hi)
        (Finset.mem_range.mpr hj) hij h q w (fun k _ => hh k)
        (fun k hk => hq k (Finset.mem_range.mp hk)) hB).trans hcost
  have h := lowerWedge_scalar_le_of_rank he hnonzero m q _ hhost hzero'
  have he₀ : (0 : ℝ) < L.order := Nat.cast_pos.mpr he
  have hmul := (le_div_iff₀ he₀).mp h
  apply le_of_mul_le_mul_right _ he₀
  nlinarith only [hmul]

/-- The large-order scalar cap follows from the credit of the same
word in its actual quotient. No bounded-order rank check is needed here. -/
theorem lowerWedge_largeOrder_scalar
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {h : ℕ} (hP : StandingProfile U S P a) (hh : 2 ≤ h)
    {y : ℕ → ℕ} (hy : IsActualPeriod U S y a) {T : Fin h → ℕ → ℕ} {t : Fin h → ℝ}
    (hT : ∀ i, Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (t i)))
    (hlarge : ∀ᶠ n in U, ∃ e : ℕ, 97 ≤ e ∧
      (∑ i, (rowResidues (S n) e (T i n)).card) + 2 ≤ e + h ∧
      ∀ i, (rowResidues (S n) (y n) (T i n)).card * e ≤
        (rowResidues (S n) e (T i n)).card * y n) :
    (∑ i, windowMass P a (t i)) ≤ (1 + ((h : ℝ) - 2) / 97) * a := by
  classical
  let c : ℝ := 1 + ((h : ℝ) - 2) / 97
  have hlim := tendsto_finsetSum Finset.univ fun i _ =>
    projectedPrefixLimit U S P y a hP.toIsProfile hy (T i) (t i) (hT i)
  refine le_of_tendsto_of_tendsto hlim (hy.tendsto.const_mul c) ?_
  filter_upwards [hlarge] with n hn
  obtain ⟨e, he, hcredit, hslots⟩ := hn
  have heℝ : (97 : ℝ) ≤ e := by exact_mod_cast he
  have hhℝ : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => hslots i
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hb
  have hbc := (show ((∑ i, (rowResidues (S n) (y n) (T i n)).card : ℕ) : ℝ) * e ≤
      ((∑ i, (rowResidues (S n) e (T i n)).card : ℕ) : ℝ) * y n from by exact_mod_cast hb)
  have hcredit' :
      ((∑ i, (rowResidues (S n) e (T i n)).card : ℕ) : ℝ) + 2 ≤ e + h := by
    exact_mod_cast hcredit
  have hcoeff : (e : ℝ) + h - 2 ≤ e * c := by
    dsimp [c]
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ e - 97 by linarith)
      (show (0 : ℝ) ≤ (h : ℝ) - 2 by linarith)]
  have hb' : ((∑ i, (rowResidues (S n) (y n) (T i n)).card : ℕ) : ℝ) ≤ c * y n := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < e by linarith)
    have hf := mul_le_mul_of_nonneg_right (show
      ((∑ i, (rowResidues (S n) e (T i n)).card : ℕ) : ℝ) ≤ e + h - 2 by linarith)
      (Nat.cast_nonneg (y n))
    have hg := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg (y n))
    nlinarith only [hbc, hf, hg]
  have hdiv := div_le_div_of_nonneg_right hb' (Nat.cast_nonneg n)
  simpa only [Nat.cast_sum, Finset.sum_div, mul_div_assoc] using hdiv

/-- Dispatch a W32 word to its actual bounded quotient, or use its large
quotient credit. The bounded-order premise uses exactly the frozen supports
chosen by the word, with no assumption about the quotient of another word. -/
theorem lowerWedge_scalar_of_boundedCases
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a cap : ℝ}
    {h : ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hh : 2 ≤ h) {y : ℕ → ℕ} (hy : IsActualPeriod U S y a)
    {T : Fin h → ℕ → ℕ} {t : Fin h → ℝ}
    (hT : ∀ i, Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (t i)))
    (hbudget : ∀ᶠ n in U, ∑ i, T i n + 1 ≤ n + y n)
    (hnest : ∀ i j, t i ≤ t j → ∀ᶠ n in U, T i n ≤ T j n)
    (hbare : (1 + ((h : ℝ) - 2) / 97) * a ≤ cap)
    (hsmall : ∀ (e : ℕ) (b : ZMod e) (A : Fin h → Finset (ZMod e)), 8 ≤ e → e < 97 →
      b ≠ 0 → (∀ᶠ n in U, e ∣ y n ∧ (n : ZMod e) = b ∧
        ∀ i, rowResidues (S n) e (T i n) = A i) →
      (∀ i, (0 : ZMod e) ∈ A i) → b ∉ sumFinset A → Aperiodic (sumFinset A) →
      (∑ i, (A i).card) + 2 ≤ e + h → (∀ i j, t i ≤ t j → A i ⊆ A j) →
      (∀ i, windowMass P a (t i) ≤ (A i).card * a / e) →
      (∑ i, windowMass P a (t i)) ≤ cap) :
    (∑ i, windowMass P a (t i)) ≤ cap := by
  have hhℝ : (2 : ℝ) ≤ h := by exact_mod_cast hh
  rcases le_or_gt (∑ i, windowMass P a (t i)) a with hle | hgt
  · have hprod := mul_nonneg (sub_nonneg.mpr hhℝ) hy.pos.le
    exact hle.trans ((by nlinarith only [hprod] : a ≤ (1 + ((h : ℝ) - 2) / 97) * a).trans hbare)
  obtain ⟨e, b, A, he, hb, hA, hzero, hmiss, haper, hcredit, hnestA, hslot⟩ :=
    surplusWord hP h420 hy hh hT hbudget hnest hgt
  rcases lt_or_ge e 97 with hsmallOrder | hlarge
  · refine hsmall e b A he hsmallOrder hb (hA.mono fun n hn => ⟨hn.1, hn.2.1, ?_⟩)
      hzero hmiss haper hcredit hnestA hslot
    intro i
    rw [← image_cast_rowResidues hn.1, hn.2.2 i]
  have heℝ : (97 : ℝ) ≤ e := by exact_mod_cast hlarge
  have hcreditℝ : (∑ i, ((A i).card : ℝ)) + 2 ≤ (e : ℝ) + h := by exact_mod_cast hcredit
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hslot i
  rw [← Finset.sum_div, ← Finset.sum_mul] at hsum
  refine hsum.trans (((div_le_iff₀ (show (0 : ℝ) < e by linarith)).mpr ?_).trans hbare)
  have hm := mul_le_mul_of_nonneg_right (show (∑ i, ((A i).card : ℝ)) ≤ (e : ℝ) + h - 2 by linarith)
    hy.pos.le
  have hd := mul_nonneg (show (0 : ℝ) ≤ (e : ℝ) - 97 by linarith)
    (mul_nonneg (sub_nonneg.mpr hhℝ) hy.pos.le)
  nlinarith only [hm, hd]

end Erdos361.Row25
