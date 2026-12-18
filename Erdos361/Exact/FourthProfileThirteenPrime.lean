module

public import Erdos361.Exact.FourthProfileThirteenData
public import Erdos361.UpperBound.Rows.Row25.Conductor
public import Erdos361.UpperBound.Rows.Row25.Shallow
public import Erdos361.UpperBound.Rows.Row25.G22Guards
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeConductorsGlobal
public import Erdos361.UpperBound.Anchors.LiteralConductor
public import Erdos361.Certificates.T4Conductor.Checker
import Erdos361.UpperBound.Rows.Row19.PrimeRanks
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.General.ConductorBounds
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rank costs at a positive prime conductor on the fourth band -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row19

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A positive conductor strictly raises the cost of every occupied
nonzero label above the first triangular rank. Otherwise the copies
of this label reaching the target afford a strict receiver bound. -/
private theorem fourth_prime_receiver (D : FourthThirteenData U S P a s)
    {p : ℕ} [Fact p.Prime] (hp : 13 ≤ p) {μ lam : ZMod p → ℝ}
    (hL : LabelProfile U S s p μ lam) {b : ZMod p} (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) (htail : LabelTail U S p 0 d)
    {r : ZMod p} (hr : r ≠ 0) (hpos : 0 < μ r) :
    1 < ((p : ℝ) - 1) * ((s - μ r) / (1 - d)) := by
  have hs : 0 < s := by linarith [D.hl]
  have hp₀ : 0 < p := by omega
  let k := (b / r).val
  have hsum : ∑ _ : Fin k, r = b := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (k : ZMod p) = b / r from ZMod.natCast_zmod_val _, div_mul_cancel₀ _ hr]
  have hpack := labelPacking hp₀ D.hP hs.le hL hpos
  have hl := labelTail_add_labelCost hd.le htail
    (labelCost_of_leastScale D.hP.le_atTop hL hpos)
  rw [zero_add] at hl
  have hw := labelTailRow D.hP hL hs.le hp₀ hb (fun _ : Fin k => r) (fun _ => hpos)
    hd.le (by rw [hsum, sub_self]; exact htail)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw
  rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]
  have hkn : k < p := ZMod.val_lt _
  have hkp : (k : ℝ) ≤ p - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show k + 1 ≤ p by omega)
  rcases lt_or_eq_of_le hkp with hk | hk
  · have hz : 0 < s - μ r := by
      by_contra! h
      nlinarith only [hw, hd', mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) h]
    nlinarith only [hw, mul_lt_mul_of_pos_right hk hz]
  have hk₁ : (12 : ℝ) ≤ k := by linarith [(show (13 : ℝ) ≤ p by exact_mod_cast hp)]
  have hk₂ : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
  have hc : LabelCost U S p (b - ∑ _ : Fin k, r) 0 := by
    rw [hsum, sub_self]
    exact labelCost_zero p
  have hrec := labelReceiverRow Shared.sumsetGrowth D.hP hL hs hp₀ hb hk₂
    (fun _ => r) (fun _ => hpos) (by norm_num) hc hl le_rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrec
  rw [max_eq_left (show 1 - 0 - ((k : ℝ) - 1) * s - lam r ≤ 0 by
    nlinarith only [D.ha, D.hl, hpack.2, mul_le_mul_of_nonneg_right hk₁ hs.le])] at hrec
  have hslack : max 0 (d + lam r - s) < d := max_lt hd (by linarith only [hpos, hpack.1])
  rw [← hk]
  linarith only [hslack, hrec]

set_option maxHeartbeats 800000 in
/-- Sort the positive nonzero labels by normalized vacancy. The resulting
rank costs satisfy all partition rows, and every entry is strictly
above the first triangular rank. -/
theorem fourth_prime_ranks (D : FourthThirteenData U S P a s)
    {p : ℕ} [Fact p.Prime] (hp : 13 ≤ p) {μ lam : ZMod p → ℝ}
    (hL : LabelProfile U S s p μ lam) {b : ZMod p} (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) (htail : LabelTail U S p 0 d) :
    ∃ k ≤ p - 1, ∃ v : Fin k → ℝ, Monotone v ∧ (∀ i, 0 ≤ v i) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ j : Fin m → Fin k, p - 1 ≤ ∑ i, ((j i).val + 1) →
        1 ≤ ∑ i, v (j i)) ∧ (∀ i, 1 < ((p : ℝ) - 1) * v i) ∧
        p * P s = μ 0 + k * s - (1 - d) * ∑ i, v i := by
  classical
  let T := 1 - d
  have hT : 0 < T := sub_pos.mpr hd'
  have hs : 0 ≤ s := by linarith [D.hl]
  have hp₀ : 0 < p := by omega
  have hμ := labelMass_nonneg hL
  have hμs (r : ZMod p) : μ r ≤ s :=
    (labelMass_le_width hp₀ D.hP hs hL r).trans (max_le hs (by linarith [D.ha]))
  have hw : ConductorWords s T b μ := by
    intro h w _ hpos hsum
    have hrow := labelTailRow D.hP hL hs hp₀ hb w hpos hd.le
      (by rw [hsum, sub_self]; exact htail)
    dsimp [T]
    linarith only [hrow]
  let δ (r : ZMod p) : ℝ := if r = 0 then 0 else if 0 < μ r then (s - μ r) / T else 1
  have hδ0 : δ 0 = 0 := by simp [δ]
  have hδactive (r : ZMod p) (hr : r ≠ 0) (hpos : 0 < μ r) : δ r = (s - μ r) / T := by
    simp [δ, hr, hpos]
  have hδinactive (r : ZMod p) (hr : r ≠ 0) (hpos : ¬ 0 < μ r) : δ r = 1 := by
    simp [δ, hr, hpos]
  have hδ (r : ZMod p) : 0 ≤ δ r := by
    by_cases hr : r = 0
    · simp [hr, hδ0]
    by_cases hpos : 0 < μ r
    · rw [hδactive r hr hpos]
      exact div_nonneg (sub_nonneg.mpr (hμs r)) hT.le
    · simp [hδinactive r hr hpos]
  have hword (k : ℕ) (r : Fin k → ZMod p) (hsum : ∑ i, r i = b) : 1 ≤ ∑ i, δ (r i) := by
    by_cases hbad : ∃ i, r i ≠ 0 ∧ ¬ 0 < μ (r i)
    · obtain ⟨i, hi, hpos⟩ := hbad
      have hi' := Finset.single_le_sum (f := fun j => δ (r j)) (fun j _ => hδ (r j))
        (Finset.mem_univ i)
      rwa [hδinactive _ hi hpos] at hi'
    -- Delete zero slots before using the word rows.
    let I := Finset.univ.filter (fun i => r i ≠ 0)
    let E := (I.equivFinOfCardEq rfl).symm
    let u (i : Fin I.card) := r (E i).1
    have hnonzero (i : Fin I.card) : u i ≠ 0 := (Finset.mem_filter.mp (E i).2).2
    have hpos (i : Fin I.card) : 0 < μ (u i) := by
      by_contra hneg
      exact hbad ⟨(E i).1, hnonzero i, hneg⟩
    have hrestrict {α : Type} [AddCommMonoid α] (f : ZMod p → α) (hf : f 0 = 0) :
        (∑ i, f (u i)) = ∑ i, f (r i) := by
      calc
        _ = ∑ i : I, f (r i.1) := Equiv.sum_comp E _
        _ = ∑ i ∈ I, f (r i) := Finset.sum_coe_sort I (fun i : Fin k => f (r i))
        _ = _ := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          have hzero : r i = 0 := by simpa [I] using hi
          rw [hzero, hf]
    have husum : (∑ i, u i) = b := (hrestrict (fun x : ZMod p => x) rfl).trans hsum
    have hrow := hw I.card u hnonzero hpos husum
    have hsumδ : (∑ i, δ (u i)) * T = (I.card : ℝ) * s - ∑ i, μ (u i) := by
      simp_rw [hδactive _ (hnonzero _) (hpos _)]
      rw [← Finset.sum_div, div_mul_cancel₀ _ hT.ne', Finset.sum_sub_distrib]
      simp
    have hone : 1 ≤ ∑ i, δ (u i) := by
      apply (le_of_mul_le_mul_right · hT)
      rw [one_mul, hsumδ]
      linarith only [hrow]
    rw [← hrestrict δ hδ0]
    exact hone
  -- Sort the positive nonzero labels by vacancy.
  let Q := Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ 0 < μ r)
  have hnot₀ : 0 ∉ Q := by simp [Q]
  have hJ : Q.card ≤ p - 1 := by
    have hsub : Q ⊆ Finset.univ.erase 0 := by
      intro r hr
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hr).2.1, Finset.mem_univ _⟩
    have h := Finset.card_le_card hsub
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ,
      ZMod.card] using h
  let E := (Q.equivFinOfCardEq rfl).symm
  let raw (i : Fin Q.card) := δ (E i).1
  let σ := Tuple.sort raw
  let r (i : Fin Q.card) := (E (σ i)).1
  let v (i : Fin Q.card) := δ (r i)
  have hinj : Function.Injective r := Subtype.val_injective.comp (E.injective.comp σ.injective)
  have hmono : Monotone v := Tuple.monotone_sort raw
  have hrank (m : ℕ) (hm : 1 ≤ m) (j : Fin m → Fin Q.card)
      (hj : p - 1 ≤ ∑ i, ((j i).val + 1)) : 1 ≤ ∑ i, v (j i) := by
    let A (i : Fin m) := insert 0 ((Finset.Iic (j i)).image r)
    have hzero (i : Fin m) : (0 : ZMod p) ∈ A i := Finset.mem_insert_self _ _
    have hcard (i : Fin m) : (j i).val + 1 + 1 ≤ (A i).card := by
      have hno : 0 ∉ (Finset.Iic (j i)).image r := by
        intro hi
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
        exact hnot₀ (ht ▸ (E (σ t)).2)
      change _ ≤ (insert 0 ((Finset.Iic (j i)).image r)).card
      rw [Finset.card_insert_of_notMem hno, Finset.card_image_of_injective _ hinj, Fin.card_Iic]
    have hcost (i : Fin m) (z : ZMod p) (hz : z ∈ A i) : δ z ≤ v (j i) := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hδ0]
        exact hδ _
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        exact hmono (Finset.mem_Iic.mp ht)
    exact one_le_cost_of_primeRankWord A b (fun i => (j i).val + 1) δ (fun i => v (j i))
      hm hzero hcard hj hcost (hword m)
  have hsumδ : ∑ q ∈ Q, δ q = ∑ i, v i := by
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp (σ.trans E) (fun q : Q => δ q.1)).symm
  have hbalance (q : ZMod p) (hq : q ∈ Q) : μ q = s - T * δ q := by
    obtain ⟨hq₀, hqpos⟩ := (Finset.mem_filter.mp hq).2
    rw [hδactive q hq₀ hqpos, mul_div_cancel₀ _ hT.ne']
    ring
  have hmassQ : (∑ q ∈ Q, μ q) = (Q.card : ℝ) * s - T * ∑ i, v i := by
    rw [Finset.sum_congr rfl hbalance, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumδ]
    simp
  have htotal : (∑ q : ZMod p, μ q) = μ 0 + ∑ q ∈ Q, μ q := by
    calc
      _ = ∑ q ∈ insert 0 Q, μ q := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro q _ hq
        have hq₀ : q ≠ 0 := fun h => hq (Finset.mem_insert.mpr (Or.inl h))
        have hqpos : ¬ 0 < μ q := fun h => hq (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀, h⟩))
        exact le_antisymm (le_of_not_gt hqpos) (hμ q)
      _ = _ := Finset.sum_insert hnot₀
  refine ⟨Q.card, hJ, v, hmono, fun i => hδ (r i), hrank, ?_, ?_⟩
  · intro i
    obtain ⟨hr, hpos⟩ := (Finset.mem_filter.mp (E (σ i)).2).2
    rw [show v i = (s - μ (r i)) / T from hδactive (r i) hr hpos]
    exact fourth_prime_receiver D hp hL hb hd hd' htail hr hpos
  · rw [sum_labelMass D.hP.toIsProfile hL, hmassQ] at htotal
    exact htotal.trans (add_sub_assoc _ _ _).symm

open Row25

/-- Keep a strict margin outside the range of the prime partition argument.
At scale zero the only permitted tie has order thirteen. -/
def fourthMargin (e k : ℕ) (A : ℚ) : ℚ :=
  if 13 ≤ e ∧ 0 < k ∧ 2 * k < e - 1 ∧ (e = 13 ∨ 0 < A) then 0 else 1 / 100000

def fourthCornerOK (e k : ℕ) (A s D : ℚ) : Bool :=
  let R := (Certificates.T4Conductor.rankQ e k).val
  decide ((1 + (k : ℚ) - 3 * (e : ℚ) / 13) * s + (R - 1 / 2) * D ≤
      R - (e : ℚ) / 52 - fourthMargin e k A ∧
    ((k : ℚ) - 3 * (e : ℚ) / 13) * s + (R + 1 / 2) * D ≤
      R - (e : ℚ) / 52 - fourthMargin e k A + A)

def fourthCornersOK (e : ℕ) (A C : ℚ) : Bool :=
  (List.range (Row19.conductorTop e + 1)).all fun k =>
    fourthCornerOK e k A (41 / 180) 0 && fourthCornerOK e k A (41 / 180) C &&
      fourthCornerOK e k A (47 / 200) 0 && fourthCornerOK e k A (47 / 200) C

private theorem fourthCornerOK_sound {e k : ℕ} {A s D : ℚ} (h : fourthCornerOK e k A s D = true) :
    let R : ℝ := (Certificates.T4Conductor.rankQ e k).val
    (1 + (k : ℝ) - 3 * (e : ℝ) / 13) * (s : ℝ) + (R - 1 / 2) * (D : ℝ) ≤
      R - (e : ℝ) / 52 - (fourthMargin e k A : ℝ) ∧
      ((k : ℝ) - 3 * (e : ℝ) / 13) * (s : ℝ) + (R + 1 / 2) * (D : ℝ) ≤
        R - (e : ℝ) / 52 - (fourthMargin e k A : ℝ) + A := by
  simp only [fourthCornerOK, decide_eq_true_eq] at h
  have h₁ := (Rat.cast_le (K := ℝ)).mpr h.1
  have h₂ := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Both rectangle heights and both affine pieces of the zero-class bound. -/
def fourthCorners (e : ℕ) (A C : ℚ) : Bool :=
  decide (0 ≤ C ∧ C ≤ 7 / 25 ∧ (e = 8 ∨ e = 9 ∨ 13 ≤ e)) && fourthCornersOK e A C

theorem fourth_heights {e : ℕ} {A C : ℚ} (h : fourthCorners e A C = true) :
    (0 : ℝ) ≤ C ∧ (C : ℝ) ≤ 7 / 25 ∧ (e = 8 ∨ e = 9 ∨ 13 ≤ e) := by
  simp only [fourthCorners, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₀, h₁, he⟩, -⟩ := h
  have hh := (Rat.cast_le (K := ℝ)).mpr h₁
  push_cast at hh
  exact ⟨by exact_mod_cast h₀, hh, he⟩

theorem fourth_conductor_margin {e k : ℕ} {A C : ℚ} {s a D : ℝ}
    (he : 2 ≤ e) (hk : k ≤ Row19.conductorTop e) (hcheck : fourthCorners e A C = true)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : (A : ℝ) ≤ a)
    (hD : 0 ≤ D) (hD' : D ≤ (C : ℝ)) :
    max (s - D / 2) (D / 2 - a) + (k : ℝ) * s - (1 - D) * Row19.conductorRank e k ≤
      (e : ℝ) * bound s - fourthMargin e k A := by
  unfold fourthCorners at hcheck
  simp only [Bool.and_eq_true] at hcheck
  have hcheck := hcheck.2
  unfold fourthCornersOK at hcheck
  have h := List.all_eq_true.mp hcheck k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₀₀, h₀₁⟩, h₁₀⟩, h₁₁⟩ := h
  have h00 := fourthCornerOK_sound h₀₀
  have h01 := fourthCornerOK_sound h₀₁
  have h10 := fourthCornerOK_sound h₁₀
  have h11 := fourthCornerOK_sound h₁₁
  dsimp only at h00 h01 h10 h11
  have h00' : ((41 / 180 : ℚ) : ℝ) = 41 / 180 := by norm_num
  have h11' : ((47 / 200 : ℚ) : ℝ) = 47 / 200 := by norm_num
  rw [h00', Rat.cast_zero] at h00
  rw [h00'] at h01
  rw [h11', Rat.cast_zero] at h10
  rw [h11'] at h11
  have h₁ := Row19.le_of_corners hs hs' hD hD' h00.1 h01.1 h10.1 h11.1
  have h₂ := Row19.le_of_corners hs hs' hD hD' h00.2 h01.2 h10.2 h11.2
  have hR : Row19.conductorRank e k = ((Certificates.T4Conductor.rankQ e k).val : ℝ) := by
    rw [Row19.conductorRank, Certificates.T4Conductor.rankQ_val e k he]
    split_ifs <;> simp [primeConductorRankBound]
  rw [hR, bound]
  rcases max_cases (s - D / 2) (D / 2 - a) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> nlinarith only [h₁, h₂, ha]

/-- The nonliteral heights used before the lower wedge. -/
def fourthGuardTable : List (ℕ × ℚ × ℚ) :=
  [(8, 0, 7 / 25), (9, 0, 7 / 25), (13, 0, 1 / 4),
    (19, 0, 1 / 5), (23, 0, 1 / 5), (31, 0, 1 / 5),
    (17, 1 / 200, 1 / 4), (19, 1 / 200, 73 / 300), (23, 1 / 200, 73 / 300),
    (29, 1 / 200, 7 / 30), (31, 1 / 200, 7 / 30),
    (43, 1 / 200, 11 / 50), (47, 1 / 200, 11 / 50)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem fourth_guard_corners {e : ℕ} {A C : ℚ} (h : (e, A, C) ∈ fourthGuardTable) :
    fourthCorners e A C = true := by
  have hc : fourthGuardTable.all (fun t => fourthCorners t.1 t.2.1 t.2.2) = true := by
    decide +kernel
  exact List.all_eq_true.mp hc (e, A, C) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem fourth_global_corners {e : ℕ} (he : e ∈ envelopeOrders) :
    fourthCorners e (1 / 40) (lowerWedgeGlobalFloor e) = true := by
  simp only [envelopeOrders, Finset.mem_union, Certificates.T4PrimeRanks.primes,
    Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

/-- Rank equality forces a label of cost at most the first triangular rank. -/
def FourthRankEquality : Prop :=
  ∀ {p k : ℕ}, 0 < k → 2 * k < p - 1 → ∀ v : Fin k → ℝ,
    (∀ m : ℕ, 1 ≤ m → ∀ j : Fin m → Fin k,
      p - 1 ≤ ∑ i, ((j i).val + 1) → 1 ≤ ∑ i, v (j i)) →
    (∑ i, v i ≤ (primeConductorRankBound p k : ℝ)) → ∃ i, ((p : ℝ) - 1) * v i ≤ 1

set_option maxHeartbeats 800000 in
/-- A conductor at a checked height would force a rank tie. At height
zero the zero label is full. At a positive height the first rank
contradicts the strict receiver bound. -/
theorem fourth_no_conductor (D : FourthThirteenData U S P a s)
    (hrank : FourthRankEquality) {e : ℕ} {A C : ℚ} (he : ConductorOrder e)
    (ha : (A : ℝ) ≤ a) (hcheck : fourthCorners e A C = true)
    (htail : LabelTail U S e 0 (C : ℝ)) : False := by
  classical
  obtain ⟨hC, hC', he'⟩ := fourth_heights hcheck
  have he₂ : 2 ≤ e := by omega
  have hs : 0 ≤ s := by linarith [D.hl]
  have has : a ≤ s := by linarith [D.hl, D.hu]
  have h420 := D.hS.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1
  have htie {d : ℝ} {k : ℕ} (hd : 0 ≤ d) (hd' : d ≤ C) (hk : k ≤ conductorTop e)
      (hm : e * P s ≤ max (s - d / 2) (d / 2 - a) + k * s - (1 - d) * conductorRank e k) :
      (13 ≤ e ∧ 0 < k ∧ 2 * k < e - 1 ∧ (e = 13 ∨ 0 < A)) ∧
      e * P s = max (s - d / 2) (d / 2 - a) + k * s - (1 - d) * conductorRank e k := by
    have h := fourth_conductor_margin he₂ hk hcheck D.hl D.hr ha hd hd'
    rw [← D.hm, fourthMargin] at h
    split_ifs at h with heq
    · rw [Rat.cast_zero, sub_zero] at h
      exact ⟨heq, le_antisymm hm h⟩
    · norm_num at h
      linarith only [hm, h]
  obtain ⟨d, k, hd, hd', hk, hm⟩ := profile_le_of_conductor_least D.hP h420 he hs has hC
    (by linarith [D.hr]) htail
  obtain ⟨he₁₃, -, -, hcase⟩ := (htie hd hd' hk hm).1
  have he₀ : 0 < e := by omega
  have hp : e.Prime ∧ ∀ J ≤ e - 1, PrimeRankLower e J (primeConductorRankBound e J) :=
    (he.resolve_left (by omega)).resolve_left (by omega)
  let _ : Fact e.Prime := ⟨hp.1⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs e
  obtain ⟨K, d, hd, hd', hK, hmiss, ht⟩ :=
    Anchors.exists_lastOmittedMultiple U he₀ D.hP.le_atTop hC htail
  have hzero := zeroLabelMass_le_least he₀ D.hP.le_atTop hs hL hK hmiss D.hP.scale has
  have hd₀ : 0 < d := by
    by_contra! h
    have hfull : μ 0 = s := by
      have hu := (labelMass_le_width he₀ D.hP hs hL 0).trans
        (max_le hs (by linarith [D.ha]))
      have hl := (le_max_right 0 (s - d)).trans (labelTail_lowerWidth D.hP.le_atTop hL he₀ hd ht)
      exact le_antisymm hu (by linarith only [h, hl])
    rcases hcase with rfl | hpos
    · exact D.hmiss ⟨μ, lam, hL, hfull⟩
    · have hwidth := labelMass_le_width he₀ D.hP hs hL 0
      rw [max_eq_right (by linarith)] at hwidth
      linarith only [hwidth, ha, hfull, (show (0 : ℝ) < A by exact_mod_cast hpos)]
  have hd₁ : d < 1 := by linarith only [hd', hC']
  obtain ⟨k, hk, v, hv, hv₀, hw, hstrict, hmass⟩ :=
    fourth_prime_ranks D he₁₃ hL hb hd₀ hd₁ ht
  have hk' : k ≤ conductorTop e := by
    simpa [conductorTop, show e ≠ 8 by omega, show e ≠ 9 by omega] using hk
  have hlow := hp.2 k hk v hv hv₀ hw
  have hr : conductorRank e k = (primeConductorRankBound e k : ℝ) := by
    simp [conductorRank, show e ≠ 8 by omega, show e ≠ 9 by omega]
  rw [← hr] at hlow
  obtain ⟨hties, hsat⟩ := htie hd hd' hk' (by
    linarith only [hmass, hzero, mul_le_mul_of_nonneg_left hlow (sub_pos.mpr hd₁).le])
  obtain ⟨-, hk₀, hsmall, -⟩ := hties
  obtain ⟨i, hi⟩ := hrank hk₀ hsmall v hw (by
    rw [← hr]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hd₁)
    linarith only [hzero, hsat, hmass])
  exact (hstrict i).not_ge hi

/-- A literal tail at positive minimum scale has strict prefix cap at 7/30. -/
def FourthLiteralCap (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a : ℝ) : Prop :=
  0 < a → ∀ {e : ℕ}, e ∈ literalOrders → LabelTail U S e 0 (Anchors.literalCeiling e) →
    P (7 / 30) < 1 / 30

private theorem fourth_no_literal (D : FourthThirteenData U S P a s)
    (hlit : FourthLiteralCap U S P a) (ha : 0 < a) {e : ℕ} (he : e ∈ literalOrders)
    (ht : LabelTail U S e 0 (Anchors.literalCeiling e)) : False := by
  have h := hlit ha he ht
  have hm := D.hm
  rw [bound] at hm
  rcases le_total s (7 / 30) with hs | hs
  · linarith only [h, hm, D.hl, Shared.profile_monotone D.hP.toIsProfile hs]
  · linarith only [h, hm, D.hr, Shared.profile_sub_le D.hP.toIsProfile hs]

private theorem fourth_guard (D : FourthThirteenData U S P a s) (hrank : FourthRankEquality)
    {e : ℕ} {H : ℝ} (ht : LabelTail U S e 0 H) (A C : ℚ)
    (he : e ∈ lowGuards) (h : (e, A, C) ∈ fourthGuardTable)
    (ha : (A : ℝ) ≤ a) (hC : H ≤ C) : False :=
  fourth_no_conductor D hrank (conductorOrder_of_mem he) ha (fourth_guard_corners h)
    (labelTail_mono ht hC)

set_option maxHeartbeats 500000 in
theorem fourth_thirteen_shallow_guards (D : FourthThirteenData U S P a s)
    (hrank : FourthRankEquality) : ShallowGuards U S := by
  intro e C he ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨rfl | rfl | rfl, hC⟩ | ⟨rfl | rfl | rfl, hC⟩
  · exact fourth_guard D hrank ht 0 (7 / 25) (by decide) (by decide +kernel)
      (by simpa using D.ha) (by push_cast; linarith)
  · exact fourth_guard D hrank ht 0 (7 / 25) (by decide) (by decide +kernel)
      (by simpa using D.ha) (by push_cast; linarith)
  · exact fourth_guard D hrank ht 0 (1 / 4) (by decide) (by decide +kernel)
      (by simpa using D.ha) (by simpa using hC)
  all_goals
    exact fourth_guard D hrank ht 0 (1 / 5) (by decide) (by decide +kernel)
      (by simpa using D.ha) (by simpa using hC)

set_option maxHeartbeats 800000 in
theorem fourth_thirteen_g22_guards (D : FourthThirteenData U S P a s)
    (hrank : FourthRankEquality) (hlit : FourthLiteralCap U S P a)
    (ha : 1 / 200 ≤ a) : G22Guards U S := by
  intro e C he ht
  simp only [G22Guarded, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨he, hC⟩ | ⟨he, hC⟩ | ⟨he, hC⟩ | ⟨he, hC⟩
  · by_cases h : e = 17
    · subst e
      exact fourth_guard D hrank ht (1 / 200) (1 / 4) (by decide) (by decide +kernel)
        (by simpa using ha) (by simpa using hC)
    exact fourth_thirteen_shallow_guards D hrank e C
      (Or.inl ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; omega, hC⟩) ht
  · rcases he with rfl | rfl <;>
      exact fourth_guard D hrank ht (1 / 200) (73 / 300) (by decide) (by decide +kernel)
        (by simpa using ha) (by simpa using hC)
  · by_cases h : e = 29 ∨ e = 31
    · rcases h with rfl | rfl <;>
        exact fourth_guard D hrank ht (1 / 200) (7 / 30) (by decide) (by decide +kernel)
          (by simpa using ha) (by simpa using hC)
    have he' : e = 18 ∨ e = 25 ∨ e = 27 := by omega
    have hceil : Anchors.literalCeiling e = 7 / 30 := by
      rcases he' with rfl | rfl | rfl <;>
        norm_num [Anchors.literalCeiling, Certificates.LiteralConductor.literalCeilingQ]
    apply fourth_no_literal D hlit (by linarith) (e := e)
      (by simp only [literalOrders, Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [hceil]
    exact labelTail_mono ht hC
  · rcases he with rfl | rfl <;>
      exact fourth_guard D hrank ht (1 / 200) (11 / 50) (by decide) (by decide +kernel)
        (by simpa using ha) (by simpa using hC)

theorem fourth_thirteen_no_tail (D : FourthThirteenData U S P a s)
    (hrank : FourthRankEquality) (hlit : FourthLiteralCap U S P a)
    (ha : 1 / 40 ≤ a) {e : ℕ} (he : 0 < lowerWedgeGlobalFloor e) :
    ¬ LabelTail U S e 0 (lowerWedgeGlobalFloor e : ℝ) := by
  intro ht
  by_cases hLit : e ∈ literalOrders
  · apply fourth_no_literal D hlit (by linarith) hLit
    simpa [lowerWedgeGlobalFloor, hLit, Anchors.literalCeiling] using ht
  by_cases h13 : e = 13
  · subst e
    exact fourth_thirteen_shallow_guards D hrank 13 _
      (Or.inl ⟨by decide, by norm_num [lowerWedgeGlobalFloor, literalOrders]⟩) ht
  by_cases hEnv : e ∈ envelopeOrders
  · have horder : ConductorOrder e := by
      simp only [envelopeOrders, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hEnv
      rcases hEnv with (rfl | rfl) | hp
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      refine Or.inr (Or.inr ⟨?_, fun J hJ => primeRankLower_t4 hp hJ⟩)
      simp only [Certificates.T4PrimeRanks.primes, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact fourth_no_conductor D hrank horder (by simpa using ha) (fourth_global_corners hEnv) ht
  simp [lowerWedgeGlobalFloor, hLit, h13, hEnv] at he

end Erdos361.Reciprocal
