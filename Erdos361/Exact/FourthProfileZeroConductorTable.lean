module

public import Erdos361.Certificates.SmallScale.Rows
public import Erdos361.UpperBound.General.Labels
import Erdos361.Exact.FourthProfileZeroConductorRanksList
import Erdos361.UpperBound.Rows.Row0.PrimeConductor
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strictness at the prime conductor entries of the fourth join -/

@[expose] public section

open Filter
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

open Certificates.SmallScale

/-- At the listed prime conductor, the two adjacent differences at
the maximizing rank have opposite strict signs. -/
structure FourthZeroPrime (p : ℕ) (C : ℝ) : Prop where
  prime : p.Prime
  lower : 17 ≤ p
  pos : 0 < C
  upper : C < 7 / 30
  peak : ∃ j : ℕ, 4 * (j + 1) < 2 * (p - 1) ∧
    2 * (j : ℝ) * ((1 - C) / (2 * ((p - 1 : ℕ) : ℝ))) < 7 / 30 ∧
    7 / 30 < 2 * ((j : ℝ) + 1) * ((1 - C) / (2 * ((p - 1 : ℕ) : ℝ))) ∧
    ((j : ℝ) + 1) * (7 / 30) - C / 2 - ((1 - C) / (2 * ((p - 1 : ℕ) : ℝ))) * j * (j + 1) =
      (p : ℝ) / 30

set_option maxHeartbeats 1000000 in
theorem fourth_zero_conductor_table {p : ℕ} {c : ℚ} (hc : conductor p = some c) :
    (p = 8 ∨ p = 9) ∨ (p = 16 ∨ p = 18 ∨ p = 24 ∨ p = 25 ∨ p = 27) ∨
    FourthZeroPrime p c := by
  obtain ⟨l, r, h, -⟩ := (List.lookup_eq_some_iff (l := conductorTable)).mp hc
  have hmem : (p, c) ∈ conductorTable := by rw [h]; simp
  simp only [conductorTable, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  all_goals refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨13, by norm_num⟩

/-- The integer maximum is unique. -/
private theorem fourth_zero_peak {p J : ℕ} {C : ℝ} (h : FourthZeroPrime p C)
    (hmax : (p : ℝ) / 30 ≤ ((J : ℝ) + 1) * (7 / 30) - C / 2 -
      (1 - C) * ((J : ℝ) * (J + 1) / (2 * ((p - 1 : ℕ) : ℝ)))) :
    4 * (J + 1) < 2 * (p - 1) ∧
    ((J : ℝ) + 1) * (7 / 30) - C / 2 - (1 - C) * ((J : ℝ) * (J + 1) /
      (2 * ((p - 1 : ℕ) : ℝ))) = (p : ℝ) / 30 := by
  obtain ⟨j, hj, hl, hu, heq⟩ := h.peak
  let k := (1 - C) / (2 * ((p - 1 : ℕ) : ℝ))
  have hk : 0 ≤ k := div_nonneg (by linarith [h.upper]) (by positivity)
  have hdiff : 0 ≤ ((J : ℝ) - j) * (7 / 30 - ((J : ℝ) + j + 1) * k) := by
    dsimp [k]
    simp only [div_eq_mul_inv] at heq hmax ⊢
    linarith only [heq, hmax]
  have hJ : J = j := by
    rcases lt_trichotomy J j with hJ | hJ | hJ
    · have hlt : (J : ℝ) + 1 ≤ j := by exact_mod_cast (show J + 1 ≤ j by omega)
      have hb := mul_le_mul_of_nonneg_right (show (J : ℝ) + j + 1 ≤ 2 * j by linarith) hk
      exact False.elim ((not_lt_of_ge hdiff)
        (mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr (hb.trans_lt hl))))
    · exact hJ
    · have hlt : (j : ℝ) + 1 ≤ J := by exact_mod_cast (show j + 1 ≤ J by omega)
      have hb := mul_le_mul_of_nonneg_right (show 2 * ((j : ℝ) + 1) ≤ J + j + 1 by linarith) hk
      exact False.elim ((not_lt_of_ge hdiff)
        (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr (hu.trans_le hb))))
  subst J
  refine ⟨hj, ?_⟩
  simp only [div_eq_mul_inv] at heq ⊢
  linarith only [heq]

/-- At zero onset even the continuous maximum is strict. -/
private theorem fourth_zero_start {p : ℕ} (hp : 17 ≤ p) (x : ℝ) :
    (x + 1) * (7 / 30) - x * (x + 1) / (2 * ((p - 1 : ℕ) : ℝ)) < (p : ℝ) / 30 := by
  set N : ℝ := ((p - 1 : ℕ) : ℝ)
  have hN : 16 ≤ N := by
    dsimp [N]
    exact_mod_cast (show 16 ≤ p - 1 by omega)
  have heq : (p : ℝ) = N + 1 := by
    dsimp [N]
    exact_mod_cast (show p = p - 1 + 1 by omega)
  rw [heq, sub_lt_comm, lt_div_iff₀ (by linarith)]
  nlinarith only [sq_nonneg (30 * x + 15 - 7 * N), sq_nonneg (N - 16), hN]

private theorem fourth_zero_prime_check {p J : ℕ} {C D v x : ℝ} (h : FourthZeroPrime p C)
    (hD : 0 ≤ D) (hDC : D ≤ C) (hx : x ≤ 7 / 30 - D / 2)
    (hm : (p : ℝ) / 30 ≤ x + J * (7 / 30) - (1 - D) * v)
    (hbound : (J : ℝ) * (J + 1) / (2 * ((p - 1 : ℕ) : ℝ)) ≤ v) :
    0 < D ∧ x = 7 / 30 - D / 2 ∧ 4 * (J + 1) < 2 * (p - 1) ∧
      v = (J : ℝ) * (J + 1) / (2 * ((p - 1 : ℕ) : ℝ)) := by
  let L := (J : ℝ) * (J + 1) / (2 * ((p - 1 : ℕ) : ℝ))
  have h1 : 0 < 1 - D := by linarith [h.upper]
  have hslack := mul_le_mul_of_nonneg_left hbound h1.le
  have hstart := fourth_zero_start h.lower J
  have hweak : (p : ℝ) / 30 ≤ ((J : ℝ) + 1) * (7 / 30) - D / 2 - (1 - D) * L := by
    linarith only [hm, hx, hslack]
  have hL : 1 / 2 < L := by
    by_contra! hbad
    have hm' := mul_nonpos_of_nonneg_of_nonpos hD (sub_nonpos.mpr hbad)
    linarith only [hweak, hm', hstart]
  have hgap := mul_nonneg (sub_nonneg.mpr hDC) (sub_nonneg.mpr hL.le)
  obtain ⟨hJ, hpeak⟩ := fourth_zero_peak (J := J) h (by linarith only [hgap, hweak])
  have hCD : D = C := by
    by_contra hne
    have ht := mul_pos (sub_pos.mpr (hDC.lt_of_ne hne)) (sub_pos.mpr hL)
    linarith only [hpeak, ht, hweak]
  subst C
  refine ⟨h.pos, by linarith only [hpeak, hx, hm, hslack], hJ, le_antisymm ?_ hbound⟩
  apply le_of_mul_le_mul_left _ h1
  linarith only [hpeak, hm, hx]

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A list of ranks reaching the group order minus one supplies an
actual target word, with each slot either zero or among the first
labels in the corresponding rank. -/
private theorem fourth_zero_rank_word {p J m : ℕ} [Fact p.Prime] {b : ZMod p}
    {r : Fin J → ZMod p} (hinj : Function.Injective r) (hr : ∀ t, r t ≠ 0)
    (hm : 1 ≤ m) (j : Fin m → Fin J) (hj : p - 1 ≤ ∑ i, ((j i).val + 1)) :
    ∃ w : Fin m → ZMod p, (∑ i, w i) = b ∧ ∀ i, w i = 0 ∨ ∃ t ≤ j i, r t = w i := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let A (i : Fin m) := insert 0 ((Finset.Iic (j i)).image r)
  have hzero (i : Fin m) : (0 : ZMod p) ∈ A i := Finset.mem_insert_self _ _
  have hcard (i : Fin m) : (j i).val + 1 + 1 ≤ (A i).card := by
    have hno : 0 ∉ (Finset.Iic (j i)).image r := by
      intro hi
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
      exact hr t ht
    change _ ≤ (insert 0 ((Finset.Iic (j i)).image r)).card
    rw [Finset.card_insert_of_notMem hno, Finset.card_image_of_injective _ hinj, Fin.card_Iic]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcard i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum hj
  have hgrowth := Shared.cauchyDavenportMulti p m A hm (fun i => ⟨0, hzero i⟩)
  have hsize : p ≤ (sumFinset A).card := by
    rw [min_eq_left (by omega)] at hgrowth
    exact hgrowth
  have hall : sumFinset A = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card p]
    exact le_antisymm (by simpa only [ZMod.card p] using Finset.card_le_univ (sumFinset A)) hsize
  have hb : b ∈ sumFinset A := by rw [hall]; exact Finset.mem_univ b
  obtain ⟨w, hw, hws⟩ := (mem_sumFinset_iff A b).mp hb
  refine ⟨w, hws, ?_⟩
  intro i
  simpa only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_Iic] using hw i

set_option maxHeartbeats 800000 in
/-- The sorted vacancies have a tight rank list of length at least
five. The corresponding target word cannot contain zero, so the
zero-label deficit row makes its total vacancy strictly larger. -/
theorem fourth_profile_zero_conductor_prime
    (hP : StandingProfile U S P a)
    (hm : P (7 / 30) = 1 / 30) {p : ℕ} {C : ℝ} (h : FourthZeroPrime p C)
    (ht : LabelTail U S p 0 C) : False := by
  classical
  let _ : Fact p.Prime := ⟨h.prime⟩
  have hp := h.prime.pos
  let _ : NeZero p := ⟨hp.ne'⟩
  let s : ℝ := 7 / 30
  have hs : 0 ≤ s := by norm_num [s]
  have hC : C < s := h.upper
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs p
  obtain ⟨D, hD, hDC, htail, hzero⟩ := Row0.exists_zeroOnset hP hL hp h.pos.le
    (by linarith only [hs, hC]) ht
  have hhalf : C / 2 ≤ s - D / 2 := by
    calc
      C / 2 = C - C / 2 := by ring
      _ ≤ s - D / 2 := sub_le_sub hC.le (div_le_div_of_nonneg_right hDC (by norm_num))
  have hx : μ 0 ≤ s - D / 2 := hzero.trans (max_le le_rfl hhalf)
  have hD₁ : D < 1 := by linarith only [h.upper, hDC]
  let T := 1 - D
  have hT : 0 < T := sub_pos.mpr hD₁
  -- A vacancy pays for the least scale of its label.
  let δ := Row0.onsetCost D μ (fun r => s - μ r)
  have hδ₀ : δ 0 = 0 := by simp [δ, Row0.onsetCost]
  obtain ⟨hc, hword'⟩ := Row0.onset_wordCost hP hL hp hs hb hD hD₁ htail
  have hcost (r : ZMod p) : Row0.onsetCost D μ lam r ≤ δ r := by
    by_cases hr : r = 0
    · simp [δ, Row0.onsetCost, hr]
    by_cases hpos : 0 < μ r
    · simp only [δ, Row0.onsetCost, hr, hpos, ↓reduceIte]
      exact div_le_div_of_nonneg_right (by linarith only [(labelPacking hp hP hs hL hpos).1]) hT.le
    · simp [δ, Row0.onsetCost, hr, hpos]
  have hword (m : ℕ) (w : Fin m → ZMod p) (hw : ∑ i, w i = b) : 1 ≤ ∑ i, δ (w i) :=
    (hword' m w hw).trans (Finset.sum_le_sum fun i _ => hcost (w i))
  let Q := Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ 0 < μ r)
  have hnot₀ : 0 ∉ Q := by simp [Q]
  have hJ : Q.card ≤ p - 1 := by
    have hsub : Q ⊆ Finset.univ.erase 0 := by
      intro r hr
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hr).2.1, Finset.mem_univ _⟩
    have h' := Finset.card_le_card hsub
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ,
      ZMod.card] using h'
  have htotal : (p : ℝ) / 30 = μ 0 + ∑ q ∈ Q, μ q := by
    calc
      _ = ∑ q, μ q := by
        rw [sum_labelMass hP.toIsProfile hL, show P s = 1 / 30 from hm]
        ring
      _ = ∑ q ∈ insert 0 Q, μ q := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro q _ hq
        have hq₀ : q ≠ 0 := fun h => hq (Finset.mem_insert.mpr (Or.inl h))
        have hqpos : ¬ 0 < μ q := fun h => hq (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀, h⟩))
        exact le_antisymm (le_of_not_gt hqpos) (labelMass_nonneg hL q)
      _ = _ := Finset.sum_insert hnot₀
  have hJ₀ : 0 < Q.card := by
    by_contra! hJ₀
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ₀), Finset.sum_empty] at htotal
    have hp' : (17 : ℝ) ≤ p := by exact_mod_cast h.lower
    dsimp [s] at hx
    linarith only [hp', htotal, hx, hD]
  let E := (Q.equivFinOfCardEq rfl).symm
  let raw (i : Fin Q.card) := δ (E i).1
  let σ := Tuple.sort raw
  let r (i : Fin Q.card) := (E (σ i)).1
  let v (i : Fin Q.card) := δ (r i)
  have hinj : Function.Injective r := Subtype.val_injective.comp (E.injective.comp σ.injective)
  have hr₀ (t : Fin Q.card) : r t ≠ 0 := (Finset.mem_filter.mp (E (σ t)).2).2.1
  have hmono : Monotone v := Tuple.monotone_sort raw
  have hchoose {m : ℕ} (hm : 1 ≤ m) (j : Fin m → Fin Q.card)
      (hj : p - 1 ≤ ∑ i, ((j i).val + 1)) :
      ∃ w : Fin m → ZMod p, (∑ i, w i) = b ∧ (∀ i, δ (w i) ≤ v (j i)) ∧
        ∀ i, w i = 0 ∨ w i ∈ Q := by
    obtain ⟨w, hws, hw⟩ := fourth_zero_rank_word (b := b) hinj hr₀ hm j hj
    refine ⟨w, hws, ?_, ?_⟩
    · intro i
      rcases hw i with hi | ⟨t, ht, hi⟩
      · rw [hi, hδ₀]
        exact (hc (r (j i))).trans (hcost _)
      · rw [← hi]
        exact hmono ht
    · intro i
      rcases hw i with hi | ⟨t, _, hi⟩
      · exact Or.inl hi
      · exact Or.inr (hi ▸ (E (σ t)).2)
  have hrank (m : ℕ) (hm : 1 ≤ m) (j : Fin m → Fin Q.card)
      (hj : p - 1 ≤ ∑ i, ((j i).val + 1)) : 1 ≤ ∑ i, v (j i) := by
    obtain ⟨w, hws, hw, -⟩ := hchoose hm j hj
    exact (hword m w hws).trans (Finset.sum_le_sum fun i _ => hw i)
  have hsumδ : ∑ q ∈ Q, δ q = ∑ i, v i := by
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp (σ.trans E) (fun q : Q => δ q.1)).symm
  have hbalance (q : ZMod p) (hq : q ∈ Q) : μ q = s - T * δ q := by
    obtain ⟨hq₀, hqpos⟩ := (Finset.mem_filter.mp hq).2
    have heq : δ q = (s - μ q) / T := by simp [δ, Row0.onsetCost, hq₀, hqpos, T]
    rw [heq, mul_div_cancel₀ _ hT.ne']
    ring
  have hmassQ : (∑ q ∈ Q, μ q) = (Q.card : ℝ) * s - T * ∑ i, v i := by
    rw [Finset.sum_congr rfl hbalance, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumδ]
    simp
  rw [hmassQ, ← add_sub_assoc] at htotal
  obtain ⟨hbound, htight⟩ := fourth_zero_conductor_fin (v := v) hJ₀ hJ hrank
  obtain ⟨hDpos, hx', hlen, heq⟩ := fourth_zero_prime_check h hD hDC hx htotal.le hbound
  obtain ⟨m, j, hj, hm₅, hjcost⟩ := htight heq hlen
  obtain ⟨w, hws, hw, hmem⟩ := hchoose (by omega) j hj
  have hpos (i : Fin Q.card) : 0 < v i := by
    have h' := hrank (p - 1) (by omega) (fun _ => i) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.le_mul_of_pos_right _ (by omega))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
    by_contra! hbad
    exact (not_lt_of_ge h') (lt_of_le_of_lt
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hbad) zero_lt_one)
  have hwQ (i : Fin m) : w i ∈ Q := by
    refine (hmem i).resolve_left fun hi => ?_
    have hlt : (∑ i, δ (w i)) < ∑ i, v (j i) := Finset.sum_lt_sum
      (fun i _ => hw i) ⟨i, Finset.mem_univ i, by rw [hi, hδ₀]; exact hpos _⟩
    exact (not_lt_of_ge (hword m w hws)) (hlt.trans_eq hjcost)
  have hsumw : (∑ i, μ (w i)) = (m : ℝ) * s - T * ∑ i, δ (w i) := by
    rw [Finset.sum_congr rfl (fun i _ => hbalance _ (hwQ i)), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp
  have hcostw : (∑ i, δ (w i)) = 1 :=
    le_antisymm ((Finset.sum_le_sum fun i _ => hw i).trans_eq hjcost) (hword m w hws)
  rw [hcostw, mul_one] at hsumw
  have hcost₀ : LabelCost U S p (b - ∑ i, w i) 0 := by
    rw [hws, sub_self]
    exact labelCost_zero p
  have hdef := labelDeficitRow Shared.sumsetGrowth hP hL hs hp hb (by omega : 1 ≤ m)
    w (fun i => (Finset.mem_filter.mp (hwQ i)).2.2) (by norm_num) hcost₀ htail
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm₅
  have hlarge : 0 ≤ (m : ℝ) * s - 1 := by dsimp [s]; linarith only [hm']
  rw [add_zero, max_eq_right hlarge, max_eq_left (sub_nonpos.mpr (hDC.trans hC.le))] at hdef
  dsimp [s, T] at hsumw hdef
  linarith only [hsumw, hdef, hDpos, hx']

end Erdos361.Reciprocal
