module

public import Erdos361.UpperBound.General.RankChoices
public import Erdos361.UpperBound.General.RankIntegralEnvelope
public import Erdos361.UpperBound.General.RankBreakpoints
public import Erdos361.UpperBound.General.RankProfilePacking
import Erdos361.UpperBound.General.SaturatedPair
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rank receiver bounds for a saturated half support -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Erdos361

/-- Sort the positive nonzero labels by their least scales. The reflected half support
and the zero label account for all labels outside the upper bound on the rank count. -/
private theorem exists_sorted_halfSupportRanks {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {e : ℕ} [NeZero e] {b : ZMod e}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (T : Finset (ZMod e)) (hT : 2 * T.card + 1 = e) (hCs : C < 1 - s)
    (htail : ∀ c ∈ T, LabelTail U S e c C) :
    ∃ (ν : ℕ) (μ lam : ZMod e → ℝ) (r : ℕ → ZMod e),
      ν ≤ (e - 1) / 2 ∧ LabelProfile U S s e μ lam ∧
      (∀ j ∈ Finset.Icc 1 ν, r j ≠ 0 ∧ 0 < μ (r j)) ∧
      Set.InjOn r (Finset.Icc 1 ν) ∧
      (∀ q, q ≠ 0 → 0 < μ q → ∃ j ∈ Finset.Icc 1 ν, r j = q) ∧
      (∀ j ∈ Finset.Icc 1 ν, ∀ j' ∈ Finset.Icc 1 ν, j ≤ j' → lam (r j) ≤ lam (r j')) := by
  classical
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  let Q := Finset.univ.filter (fun q : ZMod e => q ≠ 0 ∧ 0 < μ q)
  have hbT : b ∉ T := by
    intro h
    linarith [one_le_of_labelTail_target hP hb (htail b h)]
  let reflect : ZMod e ↪ ZMod e := ⟨(b - ·), fun x y h => by simpa using congrArg (b - ·) h⟩
  let blocked := T.map reflect
  have hzero : 0 ∉ blocked := by
    intro h
    obtain ⟨c, hc, hcz⟩ := Finset.mem_map.mp h
    have hbc : b - c = 0 := hcz
    exact hbT ((sub_eq_zero.mp hbc).symm ▸ hc)
  have hdisj : Disjoint (insert 0 blocked) Q := Finset.disjoint_left.mpr fun q hq hp => by
    have hp' := (Finset.mem_filter.mp hp).2
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp'.1 rfl
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hq
    exact hp'.2.ne' (labelMass_zero_of_complementTail hP hs hs₁ hCs hb hL (htail c hc))
  have hν : Q.card ≤ (e - 1) / 2 := by
    have h := Finset.card_le_univ (insert 0 blocked ∪ Q)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hzero, ZMod.card] at h
    simp only [blocked, Finset.card_map] at h
    omega
  let E := (Q.equivFinOfCardEq rfl).symm
  let raw (i : Fin Q.card) := lam (E i).1
  let σ := Tuple.sort raw
  let r (j : ℕ) : ZMod e := if h : j - 1 < Q.card then (E (σ ⟨j - 1, h⟩)).1 else 0
  have hvalid {j : ℕ} (hj : j ∈ Finset.Icc 1 Q.card) : j - 1 < Q.card := by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    omega
  have hindex {j : ℕ} (hj : j ∈ Finset.Icc 1 Q.card) :
      r j = (E (σ ⟨j - 1, hvalid hj⟩)).1 := dite_eq_left (hvalid hj)
  refine ⟨Q.card, μ, lam, r, hν, hL, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hindex hj]
    exact (Finset.mem_filter.mp (E (σ ⟨j - 1, hvalid hj⟩)).2).2
  · intro i hi j hj hij
    rw [hindex hi, hindex hj] at hij
    have h : i - 1 = j - 1 := congrArg Fin.val (σ.injective (E.injective (Subtype.ext hij)))
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    omega
  · intro q hq hp
    have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hp⟩
    let i := σ.symm (E.symm ⟨q, hqQ⟩)
    have hi : i.val + 1 ∈ Finset.Icc 1 Q.card :=
      Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩
    refine ⟨i.val + 1, hi, ?_⟩
    have hi' : (⟨i.val + 1 - 1, hvalid hi⟩ : Fin Q.card) = i := by
      apply Fin.ext
      change i.val + 1 - 1 = i.val
      omega
    rw [hindex hi, hi']
    simp [i]
  · intro i hi j hj hij
    rw [hindex hi, hindex hj]
    exact Tuple.monotone_sort raw (Nat.sub_le_sub_right hij 1)

/-- An actual nonzero target residue tests exactly the divisors that miss that target. -/
private theorem targetCast_ne_zero_iff_not_dvd {e d n : ℕ} {b : ZMod e}
    (hb : (n : ZMod e) = b) (hde : d ∣ e) : (b.cast : ZMod d) ≠ 0 ↔ ¬ d ∣ n := by
  rw [← hb, ZMod.cast_natCast hde]
  exact not_congr (ZMod.natCast_eq_zero_iff n d)

/-- The bounded-order expression for the selected repeat arities and pair rank. -/
noncomputable def boundedRankReceiverEnvelope (s lo C : ℝ) (e ν Q : ℕ)
    (arity : ℕ → ℕ) : ℝ :=
  (s - lo + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q),
    (s - max lo ((1 - C) / (arity j : ℝ)))) +
      ((ν - unpairedRankCount ν Q : ℕ) : ℝ) * (s - max lo ((1 - C) / 2))) / e

/-- **Bounded-order receiver estimate.** The actual label ranks inherit the certified repeat and
pair tests for an arithmetic class. A finite upper bound on the receiver envelope therefore
bounds the profile at the cutoff. -/
theorem profile_le_of_halfSupport_boundedRankCaps {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo s C B : ℝ} {e D Q : ℕ} {b : ZMod e}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (ha : lo ≤ a) (hlo : lo ≤ s) (hC : 0 ≤ C) (hCs : C < 1 - s)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hD : ∀ᶠ n : ℕ in U, D ∣ n)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C)
    (arity : ℕ → ℕ) (hQ : (e - 1) / 2 + 1 ≤ Q)
    (hrepeat : ∀ j ∈ Finset.Icc 1 ((e - 1) / 2), 0 < arity j → ClassRepeatRankOK D e j (arity j))
    (hpair : ClassPairedRanksOK D e ((e - 1) / 2) Q)
    (hNumeric : ∀ ν ≤ (e - 1) / 2, boundedRankReceiverEnvelope s lo C e ν Q arity ≤ B) :
    P s ≤ B := by
  have he : 0 < e := by omega
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨ν, μ, lam, r, hν, hL, hpos, hinj, hexhaust, hsort⟩ :=
    exists_sorted_halfSupportRanks hP hs hs₁ hb T hT hCs htail
  obtain ⟨n, hn, hnD⟩ := (hb.and hD).exists
  have htest {d : ℕ} (hd : 1 < d) (hde : d ∣ e) (hdb : (b.cast : ZMod d) ≠ 0) :
      d ∈ classRankTestDivisors D e := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd, Nat.le_of_dvd he hde⟩, hde, ?_⟩
    exact fun hdD => (targetCast_ne_zero_iff_not_dvd hn hde).mp hdb (hdD.trans hnD)
  have hsub {j : ℕ} (hj : j ∈ Finset.Icc 1 ν) : j ∈ Finset.Icc 1 ((e - 1) / 2) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hν⟩
  have hmass := profileLabelMass_le_rankEnvelope hP hL hs ha hlo hb T hT₀ hT hC htail r hpos hinj hexhaust
    hsort (by omega : ν + 1 ≤ Q) arity
    (fun j hj harity d hd hde hdb => hrepeat j (hsub (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (min_le_left _ _)⟩)) harity d (htest hd hde hdb))
    (fun i hi j hj hsum d hd hde hdb => hpair i (hsub hi) j (hsub hj) hsum d (htest hd hde hdb))
  exact ((le_div_iff₀ (Nat.cast_pos.mpr he)).mpr (by simpa only [mul_comm] using hmass)).trans
    (hNumeric ν hν)

/-- **Large-order receiver estimate.** On multiples of a fixed multiple of 105, a real bound on
the class-specific step integral controls the receiver envelope at all sufficiently large odd
orders. -/
theorem profile_le_of_halfSupport_largeRankCap_of_dvd {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo s C B : ℝ} {D e E₀ M K : ℕ} {b : ZMod e}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (ha : lo ≤ a) (hbase : lo ≤ (1 - C) / 2) (hcutoff : (1 - C) / 2 ≤ s)
    (hC : 0 ≤ C) (hCs : C < 1 - s) (hE₀ : 0 < E₀) (hE : E₀ ≤ e) (hM : E₀ ≤ M) (heOdd : Odd e)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hD : ∀ᶠ n : ℕ in U, D ∣ n) (h105 : 105 ∣ D)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C)
    (hIntegral : ∀ z ∈ Icc (0 : ℝ) (5 / 18), (s - lo) / E₀ +
      (∫ t in 0..z, (s - classRankStep D E₀ M K lo (1 - C) t)) +
      (5 / 9 - 2 * z) * (s - (1 - C) / 2) ≤ B) : P s ≤ B := by
  have he : 0 < e := hE₀.trans_le hE
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨ν, μ, lam, r, hν, hL, hpos, hinj, hexhaust, hsort⟩ :=
    exists_sorted_halfSupportRanks hP hs hs₁ hb T hT hCs htail
  obtain ⟨n, hn, hnD⟩ := (hb.and hD).exists
  have hn105 := h105.trans hnD
  let Q := (5 * e + 8) / 9
  let G := classRankStep D E₀ M K lo (1 - C)
  have hQ : ν + 1 ≤ Q := by dsimp [Q]; omega
  have hβ : (Q : ℝ) - 1 ≤ (5 / 9 : ℝ) * e := by
    have h := Nat.div_mul_le_self (5 * e + 8) 9
    have hcast : (Q : ℝ) * 9 ≤ 5 * e + 8 := by exact_mod_cast h
    linarith
  have hscale {j : ℕ} (hj : j ∈ Finset.Icc 1 ν) : lo ≤ lam (r j) :=
    ha.trans (labelPacking he hP hs hL (hpos j hj).2).2
  have hword {k : ℕ} (j : Fin k → ℕ) (hj : ∀ i, j i ∈ Finset.Icc 1 ν)
      (hrank : ∀ d : ℕ, 1 < d → d ∣ e → (b.cast : ZMod d) ≠ 0 →
        halfSupportRank e d ≤ ∑ i, j i * d / e) : 1 - C ≤ ∑ i, lam (r (j i)) :=
    one_sub_tail_le_rankLabelScales hP hL hs hb T hT₀ hT hC htail r hpos hinj hsort j hj hrank
  have hstep (j : ℕ) (hj : j ∈ Finset.Icc 1 (unpairedRankCount ν Q)) :
      G ((j : ℝ) / e) ≤ lam (r j) := by
    have hj' : j ∈ Finset.Icc 1 ν := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (min_le_left _ _)⟩
    apply classRankStep_le_of_repeatCosts hnD hE₀ hM hE heOdd (hscale hj')
    intro k _ hrepeat
    have hw := hword (fun _ : Fin k => j) (fun _ => hj') fun d hd hde hdb => by
      simpa using hrepeat d hd hde ((targetCast_ne_zero_iff_not_dvd hn hde).mp hdb)
    simpa [nsmul_eq_mul, mul_comm] using hw
  have hpair (i : ℕ) (hi : i ∈ Finset.Icc 1 ν) (j : ℕ) (hj : j ∈ Finset.Icc 1 ν)
      (hij : i + j = Q) : 1 - C ≤ lam (r i) + lam (r j) := by
    have hslots : ∀ t : Fin 2, ![i, j] t ∈ Finset.Icc 1 ν := by intro t; fin_cases t <;> assumption
    have hw := hword ![i, j] hslots fun d hd hde hdb => by
      simpa [Fin.sum_univ_two] using halfSupportRank_le_pair_of_105_dvd he heOdd hn105 hd hde
        ((targetCast_ne_zero_iff_not_dvd hn hde).mp hdb) hij
    simpa [Fin.sum_univ_two] using hw
  have hmass := profileLabelMass_le_packing hP hL hs ha (hbase.trans hcutoff) r hpos hinj hexhaust
  have hpacked := labelMass_le_rankEnvelope (fun j => lam (r j)) (fun j => G ((j : ℝ) / e))
    hQ (fun _ => hscale) hstep hpair hmass
  rw [max_eq_right hbase] at hpacked
  have hpacked' : (e : ℝ) * P s ≤ s - lo +
      (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q), (s - G ((j : ℝ) / e))) +
        ((ν - unpairedRankCount ν Q : ℕ) : ℝ) * (s - (1 - C) / 2) := by
    have hsum : (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q), (s - max lo (G ((j : ℝ) / e)))) ≤
        ∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q), (s - G ((j : ℝ) / e)) :=
      Finset.sum_le_sum fun j _ => sub_le_sub_left (le_max_right _ _) s
    exact hpacked.trans (add_le_add (add_le_add le_rfl hsum) le_rfl)
  obtain ⟨hz₀, hz₁, hle⟩ := labelMass_le_stepIntegralEnvelope G
    (classRankStep_monotone D E₀ M K lo (1 - C)) hE₀ hE hQ hβ hbase hcutoff hpacked'
  exact hle.trans (hIntegral _ ⟨hz₀, hz₁.trans_eq (by norm_num : (5 / 9 : ℝ) / 2 = 5 / 18)⟩)

/-- The large-order receiver envelope for multiples of 105. -/
theorem profile_le_of_halfSupport_largeRankCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo s C B : ℝ} {e E₀ M K : ℕ} {b : ZMod e}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (ha : lo ≤ a) (hbase : lo ≤ (1 - C) / 2) (hcutoff : (1 - C) / 2 ≤ s)
    (hC : 0 ≤ C) (hCs : C < 1 - s) (hE₀ : 0 < E₀) (hE : E₀ ≤ e) (hM : E₀ ≤ M) (heOdd : Odd e)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (h105 : ∀ᶠ n : ℕ in U, 105 ∣ n)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C)
    (hIntegral : ∀ z ∈ Icc (0 : ℝ) (5 / 18), (s - lo) / E₀ +
      (∫ t in 0..z, (s - classRankStep 105 E₀ M K lo (1 - C) t)) +
      (5 / 9 - 2 * z) * (s - (1 - C) / 2) ≤ B) : P s ≤ B :=
  profile_le_of_halfSupport_largeRankCap_of_dvd hP hs hs₁ ha hbase hcutoff hC hCs hE₀ hE hM heOdd
    hb h105 (dvd_refl 105) T hT₀ hT htail hIntegral

end Erdos361
