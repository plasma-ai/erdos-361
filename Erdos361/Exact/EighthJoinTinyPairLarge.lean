module

public import Erdos361.Exact.EighthJoinData
public import Erdos361.Certificates.Row4Ranks.Classes
import Erdos361.Exact.EighthJoinTinyPairBounded
import Erdos361.Certificates.Row4Ranks.BoundedTable
import Erdos361.Certificates.Row4Ranks.LargeCover
import Erdos361.UpperBound.General.RankIntegralEnvelope
import Erdos361.UpperBound.General.RankBreakpoints
import Erdos361.UpperBound.General.RankProfilePacking
import all Erdos361.UpperBound.General.OriginalRankReceiver
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strictness of the integral rank bound

Use the actual quotient of the integer pair rank minus one by
the order. It is strictly below five ninths, and the coefficient
of that parameter is positive.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace Erdos361.Reciprocal

/-- The integral estimate is strict whenever a paired rank has
positive width. -/
private theorem eighth_join_rank_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo s C B : ℝ} {D e E₀ M K : ℕ} {b : ZMod e}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (ha : lo ≤ a) (hbase : lo ≤ (1 - C) / 2) (hcutoff : (1 - C) / 2 < s)
    (hC : 0 ≤ C) (hCs : C < 1 - s) (hE₀ : 0 < E₀) (hE : E₀ ≤ e) (hM : E₀ ≤ M) (heOdd : Odd e)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hD : ∀ᶠ n : ℕ in U, D ∣ n) (h105 : 105 ∣ D)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C)
    (hIntegral : ∀ z ∈ Icc (0 : ℝ) (5 / 18), (s - lo) / E₀ +
      (∫ t in 0..z, (s - classRankStep D E₀ M K lo (1 - C) t)) +
      (5 / 9 - 2 * z) * (s - (1 - C) / 2) ≤ B) : P s < B := by
  have he : 0 < e := hE₀.trans_le hE
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨ν, μ, lam, r, hν, hL, hpos, hinj, hexhaust, hsort⟩ :=
    exists_sorted_halfSupportRanks hP hs hs₁ hb T hT hCs htail
  obtain ⟨n, hn, hnD⟩ := (hb.and hD).exists
  have hn105 := h105.trans hnD
  let Q := (5 * e + 8) / 9
  let G := classRankStep D E₀ M K lo (1 - C)
  have hQ : ν + 1 ≤ Q := by dsimp [Q]; omega
  let β := ((Q : ℝ) - 1) / e
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hβ : (Q : ℝ) - 1 ≤ β * e := (div_le_iff₀ he').mp le_rfl
  have hβ' : β < 5 / 9 := by
    apply (div_lt_iff₀ he').mpr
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
  have hmass := profileLabelMass_le_packing hP hL hs ha (hbase.trans hcutoff.le) r hpos hinj hexhaust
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
    (classRankStep_monotone D E₀ M K lo (1 - C)) hE₀ hE hQ hβ hbase hcutoff.le hpacked'
  apply hle.trans_lt
  refine lt_of_lt_of_le ?_ (hIntegral _ ⟨hz₀, by linarith only [hz₁, hβ']⟩)
  exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right hβ' _)
    (sub_pos.mpr hcutoff)) _

open Certificates Certificates.Row4Ranks

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem eighth_join_rank_class {lo C : NQ} (hm : (lo, C) ∈ rankClasses) :
    (lo.val : ℝ) < 1 / 20 ∧ (2 : ℝ) / 5 ≤ C.val ∧ (C.val : ℝ) ≤ 37 / 80 := by
  simp only [rankClasses, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals norm_num [NQ.val, NQ.den]

/-- A tail strictly lower than the certified height rules out all
orders from seventeen on, including the unbounded orders. -/
theorem eighth_join_rank_false {lo C : NQ} {e : ℕ} {b : ZMod e}
    {T : Finset (ZMod e)} {θ : ℕ → ℝ} {H : ℝ}
    (D : EighthJoinData U S P a) (hm : (lo, C) ∈ rankClasses) (ha : lo.val ≤ a)
    (he : 17 ≤ e) (hmiss : ¬ e ∣ 4620) (hodd : Odd e)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hθ : Tendsto (fun n => θ n / n) U (𝓝 0)) (hH : H < C.val)
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ T → H * n + θ n ≤ z → z ∈ S n) : False := by
  obtain ⟨hl, hc, hc'⟩ := eighth_join_rank_class hm
  have hlo : (0 : ℝ) ≤ lo.val := by exact_mod_cast lo.val_nonneg
  have h4620 := D.hS.mono fun _ hn => hn.1
  have hTail {d : ℝ} (hd : H ≤ d) (c : ZMod e) (h : c ∈ T) : LabelTail U S e c d := by
    apply labelTail_of_error D.hP.le_atTop hθ
    filter_upwards [htail] with n hn z hz hz'
    exact hn z (by simpa only [hz] using h)
      ((add_le_add (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)) le_rfl).trans hz'.le)
  by_cases he₁ : e ≤ 999
  · have hmOrder : e ∈ boundedIndices.map Row6PairCap.Index.e :=
      boundedIndices_orders ▸ mem_indexRange he he₁ hodd hmiss
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmOrder
    have hCells := List.all_eq_true.mp boundedIndices_ok i hi
    obtain ⟨hq, hrep, hpair, hnum⟩ :=
      indexOK_sound (List.all_eq_true.mp hCells (lo, C) hm) (by omega : 0 < i.e)
    let H' := max 0 H
    have hlt : H' < C.val := max_lt (by linarith) hH
    let F (ν : ℕ) := boundedRankReceiverEnvelope (23 / 60) lo.val H' i.e ν i.q0 i.arity
    obtain ⟨ν, hν, hmax⟩ := Finset.exists_max_image (Finset.Iic ((i.e - 1) / 2)) F
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
    have hstrict : F ν < P (23 / 60) := by
      rw [D.hm]
      exact eighth_join_rank_strict he hmiss hodd hlo hl hc hc' hlt hq hrep hnum ν
        (Finset.mem_Iic.mp hν)
    exact hstrict.not_ge (profile_le_of_halfSupport_boundedRankCaps D.hP (by norm_num)
      (by norm_num) ha (by linarith) (le_max_left _ _) (by linarith : H' < 1 - 23 / 60)
      hb h4620 T hT₀ hT (hTail (le_max_right _ _)) i.arity hq hrep hpair
      (fun j hj => hmax j (Finset.mem_Iic.mpr hj)))
  · have he₀ : 1001 ≤ e := by obtain ⟨k, hk⟩ := hodd; omega
    apply D.hm.not_lt
    exact eighth_join_rank_large (C := C.val) (D := 1155) (E₀ := 1001) (M := 1001) (K := 40)
      D.hP (by norm_num) (by norm_num) ha (by linarith) (by linarith) (by linarith)
      (by linarith) (by decide) he₀ le_rfl hodd hb
      (h4620.mono fun _ hn => (by decide : 1155 ∣ 4620).trans hn) (by decide)
      T hT₀ hT (hTail hH.le) (fun z hz => largeEnvelope hm hz.1 hz.2)

end Erdos361.Reciprocal
