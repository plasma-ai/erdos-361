module

public import Erdos361.Exact.EighthRampData
public import Erdos361.UpperBound.Rows.Row22.RampRankCap
import all Erdos361.UpperBound.Rows.Row22.Ranks
import all Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.Certificates.Row22Ranks.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict large-order ranks above three eighths

For every order the paired rank count is bounded by the ceiling of
five ninths of the order minus one. Carrying that smaller coefficient
through the integral gives strictness in every ramp class.
-/

@[expose] public section

open Filter MeasureTheory

namespace Erdos361.Reciprocal

open Certificates Certificates.Row22Ranks

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
  {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)}

private theorem large_rank_lt {lo C B : ℝ} (hP : StandingProfile U S P a)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (ha : lo ≤ a) (hbase : lo ≤ (1 - C) / 2)
    (hcutoff : (1 - C) / 2 < s) (hC : 0 ≤ C) (hCs : C < 1 - s)
    (hE : 201 ≤ e) (heOdd : Odd e) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (h105 : ∀ᶠ n : ℕ in U, 105 ∣ n) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C)
    (hIntegral : ∀ z : ℝ, 0 ≤ z → z ≤ 5 / 18 → (s - lo) / 201 +
      (∫ t in 0..z, (s - classRankStep 105 201 399 40 lo (1 - C) t)) +
      (5 / 9 - 2 * z) * (s - (1 - C) / 2) ≤ B) : P s < B := by
  have he : 0 < e := by omega
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨ν, μ, lam, r, hν, hL, hpos, hinj, hexhaust, hsort⟩ :=
    exists_sorted_halfSupportRanks hP hs hs₁ hb T hT hCs htail
  obtain ⟨n, hn, hn105⟩ := (hb.and h105).exists
  let Q := (5 * e + 8) / 9
  let G := classRankStep 105 201 399 40 lo (1 - C)
  have hQ : ν + 1 ≤ Q := by dsimp [Q]; omega
  let β := ((Q : ℝ) - 1) / e
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hβ : (Q : ℝ) - 1 ≤ β * e := (div_le_iff₀ he').mp le_rfl
  have hβ' : β < 5 / 9 := by
    have hcast : (Q : ℝ) * 9 ≤ 5 * e + 8 := by
      exact_mod_cast Nat.div_mul_le_self (5 * e + 8) 9
    apply (div_lt_iff₀ he').mpr
    linarith only [hcast]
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
    apply classRankStep_le_of_repeatCosts hn105 (by decide) (by decide) hE heOdd (hscale hj')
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
    (classRankStep_monotone 105 201 399 40 lo (1 - C)) (by decide) hE hQ hβ hbase hcutoff.le hpacked'
  norm_num only [Nat.cast_ofNat] at hle
  apply hle.trans_lt
  refine lt_of_lt_of_le ?_ (hIntegral _ hz₀ (by linarith only [hz₁, hβ']))
  exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right hβ' _) (sub_pos.mpr hcutoff)) _

/-- The large orders in a saturated half support cannot attain the order-eleven ramp. -/
theorem eighth_ramp_integral {C₀ a₀ : ℝ} (D : EighthRampData U S P a s)
    (hcell : (C₀, a₀) ∈ T7.rampCells ∨ (C₀ = 5 / 12 ∧ a₀ = 0)) (ha : a₀ ≤ a)
    (hodd : Odd e) (he : 201 ≤ e) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (htail : ∀ c ∈ T, LabelTail U S e c C₀) :
    False := by
  have hmem : (C₀, a₀) ∈ rankClasses.map (fun p => ((p.2.val : ℝ), (p.1.val : ℝ))) := by
    rw [Row22.rankClasses_values]
    rcases hcell with h | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons_self
  obtain ⟨⟨lo, C⟩, hLC, hval⟩ := List.mem_map.mp hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hval
  obtain ⟨hCs, hbase, hcut⟩ := Row22.rankClass_bounds hLC
  have hstrict : (1 - (C.val : ℝ)) / 2 < 91 / 240 := by
    simp only [rankClasses, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hLC
    rcases hLC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals norm_num [NQ.val, NQ.den]
  have hC : (0 : ℝ) ≤ C.val := by exact_mod_cast C.val_nonneg
  have h105 : ∀ᶠ n : ℕ in U, 105 ∣ n := D.hD.mono fun _ hn => (by norm_num : 105 ∣ 420).trans hn
  apply D.hm.not_lt
  exact large_rank_lt D.hP (by linarith only [D.hl]) (by linarith only [D.hu]) ha hbase
    (hstrict.trans_le D.hl) hC (by linarith only [hCs, D.hu]) he hodd hb h105 hT₀ hT htail
    (fun _ => largeEnvelope hLC D.hl D.hu (hbase.trans hcut) (by linarith only [hCs]) hcut)

end Erdos361.Reciprocal
