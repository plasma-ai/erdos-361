module

public import Erdos361.Exact.SevenRightData
import all Erdos361.UpperBound.Rows.Row17.RankProfile
import Erdos361.UpperBound.Rows.Row17.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Strict rank bounds on the order-seven ramp

A positive least scale costs mass in the zero class. At zero scale
the stronger tail allows the rank costs to be reduced. Repeating
the last rank shows that this reduction saves positive mass.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row17 Certificates.Ranks

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- With at least one seventh of the labels active, the last rank
projects nontrivially at every relevant divisor. -/
private theorem seven_right_rank_positive {e m : ℕ} {T : ℝ} {z : ℕ → ℝ}
    (he : 11 ≤ e) (hm : e ≤ 7 * m) (hT : T ≤ 11 / 24)
    (hz : RankCosts 60 e m (1 - T) z) : 0 < ∑ j ∈ Finset.Icc 1 m, z j := by
  have he' : 0 < e := by omega
  have hlast : 1 - T ≤ (e : ℝ) * z m := by
    apply hz.single m (by omega) le_rfl e he'
    intro d hde hd
    have hd' := Nat.pos_of_dvd_of_pos hde he'
    have hle := Nat.le_of_dvd he' hde
    have hd7 : 7 ≤ d := by
      by_contra! h
      interval_cases d <;> exact hd (by decide)
    have hproj : 1 ≤ projection e d m := by
      change 1 ≤ m * d / e
      apply (Nat.le_div_iff_mul_le he').mpr
      rw [one_mul, mul_comm]
      exact hm.trans (Nat.mul_le_mul_right _ hd7)
    have hh : threshold e d ≤ e := by rw [threshold_eq]; split <;> omega
    exact hh.trans (by simpa only [mul_one] using Nat.mul_le_mul_left e hproj)
  have hpos : 0 < z m := by
    by_contra! h
    linarith only [hT, hlast, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg e) h]
  exact hpos.trans_le (Finset.single_le_sum (fun j _ => hz.nonneg j)
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

/-- The rank bound is strict if either the zero class loses mass
or the budget exceeds thirteen twenty-fourths. -/
private theorem seven_right_rank_strict (D : SevenRightData U S P a s)
    {e m : ℕ} {T : ℝ} {z : ℕ → ℝ} (he : 11 ≤ e) (hodd : Odd e)
    (hno : ¬ e ∣ 60) (hm : m ≤ (e - 1) / 2)
    (hT : 0 ≤ T) (ht : T ≤ 11 / 24) (ht0 : a = 0 → T < 11 / 24)
    (hz : RankCosts 60 e m (1 - T) z)
    (hpack : (e : ℝ) * P s ≤ (m + 1 : ℝ) * s - ∑ j ∈ Finset.Icc 1 m, z j - min a s) :
    False := by
  have hs : 0 < s := by linarith only [D.hl]
  have ha : 0 ≤ min a s := le_min D.ha hs.le
  have he' : (11 : ℝ) ≤ e := by exact_mod_cast he
  have he₀ : (0 : ℝ) < e := by linarith only [he']
  let Z := ∑ j ∈ Finset.Icc 1 m, z j
  change (e : ℝ) * P s ≤ (m + 1 : ℝ) * s - Z - min a s at hpack
  have hm' : e ≤ 7 * m := by
    by_contra! h
    have h' : 7 * (m : ℝ) + 1 ≤ e := by exact_mod_cast Nat.succ_le_of_lt h
    have hZ : 0 ≤ Z := Finset.sum_nonneg fun j _ => hz.nonneg j
    rw [D.hm] at hpack
    linarith only [hpack, hZ, ha, D.hl, mul_le_mul_of_nonneg_right h' hs.le,
      mul_le_mul_of_nonneg_right he' (by linarith only [D.hl] : 0 ≤ 2 * s - 1 / 2)]
  have hpos : 0 < Z := seven_right_rank_positive he hm' ht hz
  let θ := 13 / 24 + T
  have hθ : 0 ≤ θ := by unfold θ; linarith
  have hcost (w : ℝ) (hw : 1 - T ≤ w) : 13 / 24 ≤ θ * w := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hw hθ)
    unfold θ
    linarith only [mul_nonneg hT (sub_nonneg.mpr ht)]
  have hz' : RankCosts 60 e m (13 / 24) (fun j => θ * z j) := by
    refine ⟨fun j => mul_nonneg hθ (hz.nonneg j), ?_, ?_⟩
    · intro j hj hj' k hk hp
      rw [mul_left_comm]
      exact hcost _ (hz.single j hj hj' k hk hp)
    · intro j k hj hj' hk hk' hp
      rw [← mul_add]
      exact hcost _ (hz.pair j k hj hj' hk hk' hp)
  have hbound : ((m + 1 : ℝ) * s - θ * Z) / e ≤ P s := by
    rw [D.hm]
    apply rank_bound he hodd hno hm D.hl D.hu.le hz'
    rw [← Finset.mul_sum, mul_div_cancel₀ _ he₀.ne']
  have hcap := (div_le_iff₀ he₀).mp hbound
  rcases D.ha.eq_or_lt with h | h
  · have hθ' : θ < 1 := by unfold θ; linarith only [ht0 h.symm]
    linarith only [hcap, hpack, ha, mul_lt_mul_of_pos_right hθ' hpos]
  · have hθ' : θ ≤ 1 := by unfold θ; linarith only [ht]
    linarith only [hcap, hpack, lt_min h hs, mul_le_mul_of_nonneg_right hθ' hpos.le]

/-- No saturated support of odd order at least eleven can attain
the ramp. At zero least scale use the strict tail estimate. -/
theorem seven_right_ranks (D : SevenRightData U S P a s)
    {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)} {t : ℝ}
    (he : 11 ≤ e) (hodd : Odd e) (hno : ¬ e ∣ 60)
    (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (ht : t ≤ 11 / 24)
    (ht0 : a = 0 → t < 11 / 24) (htail : ∀ c ∈ C, LabelTail U S e c t) : False := by
  classical
  let _ : NeZero e := ⟨by omega⟩
  let T := max 0 t
  have hT : 0 ≤ T := le_max_left _ _
  have hT' : T ≤ 11 / 24 := max_le (by norm_num) ht
  have hT₀ (h : a = 0) : T < 11 / 24 := max_lt (by norm_num) (ht0 h)
  have hfill {u : ℝ} (hu : t ≤ u) (c : ZMod e) (hc : c ∈ C) : LabelTail U S e c u := by
    intro ε hε
    filter_upwards [htail c hc ε hε] with n hn
    intro y hy hy'
    exact hn y hy ((mul_le_mul_of_nonneg_right (add_le_add_left hu ε)
      (Nat.cast_nonneg n)).trans hy')
  have h60 : ∀ᶠ n in U, 60 ∣ n := D.hS.mono fun _ h => h.1
  have hs : 0 ≤ s := by linarith only [D.hl]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  obtain ⟨m, r, hpos, hinj, hcover, hsort⟩ := exists_sortedLabels μ lam
  have hm := supportSize_le_of_halfTails D.hP hL hs (by linarith only [D.hu]) hb
    hC₀ hcard hmiss (hfill ht) hpos hinj
  let z := fun j => if j ∈ Finset.Icc 1 m then lam (r j) else 0
  have hz (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : z j = lam (r j) := ite_eq_left hj
  have hclass (d : ℕ) (hde : d ∣ e) (hd : (b.cast : ZMod d) ≠ 0) : ¬ d ∣ 60 := by
    intro hd60
    obtain ⟨n, hn, hbn⟩ := (h60.and hb).exists
    apply hd
    rw [← hbn, ZMod.cast_natCast hde, (ZMod.natCast_eq_zero_iff n d).mpr (hd60.trans hn)]
  have hthreshold (d : ℕ) : Certificates.Ranks.threshold e d = halfSupportRank e d := by
    rw [Certificates.Ranks.threshold_eq, halfSupportRank]
  have hproj (d j : ℕ) : Certificates.Ranks.projection e d j = j * d / e := by
    unfold Certificates.Ranks.projection
    rfl
  have hword {k : ℕ} (j : Fin k → ℕ) (hj : ∀ i, j i ∈ Finset.Icc 1 m)
      (hrank : ∀ d, d ∣ e → ¬ d ∣ 60 →
        halfSupportRank e d ≤ ∑ i, j i * d / e) : 1 - T ≤ ∑ i, z (j i) := by
    have hbudget := one_sub_tail_le_rankLabelScales D.hP hL hs hb C hC₀ hcard
      hT (hfill (le_max_right _ _)) r hpos hinj hsort j hj
      (fun d _ hde hd => hrank d hde (hclass d hde hd))
    rw [Finset.sum_congr rfl (fun i _ => hz (j i) (hj i))]
    exact hbudget
  refine seven_right_rank_strict (z := z) D he hodd hno hm hT hT' hT₀ ⟨?_, ?_, ?_⟩ ?_
  · intro j
    by_cases hj : j ∈ Finset.Icc 1 m
    · rw [hz j hj]
      exact D.ha.trans (labelPacking (by omega) D.hP hs hL (hpos j hj).2).2
    · simp only [z, ite_eq_right hj, le_rfl]
  · intro j hj₀ hj₁ k _ hpass
    have hj := Finset.mem_Icc.mpr ⟨hj₀, hj₁⟩
    have h := hword (fun _ : Fin k => j) (fun _ => hj) (fun d hd hd60 => by
      simpa only [hthreshold, hproj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id] using hpass d hd hd60)
    simpa [nsmul_eq_mul] using h
  · intro j k hj₀ hj₁ hk₀ hk₁ hpass
    have hj := Finset.mem_Icc.mpr ⟨hj₀, hj₁⟩
    have hk := Finset.mem_Icc.mpr ⟨hk₀, hk₁⟩
    have hmem : ∀ i : Fin 2, ![j, k] i ∈ Finset.Icc 1 m := by
      intro i
      fin_cases i <;> assumption
    have h := hword ![j, k] hmem (fun d hd hd60 => by
      simpa [Fin.sum_univ_two, hthreshold, hproj] using hpass d hd hd60)
    simpa [Fin.sum_univ_two] using h
  · have hpack := profileLabelMass_le_packing D.hP hL hs (min_le_left a s)
      (min_le_right a s) r hpos hinj hcover
    have hsize : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsize] at hpack
    rw [Finset.sum_congr rfl (fun j hj => hz j hj)]
    linarith only [hpack]

end Erdos361.Reciprocal
