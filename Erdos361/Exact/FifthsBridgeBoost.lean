module

public import Erdos361.UpperBound.General.SaturatedPrimeReceiver
import Erdos361.Certificates.Row5PairCaps.Data
import Erdos361.UpperBound.General.DenseZeroClass

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public import Erdos361.Exact.FifthsBridgeFixed


/-! # Strictness for the two prime orders at the switch -/

@[expose] public section

open Filter
open scoped Pointwise BigOperators

namespace Erdos361.Reciprocal

open Shared Certificates Certificates.Cert6C Certificates.Row5PairCaps

/-- An earlier tail permits adding the unused budget to the zero label.
The words in the receiver inequalities contain only nonzero labels. -/
private theorem fifths_bridge_increase {e : ℕ} {T Q : List ℕ} {s lo C C' z δ : ℝ} {m : ℕ → ℝ}
    (hs : s ≤ C) (hδ : 0 ≤ δ) (hδ' : C + δ ≤ C')
    (hz : z ≤ s - lo) (hQ : 0 ∉ Q)
    (hrows : ReceiverRows e T Q s lo (C) (z - δ) m) :
    ReceiverRows e T Q s lo C' z
      (fun r => if r = 0 then m r + δ else m r) := by
  have hmap (w : List ℕ) (hw : ∀ r ∈ w, r ∈ Q) :
      w.map (fun r => if r = 0 then m r + δ else m r) = w.map m := by
    apply List.map_congr_left
    intro r hr
    exact ite_eq_right (show r ≠ 0 from fun he => hQ (he ▸ hw r hr))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    split <;> linarith [hrows.nonneg r]
  · intro r hr
    split
    next h => subst r; linarith [hrows.denseZero]
    exact hrows.cap r hr
  · intro w h₁ h₈ hw hT
    rw [hmap w hw]
    linarith [hrows.tail w h₁ h₈ hw hT]
  · intro w h₁ h₈ hw hb
    have h := hrows.deficit w h₁ h₈ hw hb
    rw [max_eq_right (by linarith : 0 ≤ C - s)] at h
    rw [hmap w hw, ite_eq_left rfl, max_eq_right (by linarith : 0 ≤ C' - s)]
    linarith
  · intro r w h₂ h₈ hw hb hr
    rw [hmap _ hw]
    have h := hrows.receiver r w h₂ h₈ hw hb hr
    rw [max_eq_right (by linarith : 0 ≤ C - s)] at h
    rw [max_eq_right (by linarith : 0 ≤ C' - s)]
    linarith
  · rw [ite_eq_left rfl]
    linarith [hrows.denseZero]

private theorem fifths_bridge_boost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H z : ℝ} {e : ℕ} [Fact e.Prime] {b : ZMod e}
    {D : Finset (ZMod e)} {lo C Z : NQ} (hP : StandingProfile U S P a)
    (heq : P (59 / 140) = 1 / 10) (hf : (lo.val : ℝ) ≤ a) (has : a ≤ 59 / 140)
    (hHC : H < C.val) (hsC : (59 : ℝ) / 140 < C.val) (hCs : (C.val : ℝ) < 1 - 59 / 140)
    (hz : z < Z.val) (hz' : (Z.val : ℝ) ≤ 59 / 140 - lo.val)
    (htable : ∀ {T Q : Finset ℕ} {m : ℕ → ℝ}, T ∈ halfSupports e → Q ⊆ eligible e T →
      ReceiverRows e T.toList Q.toList prefixCutoff.val lo.val C.val Z.val m →
      ∑ r ∈ insert 0 Q, m r ≤ (e : ℝ) * targetBound.val)
    (hb₀ : b ≠ 0) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hzero : 0 ∈ D) (hcard : 2 * D.card + 1 = e) (hmiss : b ∉ D + D)
    (htails : ∀ c ∈ D, LabelTail U S e c H)
    (hzeroCap : ∀ {μ lam : ZMod e → ℝ}, LabelProfile U S (59 / 140) e μ lam → μ 0 ≤ z) :
    False := by
  let t := max H (59 / 140)
  have ht : t < C.val := max_lt hHC hsC
  have hst : 59 / 140 ≤ t := le_max_right _ _
  let δ := min (Z.val - z) (C.val - t)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hz) (sub_pos.mpr ht)
  have hδ₁ : δ ≤ Z.val - z := min_le_left _ _
  have hδ₂ : δ ≤ C.val - t := min_le_right _ _
  obtain ⟨T, Q, m, hT, hQ, hrows, hsum⟩ := exists_primeReceiverRows
    (s := 59 / 140) (lo := lo.val) (C := t) (zeroBound := Z.val - δ)
    hP (by norm_num) (by norm_num) hf has (by linarith) (ht.trans hCs)
    hb₀ hb hzero hcard hmiss (by
      intro c hc ε hε
      filter_upwards [htails c hc ε hε] with n hn w hw hcut
      exact hn w hw ((mul_le_mul_of_nonneg_right (by linarith [show H ≤ t from le_max_left _ _])
        (Nat.cast_nonneg n)).trans hcut)) (fun hL => by linarith [hzeroCap hL])
  have hQ₀ : 0 ∉ Q := fun h => (Finset.mem_filter.mp (hQ h)).2.1 rfl
  let m' := fun r => if r = 0 then m r + δ else m r
  have hnew : ReceiverRows e T.toList Q.toList prefixCutoff.val lo.val C.val Z.val m' := by
    rw [show (prefixCutoff.val : ℝ) = 59 / 140 by norm_num [prefixCutoff, NQ.val, NQ.den]]
    exact fifths_bridge_increase hst hδ.le (by linarith) hz' (by simpa using hQ₀) hrows
  have hbound := htable hT hQ hnew
  have hm : ∑ r ∈ Q, m' r = ∑ r ∈ Q, m r :=
    Finset.sum_congr rfl fun r hr => ite_eq_right (show r ≠ 0 from fun h => hQ₀ (h ▸ hr))
  rw [Finset.sum_insert hQ₀, hm, show m' 0 = m 0 + δ by simp [m']] at hbound
  norm_num [targetBound, NQ.val, NQ.den] at hbound
  rw [heq] at hsum
  linarith

theorem fifths_bridge_fixed_prime {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e : ℕ} {b : ZMod e} {D : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (heq : P (59 / 140) = 1 / 10) (has : a ≤ 59 / 140)
    (hcase : ((e = 11 ∧ 3 / 70 < a) ∨ (e = 13 ∧ 1 / 24 < a)) ∧ H ≤ 1 / 2 - a ∨
      e = 13 ∧ 1 / 100 < a ∧ H = 16 / 35 ∧ (∀ᶠ n in U, 420 ∣ n) ∧
        ∀ᶠ n in U, 13 ∣ leastPositive (S n))
    (hb₀ : b ≠ 0) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hzero : 0 ∈ D) (hcard : 2 * D.card + 1 = e) (hmiss : b ∉ D + D)
    (htails : ∀ c ∈ D, LabelTail U S e c H) : False := by
  rcases hcase with ⟨he, hH⟩ | ⟨rfl, ha, rfl, h420, hdvd⟩
  · let _ : Fact e.Prime := ⟨by rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide⟩
    have hfl : ((scaleFloor e).val : ℝ) < a := by
      rcases he with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> norm_num [scaleFloor, NQ.val, NQ.den] <;> linarith
    have hz : ((zeroCeiling e).val : ℝ) = 59 / 140 - (scaleFloor e).val := by
      simp only [zeroCeiling, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
      rw [show (prefixCutoff.val : ℝ) = 59 / 140 by norm_num [prefixCutoff, NQ.val, NQ.den]]
      exact max_eq_left (by linarith)
    refine fifths_bridge_boost (lo := scaleFloor e) (C := tailCeiling e) (Z := zeroCeiling e)
      (z := 59 / 140 - a) hP heq hfl.le has ?_ ?_ ?_ (by linarith) hz.le ?_ hb₀ hb hzero hcard hmiss htails ?_
    case refine_1 | refine_2 | refine_3 =>
      rcases he with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
        norm_num [tailCeiling, NQ.val, NQ.den] <;>
        linarith
    · intro T Q m hT hQ hr
      rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact bound_of_table (by decide) (by decide) table11_ok hT hQ hr
      · exact bound_of_table (by decide) (by decide) table13_ok hT hQ hr
    · intro μ lam hL
      simpa only [max_eq_right (sub_nonneg.mpr has)] using
        labelMass_le_width (Fact.out : e.Prime).pos hP (by norm_num) hL 0
  · let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    obtain ⟨t, ht, hno⟩ : ∃ t : ℝ, 3 / 35 < t ∧ ¬ LabelTail U S 13 0 t := by
      by_contra! hall
      apply (fifths_bridge_fixed_exclusions hP h420 heq).2.2
      intro ε hε
      have h := hall (3 / 35 + ε / 2) (by linarith) (ε / 2) (by linarith)
      rwa [show 3 / 35 + ε / 2 + ε / 2 = 3 / 35 + ε by ring] at h
    refine fifths_bridge_boost (lo := smallFloor) (C := smallTail) (Z := smallZero)
      (z := max (59 / 140 - t / 2) (59 / 140 / 2 - a / 4)) hP heq ?_ has ?_ ?_ ?_ ?_ ?_ ?_
      hb₀ hb hzero hcard hmiss htails ?_
    · norm_num [smallFloor, NQ.val, NQ.den]
      linarith
    · norm_num [smallTail, NQ.val, NQ.den]
    · norm_num [smallTail, NQ.val, NQ.den]
    · norm_num [smallTail, NQ.val, NQ.den]
    · norm_num [smallZero, NQ.val, NQ.den, max_lt_iff]
      constructor <;> linarith
    · norm_num [smallZero, smallFloor, NQ.val, NQ.den]
    · intro T Q m hT hQ hr
      exact Row5PairCaps.bound_of_tableAt (e := 13) (by decide) (by decide) smallTable13_ok hT hQ hr
    · exact fun hL => denseZeroClass_labelMass_le hP (by decide) (by norm_num) has hdvd hL hno

end Erdos361.Reciprocal
