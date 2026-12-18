module

public import Erdos361.Exact.OuterLowData
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.Outer.LowBands.Band6TopRank
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Top and shifted alternatives at the larger cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

/-- Either there is a bounded quotient at the larger cutoff, or the
rank and fiber bounds pass to the shorter prefix at the join. -/
theorem outer_low_split {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {k : ℕ} (D : OuterLowData U S P a t k) :
    (∃ d : ℕ, 0 < d ∧ (∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n) ∧
      ((d < (if k = 9 then 40 else 44) ∧ ∀ᶠ n : ℕ in U,
        Support d k (rowResidues (S n) d ⌊t * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊t * n⌋₊) k (n : ZMod d)) ∨
       (d < (if k ≤ 7 then 32 else 30) ∧ ∃ r : ZMod d, ∀ᶠ n : ℕ in U,
        leastPositive (S n) / d <
          2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card))) ∨
      OuterLowResidual U S k := by
  classical
  have hk : 0 < k := by have := D.hk; omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkt : (k : ℝ) * t < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hkR).mp D.hu
  have ht : 0 ≤ t := le_trans (by unfold bandJoin bandBaseline; positivity) D.hl
  have hfloor (n : ℕ) : ⌊bandJoin k * n⌋₊ ≤ ⌊t * n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right D.hl (Nat.cast_nonneg _))
  have hex (n : ℕ) : ∃ d, n ∉ S n → 0 < leastPositive (S n) →
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ 0 < d ∧
      Support d k (rowResidues (S n) d ⌊t * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊t * n⌋₊) k (n : ZMod d) := by
    by_cases h : n ∉ S n ∧ 0 < leastPositive (S n)
    · have hbudget : k * ⌊t * n⌋₊ < n + leastPositive (S n) := by
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ t * n)
        have hlt : ((k * ⌊t * n⌋₊ : ℕ) : ℝ) < n + leastPositive (S n) := by
          push_cast
          have : (0 : ℝ) < leastPositive (S n) := by exact_mod_cast h.2
          linarith [mul_le_mul_of_nonneg_left hfl hkR.le,
            mul_le_mul_of_nonneg_right hkt.le (Nat.cast_nonneg (α := ℝ) n)]
        exact_mod_cast hlt
      obtain ⟨d, hd⟩ := exists_rowQuotient h.1 (leastPositive_mem h.2) h.2 hk hbudget
      exact ⟨d, fun _ _ => hd⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose q hq using hex
  have htop := (D.hP.omits.and D.hx).mono fun n h => hq n h.1 h.2
  let M := if k = 9 then 40 else 44
  rcases U.em (fun n => M ≤ q n) with hbig | hsmall
  swap
  · obtain ⟨d, _, heq⟩ := Shared.boundedEventuallyConst U q M (hsmall.mono fun _ h => by omega)
    obtain ⟨n, hn, hn', hd⟩ := (htop.and (hsmall.and heq)).exists
    have hd0 : 0 < d := hd ▸ hn.2.2.1
    have hdm : d < M := hd ▸ lt_of_not_ge hn'
    refine Or.inl ⟨d, hd0, ?_, Or.inl ⟨hdm, ?_⟩⟩
    · exact (htop.and heq).mono fun _ h => h.2 ▸ ⟨h.1.1, h.1.2.1⟩
    · exact (htop.and heq).mono fun _ h => h.2 ▸ h.1.2.2.2
  apply or_iff_not_imp_left.mpr
  intro hnone
  constructor
  · filter_upwards [htop, hbig, D.hdiv] with n ⟨hdx, hdn, _, hS, hmiss⟩ hd hdiv
    have hc := Finset.card_le_card (rowResidues_mono (S n) (q n) (hfloor n))
    refine ⟨q n, hd, hdx, hdn, ?_, ?_⟩
    · exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left k
        (Nat.sub_le_sub_right hc 1)) 2) hS.card
    · rintro rfl
      have hd44 : 44 ≤ q n := hd
      have hcap := band6_topRank_le hd44 hdiv hS hmiss
      have hqR : (0 : ℝ) < q n := by exact_mod_cast (show 0 < q n by omega)
      rw [div_le_div_iff₀ hqR (by norm_num)] at hcap
      have hcast : 45 * (rowResidues (S n) (q n) ⌊t * n⌋₊).card ≤ 8 * q n := by
        rw [mul_comm]
        exact_mod_cast hcap
      exact (Nat.mul_le_mul_left 45 hc).trans hcast
  · intro d hd0 hlim
    let : NeZero d := ⟨hd0.ne'⟩
    rcases U.em (fun n => d ∣ leastPositive (S n) ∧ ¬ d ∣ n) with hd | hd
    swap
    · exact hd.mono fun _ h hdx hdn => (h ⟨hdx, hdn⟩).elim
    rcases sparse_or_exists_halfFull U S t d with hsparse | hfull
    · filter_upwards [D.hx, hsparse] with n hx hs
      intro hdx _ r
      refine le_trans (Nat.mul_le_mul_left 2 ?_) (hs r)
      rw [card_windowFiber_eq_card_rowResidues_filter (leastPositive_mem hx) hx hdx,
        card_windowFiber_eq_card_rowResidues_filter (leastPositive_mem hx) hx hdx]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (rowResidues_mono _ _ (hfloor n)))
    · exact (hnone ⟨d, hd0, hd, Or.inr ⟨hlim, hfull⟩⟩).elim

end Erdos361.Reciprocal
