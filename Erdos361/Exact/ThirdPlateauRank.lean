module

public import Erdos361.Exact.ThirdPlateauData
public import Erdos361.UpperBound.Rows.Row17.Reverse
import Erdos361.UpperBound.Rows.Row17.Rank
import Erdos361.UpperBound.Rows.Row17.RankProfile
import Erdos361.UpperBound.Rows.Row17.Saturated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Odd quotients on the plateau above one third -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Orders seven and nine give the strict bound at the original cutoff.
For higher orders, the rank costs at that cutoff still apply at thirteen
thirty-sixths, where the extra width gives strict slack. -/
theorem third_plateau_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : ThirdPlateauData U S P a s)
    (hp : Row17.ShortReversePair P a (13 / 36)) : False := by
  have h60 := D.hS.mono fun _ h => h.1
  obtain ⟨e, b, C, he, ho, hn, _, hC₀, hC, hmiss, hb, htail⟩ :=
    Row17.shortReversePair_tail D.hP h60 D.ha hp
  by_cases hlarge : 11 ≤ e
  · obtain ⟨m, z, hm, hz, hpack⟩ := Row17.exists_rankCosts_of_halfTails D.hP h60 D.ha.le
      (s := s) (by omega) (by linarith [D.hl]) (by linarith [D.hu]) hb hC₀ hC hmiss htail
    have he' : 0 < (e : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcap := Row17.rank_bound hlarge ho hn hm (s := 13 / 36) le_rfl (by norm_num) hz
      (P := (((m : ℝ) + 1) * (13 / 36) - ∑ j ∈ Finset.Icc 1 m, z j) / e)
      (by rw [mul_div_cancel₀ _ he'.ne'])
    rw [div_le_iff₀ he'] at hcap
    rw [D.hm] at hpack
    have hgap := mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) m) one_pos)
      (sub_pos.mpr D.hu)
    linarith only [hcap, hpack, hgap]
  · have hsmall : e = 7 ∨ e = 9 := by obtain ⟨k, hk⟩ := ho; omega
    have htail' (c : ZMod e) (hc : c ∈ C) : LabelTail U S e c (1 / 2) := by
      intro ε hε
      filter_upwards [htail c hc ε hε] with n hn
      intro x hx hcut
      have hscale : (11 / 24 : ℝ) + ε ≤ 1 / 2 + ε := by linarith
      exact hn x hx ((mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg n)).trans hcut)
    have hcap := Row17.saturated_small_order_profile D.hP h60 D.hl.le
      (by linarith [D.hu]) hsmall hb hC₀ hC hmiss htail'
    linarith only [hcap, D.hu, D.hm]

end Erdos361.Reciprocal
