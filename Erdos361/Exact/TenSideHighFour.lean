module

public import Erdos361.Exact.TenSideHighBlock
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Translated intervals for the shortest prefix on the order-ten plateau -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The only compatible brackets have step two, three or five. The
intermediate arity h + 1 forces the common residue to be nonzero. -/
private theorem ten_side_high_bracket (D : TenSideHighData U S P a)
    (ha : a ≤ 4 / 55) (hp : a / 12 ≤ P (43 / 220 - 3 * a / 2))
    {d h : ℕ} (hc : d = 2 ∧ h = 12 ∨ d = 3 ∧ h = 12 ∨ d = 5 ∧ h = 10)
    (w : ℝ) (hw : w ≤ 43 / 220 - 3 * a / 2 - a)
    (hlo : d * P (43 / 220 - 3 * a / 2) ≤ w)
    (hhi : w ≤ 2 * d * P (43 / 220 - 3 * a / 2))
    (ρ : ZMod d)
    (hfill : ∀ k : ℕ, 2 ≤ k → ∀ lo hi : ℝ,
      k * a + 2 * w - 2 * d * P (43 / 220 - 3 * a / 2) < lo →
      hi < k * a + (k - 2 : ℝ) * w + 2 * d * P (43 / 220 - 3 * a / 2) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = k * ρ → lo * n ≤ z →
        (z : ℝ) ≤ hi * n → z ∈ S n) :
    Nonempty (TenSideHighResidue U S P a d h) := by
  have ha₀ := D.ha
  have hhit (k : ℕ) (hk : 2 ≤ k) (hr : (k : ZMod d) * ρ = 0)
      (hL : k * a + 2 * w - 2 * d * P (43 / 220 - 3 * a / 2) < 1) :
      k * a + (k - 2 : ℝ) * w + 2 * d * P (43 / 220 - 3 * a / 2) ≤ 1 := by
    by_contra! hR
    obtain ⟨n, hm, hn, hns⟩ := ((hfill k hk 1 1 hL hR).and (D.hS.and D.hP.omits)).exists
    have hd : d ∣ 4620 := by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact hns (hm n (by rw [hr, (ZMod.natCast_eq_zero_iff n d).mpr (hd.trans hn.1)])
      (by simp) (by simp))
  have hdh : d ∣ h := by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hh : 2 ≤ h := by rcases hc with h | h | h <;> omega
  have hu := hhit h hh (by rw [(ZMod.natCast_eq_zero_iff h d).mpr hdh, zero_mul]) (by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at hlo hhi ⊢ <;> linarith)
  have hl : 1 ≤ ((h : ℝ) + d) * a + 2 * w - 2 * d * P (43 / 220 - 3 * a / 2) := by
    by_contra! hL
    have ht := hhit (h + d) (by omega)
      (by rw [(ZMod.natCast_eq_zero_iff _ d).mpr (dvd_add hdh (dvd_refl _)), zero_mul])
      (by rw [Nat.cast_add]; exact hL)
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at hlo hhi hu ht <;> linarith
  refine ⟨⟨ha, hp, w, hw, hlo, hhi, hu, hl, ρ, ?_, hfill⟩⟩
  intro hρ
  have ht := hhit (h + 1) (by omega) (by rw [hρ, mul_zero]) (by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at hlo hhi hu hl ⊢ <;> linarith)
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num at hlo hhi hu hl ht <;> linarith

set_option maxHeartbeats 800000 in
/-- At most five steps fit. For parameter one, three possible
residue classes remain after the target comparisons. -/
theorem ten_side_high_four (D : TenSideHighData U S P a)
    (ha : a ≤ 4 / 55) (hp : a / 12 ≤ P (43 / 220 - 3 * a / 2)) :
    ∃ d h : ℕ, (d = 2 ∧ h = 12 ∨ d = 3 ∧ h = 12 ∨ d = 5 ∧ h = 10) ∧
      Nonempty (TenSideHighResidue U S P a d h) := by
  have ha₀ := D.ha
  let v := 43 / 220 - 3 * a / 2
  have hv : 0 < P v := by unfold v; linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hb, _, hpack, hwidth, _, _, hfill⟩ :=
    T3.prefixLevBlock D.hP (by unfold v; linarith) hv
  have hdj : d * j ≤ 5 := by
    by_contra! h
    have h₆ : (6 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    have hle := mul_le_mul_of_nonneg_right h₆ hv.le
    unfold v at hb hpack hle
    linarith
  have hd₅ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₅ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hhit (k : ℕ) (hk : 2 * j ≤ k) (hdk : d ∣ k)
      (hL : k * a + 2 * j * (b - a) - j * (j + 1) * d * P v < 1) :
      k * a + (k - 2 * (j : ℝ)) * (b - a) + j * (j + 1) * d * P v ≤ 1 := by
    by_contra! hR
    obtain ⟨n, hm, hn, hns⟩ := ((hfill k hk 1 1 hL hR).and (D.hS.and D.hP.omits)).exists
    have hdiv : d ∣ 4620 := by interval_cases d <;> decide
    exact hns (hm n (by rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdiv.trans hn.1),
      (ZMod.natCast_eq_zero_iff k d).mpr hdk, zero_mul]) (by simp) (by simp))
  have hbracket (hj' : j = 1) (k : ℕ)
      (hc : d = 2 ∧ k = 12 ∨ d = 3 ∧ k = 12 ∨ d = 5 ∧ k = 10) :
      Nonempty (TenSideHighResidue U S P a d k) := by
    subst j
    refine ten_side_high_bracket D ha hp hc (b - a) (sub_le_sub_right hb a) ?_ ?_ ρ ?_
    · simpa only [Nat.cast_one, mul_one] using hpack
    · simpa only [Nat.cast_one, one_add_one_eq_two, mul_comm (d : ℝ) 2] using hwidth
    · simpa only [Nat.cast_one, one_add_one_eq_two, mul_one, one_mul] using hfill
  change a / 12 ≤ P v at hp
  have hv' : v = 43 / 220 - 3 * a / 2 := rfl
  interval_cases d <;> interval_cases j <;> try omega
  · have h₁₃ := hhit 13 (by decide) (by decide)
    have h₁₄ := hhit 14 (by decide) (by decide)
    have h₁₅ := hhit 15 (by decide) (by decide)
    norm_num at hpack hwidth h₁₃ h₁₄ h₁₅
    specialize h₁₃ (by linarith)
    specialize h₁₄ (by linarith)
    linarith [h₁₅ (by linarith)]
  · have h₁₃ := hhit 13 (by decide) (by decide)
    have h₁₄ := hhit 14 (by decide) (by decide)
    norm_num at hpack hwidth h₁₃ h₁₄
    specialize h₁₃ (by linarith)
    linarith [h₁₄ (by linarith)]
  · have h₁₃ := hhit 13 (by decide) (by decide)
    norm_num at hpack hwidth h₁₃
    linarith [h₁₃ (by linarith)]
  · have h₁₃ := hhit 13 (by decide) (by decide)
    norm_num at hpack hwidth h₁₃
    linarith [h₁₃ (by linarith)]
  · have h₁₂ := hhit 12 (by decide) (by decide)
    norm_num at hpack hwidth h₁₂
    linarith [h₁₂ (by linarith)]
  · exact ⟨2, 12, by decide, hbracket rfl 12 (by decide)⟩
  · have h₁₂ := hhit 12 (by decide) (by decide)
    norm_num at hpack hwidth h₁₂
    linarith [h₁₂ (by linarith)]
  · exact ⟨3, 12, by decide, hbracket rfl 12 (by decide)⟩
  · have h₁₂ := hhit 12 (by decide) (by decide)
    norm_num at hpack hwidth h₁₂
    linarith [h₁₂ (by linarith)]
  · exact ⟨5, 10, by decide, hbracket rfl 10 (by decide)⟩

end Erdos361.Reciprocal
