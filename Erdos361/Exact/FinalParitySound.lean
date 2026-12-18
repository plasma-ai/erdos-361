module

public import Erdos361.Exact.FinalParityMargins
public import Erdos361.Certificates.Row6O1.Sound
import all Erdos361.Certificates.Row6O1.Sound
public import Erdos361.Certificates.Cert8A.Affine
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Strict bounds from the O1 certificates -/

@[expose] public section

namespace Erdos361.Certificates.Row6O1

open Cert8A (Aff lerp)

theorem Case.sound_strict {c : Case} (hc : c.ok = true) {P : ℝ → ℝ} {a p w : ℝ}
    (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val)
    (hcons : ∀ r ∈ c.kind.cons c.lo c.hi c.p0, 0 ≤ r.real a p w)
    (hp : P (37 / 84 - 4 * a) = p)
    (hmar : parityMargin c = true)
    (hedge : c.kind.type = some (2, 1, 1, 10) ∨ c.kind.type = some (2, 2, 1, 10) →
      0 < 3 / 28 - 5 / 4 * a - p)
    (hrows : ∀ r ∈ c.rows, r.2.static c.kind = true → (∀ g ∈ r.2.gates, 0 ≤ g.real a) →
      r.2.Holds P a c.kind.prm) :
    P (37 / 84) < 3 / 28 := by
  have hstrict :
      let r := comb c.lam (c.kind.cons c.lo c.hi c.p0)
      (r.c₀.val : ℝ) < c.target.c₀.val ∨ 0 < r.real a p w := by
    simp only [parityMargin, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmar
    rcases hmar with h | ⟨⟨⟨⟨ht, h₀⟩, ha⟩, hp⟩, hw⟩
    · rw [SQ.lt_iff] at h
      exact Or.inl (by exact_mod_cast h)
    · right
      simp only [Aff3.real, eqv_val h₀, eqv_val ha, eqv_val hp, eqv_val hw, sT_val,
        neg1_val, SQ.val_ofNat, SQ.val_negate]
      push_cast
      rw [Cert8A.val_frac 5 (by norm_num)]
      norm_num
      linarith [hedge ht]
  dsimp only at hstrict
  have hcomb := comb_nonneg c.lam _ hcons
  have hterms := Case.terms_real c P a
  have hcostv := Case.costAt_val c
  obtain ⟨kind, lo, hi, p0, rows, mu, lam⟩ := c
  generalize hr : comb lam (kind.cons lo hi p0) = r at hcomb hstrict
  simp only [Aff3.real] at hcomb hstrict
  cases kind
  case empty d k g t =>
    simp only [Case.ok, hr, Bool.and_eq_true] at hc
    obtain ⟨-, ⟨⟨⟨ha, hp'⟩, hw⟩, h0⟩⟩ := hc
    rw [eqv_val ha, eqv_val hp', eqv_val hw] at hcomb
    rw [SQ.lt_iff] at h0
    have h0' : (r.c₀.val : ℝ) < 0 := by exact_mod_cast (by simpa [SQ.val_ofNat] using h0)
    simp [SQ.val_ofNat] at hcomb
    exact absurd h0' (not_lt.mpr (by exact_mod_cast hcomb))
  all_goals
    simp only [Case.ok, hr, Bool.and_eq_true] at hc
    obtain ⟨-, ⟨⟨⟨⟨⟨⟨hlt, hrowsok⟩, hcan⟩, hfa⟩, hfp⟩, hfw⟩, hf0⟩⟩ := hc
    simp only at hlo hhi hcons hrows hrowsok hcan hfa hfp hfw hf0 hterms hcostv hstrict ⊢
    rw [NQ.lt_iff] at hlt
    rw [List.all_eq_true] at hrowsok
    -- The interpolation parameter `μ = (a - lo) / (hi - lo)`.
    have hts : (NQ.tsub hi lo).val = hi.val - lo.val := by
      rw [NQ.val_tsub, max_eq_left (by linarith)]
    have hinv := inv_val (q := NQ.tsub hi lo) (by rw [hts]; linarith)
    rw [hts] at hinv
    have hlt' : (lo.val : ℝ) < hi.val := by exact_mod_cast hlt
    have hι : ((inv (NQ.tsub hi lo)).val : ℝ) * (hi.val - lo.val) = 1 := by
      rw [hinv]
      push_cast
      field_simp
    have hι₀ : (0 : ℝ) ≤ (inv (NQ.tsub hi lo)).val := by exact_mod_cast NQ.val_nonneg _
    have hμ₀ : 0 ≤ (a - lo.val) * ((inv (NQ.tsub hi lo)).val : ℝ) :=
      mul_nonneg (by linarith) hι₀
    have hμ₁ : (a - lo.val) * ((inv (NQ.tsub hi lo)).val : ℝ) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hhi (lo.val : ℝ)) hι₀]
    have ha : a = lerp ((a - lo.val) * ((inv (NQ.tsub hi lo)).val : ℝ)) lo.val hi.val := by
      unfold lerp
      linear_combination ((lo.val : ℝ) - a) * hι
    -- The rows hold, since their gates hold at both ends.
    have hgate : ∀ x ∈ rows, ∀ g ∈ x.2.gates, 0 ≤ g.real a := by
      intro x hx g hgx
      have hg := ((Bool.and_eq_true _ _).mp (hrowsok x hx)).2
      rw [List.all_eq_true] at hg
      obtain ⟨h₀, h₁⟩ := (Bool.and_eq_true _ _).mp (hg g hgx)
      have h₀' := nonneg_of_le h₀
      have h₁' := nonneg_of_le h₁
      rw [Cert8A.Aff.eval_val] at h₀' h₁'
      rw [ha, Cert8A.Aff.real_lerp]
      have := Cert8A.lerp_le hμ₀ hμ₁ h₀' h₁'
      rwa [Cert8A.lerp_const] at this
    have hrow := fun x hx => hrows x hx ((Bool.and_eq_true _ _).mp (hrowsok x hx)).1 (hgate x hx)
    -- The terms are exactly `P(s)`.
    rw [← termsReal_foldr] at hterms
    simp only [Case.cancels, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hcan
    rw [termsReal_of_cancel P a _ hcan.1, hcan.2, pEdge_real, hp] at hterms
    -- The cost lies below the chord.
    have hcost := rows_le_chord P _ hμ₀ hμ₁ ha rows hrow
    -- The Farkas identity.
    rw [← hcostv, ← hcostv] at hcost
    have hfa' := eqv_val hfa
    have hfp' := eqv_val hfp
    have hfw' := eqv_val hfw
    rw [SQ.le_iff] at hf0
    have hf0' := (Rat.cast_le (K := ℝ)).mpr hf0
    simp only [Case.target, SQ.val_sub, SQ.val_negate, SQ.val_ofNat, SQ.val_add, SQ.val_mul,
      SQ.val_ofNQ] at hfa' hfp' hfw' hf0' hstrict
    push_cast at hfa' hfp' hfw' hf0' hstrict hcost hterms
    rw [sT_val] at hf0' hstrict
    have e₁ := congrArg (· * a) hfa'
    have e₂ := congrArg (· * p) hfp'
    have e₃ := congrArg (· * w) hfw'
    unfold lerp at hcost
    rcases hstrict with h | h <;> linarith

end Erdos361.Certificates.Row6O1
