module

public import Erdos361.Exact.FinalPackingLower
import all Erdos361.Exact.FinalPackingLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Surviving donor types on the 34 lower packing cells

Every upper edge lies strictly below (14s - 5)/11. At the weak mass
floor this bounds the product of the step and Lev parameter by four.
The ninefold interval and the fivefold reflected shell exclude the
remaining types outside the four survivor families.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem width_five_ok : x7ReduceCells.all (belowLine (-5 / 11, 14 / 11)) = true := by
  decide +kernel

/-- The ninth sum straddles the omitted target for these three compatible types. -/
private theorem packing_nine (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs : s < 4 / 9) (hline : 11 * a < 14 * s - 5)
    (D : PackingPrefix U S P a (s - 3 * a)) (hf : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (ht : (D.d = 1 ∧ D.k = 2) ∨ (D.d = 3 ∧ D.k = 1) ∨ (D.d = 4 ∧ D.k = 1 ∧ D.r = 0)) :
    False := by
  have hk : 2 * D.k ≤ 9 := by omega
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod D.d) = (9 : ℕ) * D.r := by
    filter_upwards [h420] with n hn
    have hd : D.d ∣ 420 := by
      rcases ht with ⟨hd, -⟩ | ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd] <;> decide
    rw [(ZMod.natCast_eq_zero_iff n D.d).mpr (hd.trans hn)]
    rcases ht with ⟨hd, -⟩ | ⟨hd, -⟩ | ⟨-, -, hr⟩
    case inr.inr => rw [hr, mul_zero]
    all_goals rw [(ZMod.natCast_eq_zero_iff 9 D.d).mpr (by rw [hd]; decide), zero_mul]
  apply D.toPrefixDonor.no_straddle hP hk hres
  have hw := D.span
  have hw' := D.span_hi
  have ht' := D.b_le
  rcases ht with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk, -⟩ <;>
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hw hw' ⊢ <;>
    constructor <;> linarith only [hs, hline, hf, hw, hw', ht']

/-- At step two the fivefold overlap costs strictly more than the available shell mass. -/
private theorem packing_two (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (hs : s < 4 / 9) (ha : 1 / 11 ≤ a)
    (heq : P s = (5 * s - 1) / 11) (hline : 11 * a < 14 * s - 5)
    (D : PackingPrefix U S P a (s - 3 * a)) (hf : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (hd : D.d = 2) (hk : D.k ≤ 2) : False := by
  let τ := (1 + 7 * a) / 4
  let l := 1 - D.toPrefixDonor.right 5
  let u := 1 - D.toPrefixDonor.left 5
  have h := profile_le_packingDonor_shell hP D.toPrefixDonor h420 (by rw [hd]; decide)
    hcap ha (by linarith) (by linarith) hk
  change P s ≤ a + (s - τ) - max 0 (min s u - max τ l) / D.d at h
  rw [hd, Nat.cast_ofNat] at h
  have hgap : 2 * (a + s - τ - P s) + max τ l < min s u := by
    have hw := D.span
    have ht := D.b_le
    have hk' : D.k = 1 ∨ D.k = 2 := by
      have := D.k_pos
      omega
    rw [add_max]
    dsimp only [τ, l, u]
    rcases hk' with hk' | hk' <;>
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk'] at hw ⊢ <;>
      constructor <;> constructor <;> linarith only [ht, hw, hline, hs, hf, heq, ha]
  linarith only [hgap, h, le_max_right 0 (min s u - max τ l)]

/-- Every donor attaining the weak mass floor on a reduction cell has a surviving type. -/
theorem final_packing_survivors (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (hs₁ : s < 4 / 9) (ha : 1 / 11 ≤ a)
    (heq : P s = (5 * s - 1) / 11) (hred : ∃ c ∈ x7ReduceCells, c.Mem a s)
    (D : PackingPrefix U S P a (s - 3 * a)) (hf : (5 * s - 1) / 11 - a ≤ P (s - 3 * a)) :
    (D.d = 1 ∧ D.k = 1) ∨ (D.d = 1 ∧ D.k = 3) ∨ (D.d = 1 ∧ D.k = 4) ∨
      (D.d = 4 ∧ D.k = 1 ∧ D.r ≠ 0) := by
  obtain ⟨c, hc, hm⟩ := hred
  have h := belowLine_sound (List.all_eq_true.mp width_five_ok c hc) hm
  norm_num [Line.val] at h
  have hline : 11 * a < 14 * s - 5 := by linarith only [h]
  have hp : 0 < P (s - 3 * a) := by linarith only [hline, hs₁, hf]
  have hprod : D.d * D.k ≤ 4 := by
    by_contra! hgt
    have h₅ : (5 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith only [D.span, D.b_le, hline, hf, mul_le_mul_of_nonneg_right h₅ hp.le]
  have h₉ := packing_nine hP h420 hs₁ hline D hf
  have h₂ := packing_two hP h420 hcap hs₁ ha heq hline D hf
  have hd₀ := D.d_pos
  have hk₀ := D.k_pos
  have hd₄ := (Nat.le_mul_of_pos_right D.d hk₀).trans hprod
  have hdk : D.d = 1 ∨ D.d = 2 ∨ D.d = 3 ∨ D.d = 4 := by omega
  rcases hdk with hd | hd | hd | hd
  · rw [hd, one_mul] at hprod
    have hk : D.k ≠ 2 := fun he => h₉ (.inl ⟨hd, he⟩)
    omega
  · rw [hd] at hprod
    exact (h₂ hd (by omega)).elim
  · rw [hd] at hprod
    exact (h₉ (.inr (.inl ⟨hd, by omega⟩))).elim
  · rw [hd] at hprod
    have hk : D.k = 1 := by omega
    exact .inr (.inr (.inr ⟨hd, hk, fun hr => h₉ (.inr (.inr ⟨hd, hk, hr⟩))⟩))

end Erdos361.Reciprocal
