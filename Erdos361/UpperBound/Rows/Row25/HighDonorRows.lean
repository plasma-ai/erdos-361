module

public import Erdos361.Certificates.Row25High.Donor
public import Erdos361.UpperBound.Rows.Row25.HighDonors
import Erdos361.UpperBound.Rows.Row25.HighPureRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Soundness of the checked donor span rows in High -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared
open Certificates.Row25High

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The donor span is bounded by the checked maximum of its affine host. -/
theorem high_span_le {c : Cell} (hc : c.Contains s a)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi) (i : ℕ) :
    s - (i : ℝ) * a - a ≤ (c.spanBound i : ℝ) := by
  have h := Cell.le_maxAt (f := ⟨1, -((i : ℚ) + 1), 0⟩) hc hz₀ hz₁
  push_cast [Affine.val] at h
  unfold Cell.spanBound
  linarith only [h]

private theorem high_scaleLo_le {c : Cell} (hc : c.Contains s a) (hz₀ : (0 : ℝ) ≤ c.zLo) :
    (c.scaleLo : ℝ) ≤ a := by
  rw [Cell.scaleLo, Rat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hc.1 hz₀).trans hc.2.2.1

private theorem high_donorRow_holds {W Q C : ℚ} {b p : ℝ} {strict : Bool} :
    (donorRow W Q C strict).Holds ![b, p] ↔
      (W : ℝ) * b + (Q : ℝ) * p ≤ C ∧
        (strict = true → (W : ℝ) * b + (Q : ℝ) * p < C) := by
  simp [donorRow, Certificates.LevBranches.Row.Holds, Certificates.LevBranches.Row.lhs,
    Fin.sum_univ_two, signed_val]

private theorem high_first_arity {k d : ℕ} (hd : 0 < d) : 2 * k ≤ firstArity k d := by
  unfold firstArity
  have h₁ := Nat.div_add_mod (2 * k + d - 1) d
  have h₂ := Nat.mod_lt (2 * k + d - 1) hd
  rw [Nat.mul_comm d] at h₁
  omega

/-- A checked donor type bounds the prefix mass. -/
theorem high_donor_type_le (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    {c : Cell} (hc : c.Contains s a) (_ha : 0 < a)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi) {i d k : ℕ} {w : ℝ} {ρ : ZMod d}
    {cap : ℚ} (D : HighDonor U S P a (s - (i : ℝ) * a) w d k ρ)
    (hp : 0 < P (s - (i : ℝ) * a)) (hcheck : donorTypeOK c i d k cap = true) :
    P (s - (i : ℝ) * a) ≤ (cap : ℝ) := by
  let t := s - (i : ℝ) * a
  let p := P t
  change p ≤ (cap : ℝ)
  have hpack : (d : ℝ) * k * p ≤ w := D.packing
  have hspan : w ≤ (c.spanBound i : ℝ) := D.span_le.trans (high_span_le hc hz₀ hz₁ i)
  have hspan' : w ≤ (d : ℝ) * ((k : ℝ) + 1) * p := D.span_upper
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr D.step_pos
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr D.parameter_pos
  simp only [donorTypeOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcheck
  rcases hcheck with hpacked | ⟨q, -, hq⟩
  · have hpackedR := Rat.cast_le (K := ℝ).mpr hpacked
    push_cast at hpackedR
    exact le_of_mul_le_mul_left (hpack.trans (hspan.trans hpackedR)) (mul_pos hd hk)
  simp only [donorTargetOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hq
  obtain ⟨⟨hqd, hq0, hqend⟩, hall⟩ := hq
  let step := c.donorStride i d
  let first := firstArity k step
  have hstep : 0 < step := by
    dsimp [step, Cell.donorStride]
    split
    · decide
    · exact D.step_pos
  have hcompat (j : ℕ) : d ∣ first + j * step ∨ 2 * a < t := by
    by_cases h : c.strictAffineOK ⟨-1, (i : ℚ) + 2, 0⟩ = true
    · right
      have h' := Cell.affine_lt h hc hz₀ hz₁
      push_cast [Affine.val] at h'
      dsimp [t]
      linarith only [h']
    · left
      have heq : step = d := by simp [step, Cell.donorStride, h]
      simp only [first, firstArity, heq]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
  have hscaleHi := high_scale_le hc hz₁.le
  have hscaleLo := high_scaleLo_le hc hz₀.le
  have hlast : 1 / (q : ℝ) ≤ high_levLower a w p d k (first + 20 * step) := by
    have h₁ := Rat.cast_le (K := ℝ).mpr hqend
    push_cast at h₁
    have h₂ := mul_le_mul_of_nonneg_left hscaleLo (Nat.cast_nonneg (α := ℝ) (first + 20 * step))
    have hK : (1 : ℝ) ≤ k := by exact_mod_cast D.parameter_pos
    have h₃ := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ 2 * k by linarith)
      (show 0 ≤ (d : ℝ) * p from mul_nonneg hd.le hp.le)
    have h₄ : ((k : ℝ) + 1) * d * p ≤ 2 * w := by nlinarith only [h₃, hpack]
    have h₅ := mul_le_mul_of_nonneg_left h₄ hk.le
    simp only [high_levLower]
    push_cast at h₂ ⊢
    nlinarith only [h₁, h₂, h₅]
  obtain ⟨j, hj, hleft, hright⟩ := D.consecutive hP h4620 hq0 hqd
    (high_first_arity hstep) hcompat hlast
  by_contra! hcap
  have htest := hall j (List.mem_range.mpr (show j < 21 by omega))
  apply Certificates.LevBranches.infeasible_sound htest ![w, p]
  intro r hr
  simp only [List.cons_append, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | hr | hr
  · rw [donorLower, high_donorRow_holds]
    have hh := mul_le_mul_of_nonneg_left hscaleHi (Nat.cast_nonneg (α := ℝ) (first + j * step))
    simp only [high_levLower] at hleft
    dsimp only [first, step, p, t] at hleft hh ⊢
    push_cast at hleft hh ⊢
    exact ⟨by linarith only [hleft, hh], by simp⟩
  · by_cases hj₀ : j = 0
    · simp [hj₀] at hr
    · simp [hj₀] at hr
      subst r
      have hprev := hright (j - 1) (by omega)
      have hh := mul_le_mul_of_nonneg_left hscaleLo
        (Nat.cast_nonneg (α := ℝ) (first + (j - 1) * step))
      rw [donorUpper, high_donorRow_holds]
      simp only [high_levUpper] at hprev
      dsimp only [first, step, p, t] at hprev hh ⊢
      push_cast at hprev hh ⊢
      exact ⟨by linarith only [hprev, hh], by simp⟩
  · simp only [donorBase, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rw [high_donorRow_holds] <;> push_cast
    · exact ⟨by linarith only [hpack], by simp⟩
    · exact ⟨by linarith only [hspan'], by simp⟩
    · exact ⟨by linarith only [hspan], by simp⟩
    · exact ⟨by linarith only [hp], by simp⟩
    · exact ⟨by linarith only [hcap], fun _ => by linarith only [hcap]⟩

/-- Every small donor type is present in the list used by the checker. -/
theorem high_donor_type_mem {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 7) :
    (d, k) ∈ donorTypes := by
  have hd7 := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk7 := (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm] using hdk)
  simp only [donorTypes, List.mem_flatMap, List.mem_map]
  exact ⟨d, List.mem_range'_1.mpr ⟨hd, by omega⟩, k,
    List.mem_range'_1.mpr ⟨hk, by omega⟩, rfl⟩

/-- A checked donor row covers all its possible Lev types and the narrow case. -/
theorem high_donor_row (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    {c : Cell} (hc : c.Contains s a) (ha : 0 < a)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi) {i : ℕ} {cap : ℚ}
    (ht : a ≤ s - (i : ℝ) * a) (hcheck : donorOK c i cap = true) :
    P (s - (i : ℝ) * a) ≤ (cap : ℝ) := by
  simp only [donorOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  rcases high_donor hP ha ht (high_span_le hc hz₀ hz₁ i) with hlow | ⟨w, d, k, ρ, hp, hdk, D⟩
  · have hcap := Rat.cast_le (K := ℝ).mpr hcheck.1
    push_cast at hcap
    exact hlow.trans hcap
  · exact high_donor_type_le hP h4620 hc ha hz₀ hz₁ D hp
      (hcheck.2 (d, k) (high_donor_type_mem D.step_pos D.parameter_pos hdk))

end Erdos361.Row25
