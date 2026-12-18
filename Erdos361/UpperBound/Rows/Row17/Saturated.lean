module

public import Erdos361.UpperBound.Rows.Row17.SaturatedPoint
import Erdos361.Certificates.Row17Saturated.Data7_012
import Erdos361.Certificates.Row17Saturated.Data7_014
import Erdos361.Certificates.Row17Saturated.Data7_025
import Erdos361.Certificates.Row17Saturated.Data7_045
import Erdos361.Certificates.Row17Saturated.Data9_0145
import Erdos361.Certificates.Row17Saturated.Data9_0147
import Erdos361.Certificates.Row17Saturated.Data9_0158
import Erdos361.Certificates.Row17Saturated.Data9_0178
import Erdos361.Certificates.Row17Saturated.Data9_0245
import Erdos361.Certificates.Row17Saturated.Data9_0247
import Erdos361.Certificates.Row17Saturated.Data9_0258
import Erdos361.Certificates.Row17Saturated.Data9_0278
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! # Orders seven and nine in the small-minimum range of Row 17 -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row17

open Shared Certificates.Row17Saturated

private def mulLabels {e : ℕ} (u : (ZMod e)ˣ) : ZMod e ≃+ ZMod e where
  toEquiv := u.mulLeft
  map_add' := mul_add _

private theorem units_seven : ∀ b : ZMod 7, b ≠ 0 →
    ∃ u : (ZMod 7)ˣ, (u : ZMod 7) * 6 = b := by
  decide +kernel

private theorem units_nine : ∀ b : ZMod 9, b = 3 ∨ b = 6 →
    ∃ u : (ZMod 9)ˣ, (u : ZMod 9) * 3 = b := by
  decide +kernel

private theorem normalize_support {e : ℕ} {b j : ZMod e} (C : Finset (ZMod e))
    (f : ZMod e ≃+ ZMod e) (hj : f j = b) (hzero : 0 ∈ C) (hmiss : b ∉ C + C) :
    ∃ D : Finset (ZMod e), (∀ c, c ∈ D ↔ f c ∈ C) ∧ 0 ∈ D ∧ D.card = C.card ∧ j ∉ D + D := by
  classical
  let D := C.map f.symm.toEmbedding
  have hD (c : ZMod e) : c ∈ D ↔ f c ∈ C := by
    constructor
    · intro hc
      obtain ⟨r, hr, hrc⟩ := Finset.mem_map.mp hc
      change f.symm r = c at hrc
      simpa [← hrc] using hr
    · intro hc
      exact Finset.mem_map.mpr ⟨f c, hc, f.symm_apply_apply c⟩
  refine ⟨D, hD, (hD 0).mpr (by simpa using hzero), Finset.card_map _, ?_⟩
  intro h
  obtain ⟨r, hr, s, hs, hrs⟩ := Finset.mem_add.mp h
  exact hmiss (Finset.mem_add.mpr ⟨f r, (hD _).mp hr, f s, (hD _).mp hs,
    by rw [← map_add, hrs, hj]⟩)

private theorem target_nine {n : ℕ} (h₃ : 3 ∣ n) (h₉ : (n : ZMod 9) ≠ 0) :
    (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
  have hmod₃ := Nat.mod_eq_zero_of_dvd h₃
  have hmod₉ : n % 9 ≠ 0 := fun h => h₉ ((ZMod.natCast_eq_zero_iff n 9).mpr (Nat.dvd_of_mod_eq_zero h))
  have h : n % 9 = 3 ∨ n % 9 = 6 := by omega
  rw [← ZMod.natCast_mod n 9]
  rcases h with h | h <;> simp [h]

/-- Small saturated reverse pairs yield the Row 17 bound throughout the cutoff interval. -/
theorem saturated_small_order_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs₀ : 1 / 3 ≤ s) (hs₁ : s ≤ 1 / 2) (he : e = 7 ∨ e = 9)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hzero : 0 ∈ C) (hcard : 2 * C.card + 1 = e)
    (hmiss : b ∉ C + C) (htail : ∀ c ∈ C, LabelTail U S e c (1 / 2)) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  have hb0 : b ≠ 0 := by
    intro h
    apply hmiss
    rw [h]
    exact Finset.mem_add.mpr ⟨0, hzero, 0, hzero, by simp⟩
  rcases he with rfl | rfl
  · obtain ⟨u, hu⟩ := units_seven b hb0
    let f := mulLabels u
    have hj : f 6 = b := hu
    have hbn : ∀ᶠ n : ℕ in U, (n : ZMod 7) = f 6 := by simpa only [hj] using hb
    obtain ⟨D, hD, hD₀, hDcard, hDmiss⟩ := normalize_support C f hj hzero hmiss
    rcases support_cover_seven D hD₀ (by omega) hDmiss with h | h | h | h
    · apply saturated_context_profile (ctx := Data7_012.ctx) hP hs₀ hs₁ (by decide)
        Data7_012.context_facts Data7_012.table_ok f hbn
      have heq : D = supportSet Data7_012.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 7) (ZMod.decidableEq 7) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
    · apply saturated_context_profile (ctx := Data7_014.ctx) hP hs₀ hs₁ (by decide)
        Data7_014.context_facts Data7_014.table_ok f hbn
      have heq : D = supportSet Data7_014.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 7) (ZMod.decidableEq 7) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
    · apply saturated_context_profile (ctx := Data7_025.ctx) hP hs₀ hs₁ (by decide)
        Data7_025.context_facts Data7_025.table_ok f hbn
      have heq : D = supportSet Data7_025.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 7) (ZMod.decidableEq 7) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
    · apply saturated_context_profile (ctx := Data7_045.ctx) hP hs₀ hs₁ (by decide)
        Data7_045.context_facts Data7_045.table_ok f hbn
      have heq : D = supportSet Data7_045.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 7) (ZMod.decidableEq 7) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
  · obtain ⟨n, hbn, hn60⟩ := (hb.and h60).exists
    have hb' : b = 3 ∨ b = 6 := by
      rw [← hbn]
      exact target_nine ((by decide : 3 ∣ 60).trans hn60) (by rwa [hbn])
    obtain ⟨u, hu⟩ := units_nine b hb'
    let f := mulLabels u
    have hj : f 3 = b := hu
    have hbn : ∀ᶠ n : ℕ in U, (n : ZMod 9) = f 3 := by simpa only [hj] using hb
    obtain ⟨D, hD, hD₀, hDcard, hDmiss⟩ := normalize_support C f hj hzero hmiss
    rcases support_cover_nine D hD₀ (by omega) hDmiss with h | h | h | h | h | h | h | h
    · apply saturated_context_profile (ctx := Data9_0145.ctx) hP hs₀ hs₁ (by decide)
        Data9_0145.context_facts Data9_0145.table_ok f hbn
      have heq : D = supportSet Data9_0145.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 9) (ZMod.decidableEq 9) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
    · apply saturated_context_profile (ctx := Data9_0147.ctx) hP hs₀ hs₁ (by decide)
        Data9_0147.context_facts Data9_0147.table_ok f hbn
      have heq : D = supportSet Data9_0147.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 9) (ZMod.decidableEq 9) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
    · apply saturated_context_profile (ctx := Data9_0158.ctx) hP hs₀ hs₁ (by decide)
        Data9_0158.context_facts Data9_0158.table_ok f hbn
      have heq : D = supportSet Data9_0158.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 9) (ZMod.decidableEq 9) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
    · apply saturated_context_profile (ctx := Data9_0178.ctx) hP hs₀ hs₁ (by decide)
        Data9_0178.context_facts Data9_0178.table_ok f hbn
      have heq : D = supportSet Data9_0178.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 9) (ZMod.decidableEq 9) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
    · apply saturated_context_profile (ctx := Data9_0245.ctx) hP hs₀ hs₁ (by decide)
        Data9_0245.context_facts Data9_0245.table_ok f hbn
      have heq : D = supportSet Data9_0245.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 9) (ZMod.decidableEq 9) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
    · apply saturated_context_profile (ctx := Data9_0247.ctx) hP hs₀ hs₁ (by decide)
        Data9_0247.context_facts Data9_0247.table_ok f hbn
      have heq : D = supportSet Data9_0247.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 9) (ZMod.decidableEq 9) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
    · apply saturated_context_profile (ctx := Data9_0258.ctx) hP hs₀ hs₁ (by decide)
        Data9_0258.context_facts Data9_0258.table_ok f hbn
      have heq : D = supportSet Data9_0258.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 9) (ZMod.decidableEq 9) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))
    · apply saturated_context_profile (ctx := Data9_0278.ctx) hP hs₀ hs₁ (by decide)
        Data9_0278.context_facts Data9_0278.table_ok f hbn
      have heq : D = supportSet Data9_0278.ctx := h.trans (by
        exact @of_decide_eq_true _ (@Finset.decidableEq (ZMod 9) (ZMod.decidableEq 9) _ _) rfl)
      exact fun c hc => htail _ ((hD c).mp (heq.symm ▸ hc))

end Erdos361.Row17
