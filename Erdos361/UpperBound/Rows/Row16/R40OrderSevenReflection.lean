module

public import Erdos361.UpperBound.Rows.Row17.ZeroClass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disjoint reflection charges for the R40 order-seven branch -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row16

open Shared Row17

/-- The signed complement of repeated least representatives is an omitted multiple
of the label order. Its scale is valid even when the signed complement is negative. -/
theorem r40_pureOmitted {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e k : ℕ} {b r : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hmass : 0 < μ r) (hr : k • r = b) :
    ∃ v : ℕ → ℤ, (∀ᶠ n in U, ¬ MemInt (S n) (v n) ∧ (e : ℤ) ∣ v n) ∧
      Tendsto (fun n => (v n : ℝ) / n) U (𝓝 (1 - (k : ℝ) * lam r)) := by
  obtain ⟨m, hm, hmlim⟩ := hL.least r hmass
  let v : ℕ → ℤ := fun n => (n : ℤ) - (k : ℤ) * m n
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hb, hm, hP.omits] with n hbn hmn hn
    refine ⟨?_, ?_⟩
    · simpa [v, smul_eq_mul] using
        not_memInt_sub hn ((S n).nsmul_mem (mem_labelMembers.mp hmn.1).2.2.1 k)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have hclass := (mem_labelMembers.mp hmn.1).2.2.2
      change (((n : ℤ) - (k : ℤ) * m n : ℤ) : ZMod e) = 0
      push_cast
      rw [hbn, hclass, ← nsmul_eq_mul, hr, sub_self]
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hmlim.const_mul (k : ℝ))
    refine h.congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [v, sub_div, div_self hn', mul_div_assoc]

private theorem scaled_omission {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {e : ℕ} {v : ℕ → ℤ} {W : ℝ} (he : 0 < e)
    (homit : ∀ᶠ n in U, ¬ MemInt (S n) (v n) ∧ (e : ℤ) ∣ v n)
    (hW : Tendsto (fun n => (v n : ℝ) / n) U (𝓝 W)) :
    (∀ᶠ n in U, ¬ MemInt ((S n).comap (scaleHom e)) (v n / e)) ∧
      Tendsto (fun n => ((v n / (e : ℤ) : ℤ) : ℝ) / n) U (𝓝 (W / e)) := by
  have hdiv : ∀ᶠ n in U, (e : ℤ) * (v n / e) = v n := by
    filter_upwards [homit] with n hn
    rw [mul_comm, Int.ediv_mul_cancel hn.2]
  constructor
  · filter_upwards [homit, hdiv] with n hn hdivn
    rintro ⟨x, hx, hx'⟩
    apply hn.1
    refine ⟨e * x, hx, ?_⟩
    push_cast
    rw [hx', hdivn]
  · have he' : (e : ℝ) ≠ 0 := (Nat.cast_pos.mpr he).ne'
    refine (hW.div_const (e : ℝ)).congr' ?_
    filter_upwards [hdiv] with n hn
    have h : (e : ℝ) * ((v n / (e : ℤ) : ℤ) : ℝ) = (v n : ℝ) := by exact_mod_cast hn
    rw [← h, mul_div_assoc]
    field_simp

/-- Reflection at a low omitted multiple of scale `L` and a high omitted multiple
of scale `H` charges both missing widths when the intervals are disjoint. -/
theorem r40_zero_disjointCharges {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {s L H : ℝ} {e : ℕ} {μ lam : ZMod e → ℝ} {v w : ℕ → ℤ}
    (hU : (U : Filter ℕ) ≤ atTop) (he : 0 < e) (hL : LabelProfile U S s e μ lam)
    (hL₀ : 0 ≤ L) (hGap : L ≤ H - s) (hH : H ≤ 2 * s)
    (hv : ∀ᶠ n in U, ¬ MemInt (S n) (v n) ∧ (e : ℤ) ∣ v n)
    (hw : ∀ᶠ n in U, ¬ MemInt (S n) (w n) ∧ (e : ℤ) ∣ w n)
    (hV : Tendsto (fun n => (v n : ℝ) / n) U (𝓝 L))
    (hW : Tendsto (fun n => (w n : ℝ) / n) U (𝓝 H)) :
    μ 0 ≤ H / 2 - L / 2 := by
  let Q := fun n => (S n).comap (scaleHom e)
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  obtain ⟨R, hR⟩ := exists_isProfile U hU Q
  obtain ⟨hv', hV'⟩ := scaled_omission he hv hV
  obtain ⟨hw', hW'⟩ := scaled_omission he hw hW
  have hL' : L / (e : ℝ) = 2 * (L / (2 * e)) := by field_simp
  have hH' : H / (e : ℝ) = 2 * (H / (2 * e)) := by field_simp
  rw [hL'] at hV'
  rw [hH'] at hW'
  have hLo := pairCountOmittedLimit hR hv' hV' (α := 0) (β := L / (2 * e)) le_rfl (by positivity)
  simp only [profile_of_nonpos hR le_rfl, sub_zero] at hLo
  rw [← hL',
    show L / (e : ℝ) - L / (2 * e) = L / (2 * e) by rw [hL']; ring] at hLo
  have hHi := pairCountOmittedLimit hR hw' hW' (α := (H - s) / e) (β := H / (2 * e))
    (div_nonneg (by linarith) heR.le) (by
      have h : (H - s) / (e : ℝ) ≤ (H / 2) / e :=
        div_le_div_of_nonneg_right (by linarith) heR.le
      exact h.trans_eq (by ring))
  rw [← hH', show H / (e : ℝ) - (H - s) / e = s / e by ring,
    show H / (e : ℝ) - H / (2 * e) = H / (2 * e) by rw [hH']; ring] at hHi
  have hG := profile_sub_le hR (div_le_div_of_nonneg_right hGap heR.le)
  rw [scaledZero_profile he hL hR]
  have hsum : R (s / e) ≤ (H / 2 - L / 2) / e := by
    calc R (s / e) ≤ L / (2 * e) + ((H - s) / e - L / e) + (H / (2 * e) - (H - s) / e) := by
          linarith only [hLo, hHi, hG]
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hsum heR.le).trans_eq (by field_simp)

end Erdos361.Row16
