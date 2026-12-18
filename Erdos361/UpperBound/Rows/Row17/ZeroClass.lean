module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.Windows
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaling and reflection in the zero class -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row17

open Shared

/-- Multiplication by the label order as an additive homomorphism. -/
def scaleHom (e : ℕ) : ℕ →+ ℕ where
  toFun k := e * k
  map_zero' := Nat.mul_zero _
  map_add' := Nat.mul_add _

/-- The quotient prefix counts precisely the positive zero-class members. -/
theorem card_scaled_zero {S : AddSubmonoid ℕ} {E e : ℕ} (he : 0 < e) :
    semigroupPrefixCard (S.comap (scaleHom e)) (E / e) = (labelMembers S E e 0).card := by
  classical
  unfold semigroupPrefixCard
  apply Finset.card_bij (fun j _ => e * j)
  · intro j hj
    obtain ⟨hj, hjS⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj₀, hjE⟩ := Finset.mem_Icc.mp hj
    change e * j ∈ S at hjS
    exact mem_labelMembers.mpr ⟨Nat.mul_pos he hj₀, Nat.mul_comm j e ▸
      (Nat.le_div_iff_mul_le he).mp hjE, hjS, by simp⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left he hij
  · intro z hz
    obtain ⟨hz₀, hzE, hzS, hze⟩ := mem_labelMembers.mp hz
    have hdvd := (ZMod.natCast_eq_zero_iff z e).mp hze
    have hmul : e * (z / e) = z := by rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
    refine ⟨z / e, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by have := Nat.div_pos (Nat.le_of_dvd hz₀ hdvd) he; omega, Nat.div_le_div_right hzE⟩, ?_⟩,
      hmul⟩
    change e * (z / e) ∈ S
    rwa [hmul]

/-- The zero-label mass counts the profile of the submonoid scaled by the order. -/
theorem scaledZero_profile {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {R : ℝ → ℝ}
    {s : ℝ} {e : ℕ} {μ lam : ZMod e → ℝ} (he : 0 < e)
    (hL : LabelProfile l S s e μ lam) (hR : IsProfile l (fun n => (S n).comap (scaleHom e)) R) :
    μ 0 = e * R (s / e) := by
  apply tendsto_nhds_unique (hL.mass 0)
  refine ((hR.tendsto (s / e)).const_mul (e : ℝ)).congr fun n => ?_
  rw [prefixDensity, ← mul_div_assoc, show (s / (e : ℝ)) * n = (s * n) / e by ring,
    Nat.floor_div_natCast, card_scaled_zero he]

/-- An omitted multiple of the order with signed limiting height `W` reflects
against the zero fiber. The bound also holds for signed heights outside the prefix. -/
theorem zeroClass_reflection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {s W : ℝ} {e : ℕ} {μ lam : ZMod e → ℝ} {v : ℕ → ℤ}
    (hU : (U : Filter ℕ) ≤ atTop) (he : 0 < e) (hs : 0 ≤ s)
    (hL : LabelProfile U S s e μ lam)
    (homit : ∀ᶠ n in U, ¬ MemInt (S n) (v n) ∧ (e : ℤ) ∣ v n)
    (hV : Tendsto (fun n => (v n : ℝ) / n) U (𝓝 W)) :
    μ 0 ≤ max (W / 2) (s - W / 2) := by
  let Q := fun n => (S n).comap (scaleHom e)
  let w : ℕ → ℤ := fun n => v n / e
  have hve : ∀ᶠ n in U, (e : ℤ) * w n = v n := by
    filter_upwards [homit] with n hn
    dsimp only [w]
    rw [mul_comm, Int.ediv_mul_cancel hn.2]
  have hwOmit : ∀ᶠ n in U, ¬ MemInt (Q n) (w n) := by
    filter_upwards [hve, homit] with n heq hn
    rintro ⟨j, hj, hwj⟩
    apply hn.1
    change e * j ∈ S n at hj
    refine ⟨e * j, hj, ?_⟩
    push_cast
    rw [hwj, heq]
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hW : Tendsto (fun n => (w n : ℝ) / n) U (𝓝 (2 * (W / (2 * e)))) := by
    have hh := hV.div_const (e : ℝ)
    rw [show W / (e : ℝ) = 2 * (W / (2 * e)) by field_simp] at hh
    refine hh.congr' ?_
    filter_upwards [hve] with n hn
    have hn' : (e : ℝ) * (w n : ℝ) = (v n : ℝ) := by exact_mod_cast hn
    rw [← hn', mul_div_assoc]
    field_simp
  obtain ⟨R, hR⟩ := exists_isProfile U hU Q
  have href := reflectedShell hR (t := 0) (s := s / e) (c := W / (2 * e)) le_rfl
    (div_nonneg hs he'.le) (fun _ _ => pairCountOmittedLimit hR hwOmit hW)
  rw [profile_of_nonpos hR le_rfl, sub_zero] at href
  rw [scaledZero_profile he hL hR]
  rcases le_max_iff.mp href with h' | h'
  · apply le_max_of_le_left
    have hh : (e : ℝ) * (W / (2 * e)) = W / 2 := by field_simp
    exact (mul_le_mul_of_nonneg_left (by simpa using h') he'.le).trans_eq hh
  · apply le_max_of_le_right
    have hh : (e : ℝ) * (s / e - W / (2 * e)) = s - W / 2 := by field_simp
    exact (mul_le_mul_of_nonneg_left h' he'.le).trans_eq hh

end Erdos361.Row17
