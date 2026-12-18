module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # A half-full window leaves no room for a third positive slot -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared
open OpenMathAgents (sumFinset)

theorem quarter_bridge_half_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t v : ℝ} (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n)
    (ha : 0 < a) (ht : 0 ≤ t) (hv : 0 ≤ v) (hbudget : 2 * t + v ≤ 1 + a)
    (hm : a / 2 ≤ windowMass P a t) : windowMass P a v ≤ 0 := by
  classical
  by_contra! hΔ
  let tv : Fin 3 → ℝ := ![v, t, t]
  let δ := windowMass P a v + 2 * windowMass P a t - a
  have hpos : 0 < δ := by unfold δ; linarith
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, hTlim, hbud, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hx hone (by linarith) (fun i => by fin_cases i <;> simp [tv] <;> linarith)
    (by simp [tv, Fin.sum_univ_three]; linarith)
  obtain ⟨e, b, A, _, he, _, _, hev', _, ⟨hA0, hAcard, hsumA, hnestA⟩, ⟨_, hZA⟩, _, _⟩ :=
    T3.saturatedTriple 2 U S P a _ a δ tv T hP hev hx hTlim hbud
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by simp [tv, Fin.sum_univ_three, δ]; ring) hpos
  have hA12 : A 1 = A 2 := (hnestA 1 2 le_rfl).antisymm (hnestA 2 1 le_rfl)
  have hcard : e ≤ 2 * (A 1).card := by
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have ht' : windowMass P a t ≤ (A 1).card * a / e := hZA 1
    rw [le_div_iff₀ he'] at ht'
    have : (e : ℝ) * a ≤ 2 * ((A 1).card : ℝ) * a := by
      linarith [mul_le_mul_of_nonneg_right hm he'.le]
    exact_mod_cast (le_of_mul_le_mul_right this ha)
  have ha₀ : 0 < (A 0).card := Finset.card_pos.mpr ⟨0, hA0 0⟩
  rw [Fin.sum_univ_three, ← hA12] at hAcard
  have hbC : b ∉ A 1 + A 1 := by
    intro hb
    obtain ⟨c₁, hc₁, c₂, hc₂, hc⟩ := Finset.mem_add.mp hb
    have : b ∈ sumFinset A := (OpenMathAgents.mem_sumFinset_iff A b).mpr
      ⟨![0, c₁, c₂], fun i => by fin_cases i; exacts [hA0 0, hc₁, hA12 ▸ hc₂],
        by simp [Fin.sum_univ_three, hc]⟩
    exact (hsumA b).mp this rfl
  let : NeZero e := ⟨he.ne'⟩
  obtain ⟨n, hn, hdn⟩ := (hev'.and hev).exists
  have := (halfWordZMod e n (A 1) (by rw [hn.2.1]; exact hbC)).2 ⟨(A 1).card, by omega⟩
    (even_iff_two_dvd.mpr hdn)
  omega

end Erdos361.Reciprocal
