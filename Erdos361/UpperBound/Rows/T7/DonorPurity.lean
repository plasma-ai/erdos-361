module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The purity height of a triple above a donor

A donor of positive difference step less than eight rules out saturation of a triple when the
donor ends at or below the triple's purity height.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.T7

open Shared

/-- A donor below the purity height with difference step in `[1, 7]) rules out saturation. -/
theorem triple_le_of_donorStep {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y b : ℝ} {y q : ℕ → ℕ} {X : ℕ → Finset ℕ} {d : ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hy : IsActualPeriod U S y Y) (hd₀ : 0 < d) (hd₈ : d < 8) (hb : b < 1)
    (hq : Tendsto (fun n => (q n : ℝ) / n) U (𝓝 b))
    (hX : ∀ᶠ n in U, leastPositive (S n) ∈ X n ∧
      (∀ z ∈ X n, z ∈ S n ∧ z ≤ q n) ∧ differenceStep (X n) (leastPositive (S n)) = d)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (hbudget : ∑ i, t i ≤ 1 + Y)
    (hlo : b ≤ 1 - ∑ i, t i + 2 * Y) :
    ∑ i, windowMass P Y (t i) ≤ Y := by
  by_contra! hgt
  let δ := (∑ i, windowMass P Y (t i)) - Y
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hmass : ∑ i, windowMass P Y (t i) = Y + δ := by dsimp only [δ]; ring
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y Y (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hP.le_atTop) (by linarith [hy.pos]) ht hbudget
  obtain ⟨e, -, -, θ, he, -, hθ, -, ⟨-, he₈⟩, -, -, -, hpure⟩ :=
    saturatedTriple U S P a y Y δ t T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hmass hδ
  let H : ℝ := 1 - ∑ i, t i + 2 * Y + e * δ
  have hbH : b < H := by
    dsimp only [H]
    linarith only [hlo, mul_pos (Nat.cast_pos.mpr he : (0 : ℝ) < e) hδ]
  have hgap : Tendsto (fun n => H - θ n / n - (q n : ℝ) / n) U (𝓝 (H - 0 - b)) :=
    (tendsto_const_nhds.sub hθ).sub hq
  have hpositive : 0 < H - 0 - b := by linarith only [hbH]
  have hn_pos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, hn₀, hgapn, hqn, hpn, hXn⟩ :=
    (hn_pos.and ((hgap.eventually (lt_mem_nhds hpositive)).and
      ((hq.eventually (gt_mem_nhds hb)).and (hpure.and hX)))).exists
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hgapn : 0 < H - θ n / n - (q n : ℝ) / n := hgapn
  have hqn : (q n : ℝ) / n < 1 := hqn
  have hqH : (q n : ℝ) < H * n - θ n := by
    have h := mul_lt_mul_of_pos_right hgapn hn
    rw [zero_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne'] at h
    linarith only [h]
  have hqn' : q n ≤ n := by
    exact_mod_cast ((div_lt_one hn).mp hqn).le
  have hdiv (z : ℕ) (hz : z ∈ X n) : e ∣ z := by
    rw [← ZMod.natCast_eq_zero_iff]
    by_contra hneq
    obtain ⟨hzS, hzq⟩ := hXn.2.1 z hz
    have hzH : H * n - θ n < (z : ℝ) := hpn z hzS (hzq.trans hqn') hneq
    exact (hqH.trans hzH).not_ge (Nat.cast_le.mpr hzq)
  have hstep : e ∣ differenceStep (X n) (leastPositive (S n)) :=
    Finset.dvd_gcd fun z hz => Nat.dvd_sub (hdiv z hz) (hdiv _ hXn.1)
  rw [hXn.2.2] at hstep
  exact hd₈.not_ge (he₈.trans (Nat.le_of_dvd hd₀ hstep))

end Erdos361.T7
