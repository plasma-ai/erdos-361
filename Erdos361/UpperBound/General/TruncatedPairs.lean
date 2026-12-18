module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.SaturatedPair
import Mathlib.Tactic.Linarith

/-! # Truncated pair caps from saturated-window ceilings -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

/-- **Analytic reduction.** A verified prefix ceiling for every saturated pair at the local
height `C` rules out excess over the half-period cap. The ceiling may use the two individual
supports, holes, and their physical cutoffs. -/
theorem truncatedPairCap_of_saturatedWindowCeilings {l : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y s B C : ℝ} {y : ℕ → ℕ} (hP : StandingProfile l S P a)
    (heven : ∀ᶠ n : ℕ in l, Even n) (hy : IsActualPeriod l S y Y)
    (hbudget : C + 3 * Y / 2 ≤ (1 + Y) / 2) (hB : B < P s)
    (hceiling : ∀ (u v : ℝ) (e : ℕ) (b : ZMod e) (U' V' : Finset (ZMod e)) (U V : ℕ → ℕ),
      a < u → u ≤ v → u + v ≤ C + 3 * Y / 2 → 0 < e → Odd e → b ≠ 0 →
      0 ∈ U' → U' ⊆ V' → b ∉ (U' + V') + (U' + V') → 2 * (U' + V').card + 1 = e →
      Tendsto (fun n => (U n : ℝ) / n) l (𝓝 u) → Tendsto (fun n => (V n : ℝ) / n) l (𝓝 v) →
      (∀ᶠ n : ℕ in l, (n : ZMod e) = b ∧ SaturatedWindowPair (S n) n (y n) (U n) (V n) e U' V') →
      (∀ c ∈ U' + V', LabelTail l S e c C) → P s ≤ B)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (htotal : u + v ≤ C + 3 * Y / 2) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  by_contra! hexcess
  let δ := windowMass P Y u + windowMass P Y v - Y / 2
  have hδ : 0 < δ := sub_pos.mpr hexcess
  have hmass : windowMass P Y u + windowMass P Y v = Y / 2 + δ := by dsimp [δ]; linarith
  obtain ⟨e, b, U', V', U, V, θ, hmin, he, heOdd, _, hb, hzero, hsub, hmiss, _, hrank,
    hU, hV, hθ, hsaturated⟩ := saturatedWindowPair_profile hP heven hy hu huv
      (by linarith only [htotal, hbudget]) hmass hδ
  apply hB.not_ge
  refine hceiling u v e b U' V' U V hmin huv htotal he heOdd hb hzero hsub hmiss hrank
    hU hV (hsaturated.mono fun _ hn => ⟨hn.1, hn.2.1⟩) (fun c hc => ?_)
  apply labelTail_of_error hP.le_atTop hθ
  filter_upwards [hsaturated] with n hn
  intro z hz hcut
  have hineq : (u + v - 3 * Y / 2) * n ≤ C * n :=
    mul_le_mul_of_nonneg_right (by linarith only [htotal]) (Nat.cast_nonneg n)
  exact hn.2.2 z (hz.symm ▸ hc) (by linarith only [hcut, hineq])

end Erdos361
