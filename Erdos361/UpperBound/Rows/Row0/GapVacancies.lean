module

public import Erdos361.UpperBound.Rows.Row0.GapForced
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.General.ChargedFibers

/-! # Reserving the holes in the zero fiber -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- Reserve a known quantity of holes in the zero fiber. Every nonzero fiber
then has at most the remaining total, so each forced word has the stated cost. -/
theorem forced_cost_of_reserve {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x T : ℕ → ℕ} {v : ℕ → ℝ} {a t z fee : ℝ} {e : ℕ} {B : Finset (ZMod e)} {b : ZMod e}
    {a₀ : ℝ} (hP : StandingProfile U S P a₀) (hy : IsActualPeriod U S x a) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (ht : a ≤ t)
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (h0 : 0 ∈ B) (hmiss : b ∉ B)
    (hv : Tendsto (fun n => v n / n) U (𝓝 fee))
    (hreserve : ∀ᶠ n in U, v n ≤ (e : ℝ) * windowHoles (S n) (x n) e (T n) 0) :
    let D := (B.card : ℝ) * a - (e : ℝ) * z
    fee ≤ D ∧ ∀ {H : ℕ}, 0 < H → b ∈ H • B → D - fee < a / 2 →
      1 ≤ H * (t - a + D - fee) := by
  classical
  let W := fun n => windowHoles (S n) (x n) e (T n)
  let f := fun n => (e : ℝ) * (∑ c ∈ B, W n c : ℕ) - v n
  let D := (B.card : ℝ) * a - (e : ℝ) * z
  have hf : Tendsto (fun n => f n / n) U (𝓝 (D - fee)) := by
    simpa only [f, W, D, sub_div] using ((A1.tendsto_holes he hy.tendsto hz hfix).sub hv)
  have hsum (n : ℕ) : W n 0 + (∑ c ∈ B.erase 0, W n c) = ∑ c ∈ B, W n c :=
    Finset.add_sum_erase _ _ h0
  have hleft : ∀ᶠ n in U, (e : ℝ) * (∑ c ∈ B.erase 0, W n c : ℕ) ≤ f n := by
    filter_upwards [hreserve] with n hn
    change _ ≤ (e : ℝ) * (∑ c ∈ B, W n c : ℕ) - v n
    rw [← hsum, Nat.cast_add, mul_add]
    linarith
  have hd₀ : 0 ≤ D - fee := ge_of_tendsto hf (hleft.mono fun n hn =>
    div_nonneg ((by positivity : (0 : ℝ) ≤ e * (∑ c ∈ B.erase 0, W n c : ℕ)).trans hn)
      (Nat.cast_nonneg _))
  refine ⟨by dsimp [D] at hd₀ ⊢; linarith, ?_⟩
  intro H hH hhit hgate
  have hc (c : ZMod e) (hc : c ∈ B) (hc₀ : c ≠ 0) :
      ∀ᶠ n in U, (e : ℝ) * W n c ≤ f n := by
    filter_upwards [hleft] with n hn
    apply le_trans _ hn
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.single_le_sum (f := W n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hc₀, hc⟩)
  have h := forced_word_cost hP hy he hH hT ht hd₀ hgate hf hc
    (hfix.mono fun _ hn => hn.2.2.1) hb h0 hmiss hhit
  convert h using 1
  ring

/-- A zero fiber with at most half the available phases reserves half a period. -/
theorem half_period_le_zero_holes {S : AddSubmonoid ℕ} {x e T : ℕ} (hdvd : e ∣ x)
    (hhalf : 2 * (windowFiber S x e T 0).card ≤ x / e) :
    (x : ℝ) / 2 ≤ (e : ℝ) * windowHoles S x e T 0 := by
  have h : x / e ≤ 2 * windowHoles S x e T 0 := by unfold windowHoles; omega
  have hm := Nat.mul_le_mul_left e h
  rw [Nat.mul_div_cancel' hdvd] at hm
  have hm' : (x : ℝ) ≤ e * (2 * (windowHoles S x e T 0 : ℝ)) := by exact_mod_cast hm
  linarith

end Erdos361.Row0
