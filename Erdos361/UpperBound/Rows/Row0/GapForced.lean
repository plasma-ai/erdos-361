module

public import Erdos361.UpperBound.Rows.Row0.GapWord
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Rows.Row24.Triple
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # A forced word with bounded holes in each nonzero fiber -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- If each nonzero fiber has at most `d n/e + o(n)` holes and `d<a/2`,
lowering the cutoff by just under `(a/2-d)n` leaves these fibers half full.
A forced target word must then cost at least one. -/
theorem forced_word_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x T : ℕ → ℕ} {f : ℕ → ℝ} {a t d : ℝ} {e H : ℕ} {B : Finset (ZMod e)} {b : ZMod e}
    {a₀ : ℝ} (hP : StandingProfile U S P a₀) (hy : IsActualPeriod U S x a) (he : 0 < e) (hH : 0 < H)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (ht : a ≤ t) (hd₀ : 0 ≤ d)
    (hd : d < a / 2) (hf : Tendsto (fun n => f n / n) U (𝓝 d))
    (hholes : ∀ c ∈ B, c ≠ 0 → ∀ᶠ n in U, (e : ℝ) * windowHoles (S n) (x n) e (T n) c ≤ f n)
    (hdvd : ∀ᶠ n in U, e ∣ x n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (h0 : 0 ∈ B) (hmiss : b ∉ B) (hhit : b ∈ H • B) : 1 ≤ H * (t - a + d) := by
  classical
  by_contra! hsmall
  have hHR : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hchoice : max 0 (t - a / 2 - 1 / H) < a / 2 - d := by
    apply max_lt (by linarith)
    have hc : t - a + d < 1 / H := (lt_div_iff₀ hHR).mpr (by linarith)
    linarith
  obtain ⟨δ, hlo, hhi⟩ := exists_between hchoice
  have hδ : 0 < δ := (le_max_left _ _).trans_lt hlo
  have hδt : δ < t := by linarith [hy.pos]
  let K := fun n : ℕ => ⌊δ * n⌋₊
  have hK : Tendsto (fun n => (K n : ℝ) / n) U (𝓝 δ) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall fun n => Shared.abs_floor_sub_le hδ.le n)
  have hKT := A1.eventually_lt_of_tendsto hP.le_atTop hK hT hδt
  have hcut : Tendsto (fun n => ((T n - K n : ℕ) : ℝ) / n) U (𝓝 (t - δ)) := by
    apply (hT.sub hK).congr'
    filter_upwards [hKT] with n hn
    rw [Nat.cast_sub (Nat.cast_le.mp hn.le), sub_div]
  have he₀ := (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  have hgate : ∀ᶠ n in U, 2 * (f n + (K n : ℝ) + e) < x n := by
    apply A1.eventually_lt_of_tendsto hP.le_atTop _ hy.tendsto (show 2 * (d + δ + 0) < a by linarith)
    simpa only [mul_div_assoc, add_div] using (((hf.add hK).add he₀).const_mul 2)
  have hhalf (c : ZMod e) (hc : c ∈ B) (hc₀ : c ≠ 0) :
      ∀ᶠ n in U, x n / e < 2 * (windowFiber (S n) (x n) e (T n - K n) c).card := by
    filter_upwards [hgate, hdvd, hholes c hc hc₀] with n hg hn hhole
    have hs := Row24.card_windowFiber_le_sub (S := S n) (x := x n) (T := T n) he (K n) c
    have hcF := Shared.card_windowFiber_le_div (S := S n) he hn (T n) c
    have hsum : windowHoles (S n) (x n) e (T n) c +
        (windowFiber (S n) (x n) e (T n) c).card = x n / e := Nat.sub_add_cancel hcF
    have heq := congrArg (e * ·) hsum
    rw [Nat.mul_add, Nat.mul_div_cancel' hn] at heq
    have heq' : (e : ℝ) * windowHoles (S n) (x n) e (T n) c +
        e * ((windowFiber (S n) (x n) e (T n) c).card : ℝ) = x n := by exact_mod_cast heq
    have hs' : (e : ℝ) * (windowFiber (S n) (x n) e (T n) c).card ≤
        e * ((windowFiber (S n) (x n) e (T n - K n) c).card : ℝ) + K n + e := by exact_mod_cast hs
    have hstrict : x n < e * (2 * (windowFiber (S n) (x n) e (T n - K n) c).card) := by
      exact_mod_cast (show (x n : ℝ) < e * (2 * ((windowFiber (S n) (x n) e (T n - K n) c).card : ℝ)) by
        nlinarith only [hg, hhole, heq', hs'])
    exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_div_cancel' hn).trans_lt hstrict)
  have htail := word_tail_of_half_fibers hP.le_atTop he hy hcut (by linarith) hdvd h0 hmiss hhalf hhit
  have hl := one_le_of_labelTail_target hP hb htail
  have htδ : t - δ - a / 2 < 1 / H := by linarith [(le_max_right _ _).trans_lt hlo]
  exact (not_lt_of_ge hl) (by linarith [(lt_div_iff₀ hHR).mp htδ])

end Erdos361.Row0
