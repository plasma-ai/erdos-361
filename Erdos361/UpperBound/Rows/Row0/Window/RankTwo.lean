module

public import Erdos361.UpperBound.Rows.Row0.Window.RankTwoCover
import Erdos361.UpperBound.Rows.Row0.Window.RankTwoCost
import Erdos361.UpperBound.Anchors.A1.SixTails
import Mathlib.Tactic.Linarith

/-! # The rank-two half-fiber estimate -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- The short word fits the pair budget or the paired tails cover it directly. -/
theorem half_zero_of_rank_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y z : ℝ} {x T : ℕ → ℕ} {e g h : ℕ} [NeZero e] {B : Finset (ZMod e)}
    {b : ZMod e} (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45)
    (hg : 0 < g) (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hy : IsActualPeriod U S x Y) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) (hlarge : Y / h < z)
    (hrank : h * B.card + 2 ≤ e + h) (hcard : B.card = 2) (hzero : 0 ∈ B)
    (he₈ : 8 ≤ e) (hY : 11 / 1000 ≤ Y) (hs : e < h * B.card)
    (hgrow : h * B.card ≤ (h • B).card + (h - 1)) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  let j := e / 2 - 1
  have htwo : e < 2 * h := by rw [hcard] at hs; omega
  have hcov := wordCover_two (j := j) he₈ rfl hcard hzero htwo hgrow b
  by_cases hfit : 4 * j ≤ 3 * h
  · have hmain (K : ℕ) := half_zero_of_affine_cover (K := K) hP hdiv hexcess ha₁ ha₂ hg hgx hy he hT hz hfix hb
      ht hbudget hlarge hrank
    by_cases hshort : 3 * h ≤ 2 * e
    · refine hmain (K := j - 2) (by omega) (affine_of_word ?_ ?_)
      · rwa [Nat.sub_add_cancel (show 2 ≤ j by omega)]
      · exact fun _ _ => Or.inr (Or.inr (by rw [hcard]; omega))
    · refine hmain (K := j - 1) (by omega) (affine_of_word_zero ?_ hzero ?_)
      · rwa [Nat.sub_add_cancel (show 1 ≤ j by omega)]
      · intro α
        by_cases ha : α = 0
        · exact Or.inr (Or.inl ha)
        exact Or.inl ha
  have hhr : h + 2 ≤ e := by rw [hcard] at hrank; omega
  obtain ⟨hlen, hcost⟩ := rank_two_cost (j := j) he₈ rfl htwo hhr (by omega) hY hbudget hlarge
  have hsum : 2 * (j / 2) + (j - 2 * (j / 2)) = j := by omega
  have htail := A1.pair_tail (m := j / 2) (q := j - 2 * (j / 2)) (H₀ := 23 / 30)
    he hP.le_atTop hT hy.tendsto hz hfix
    (by rw [hcard]; push_cast; exact hlen) (by rw [hsum, hcard]; push_cast; exact hcost)
  rw [hsum] at htail
  obtain ⟨u, v, hu, hw⟩ := hcov
  filter_upwards [hb, htail, hP.omits, no_affine_half_interval hP hdiv hexcess ha₁ ha₂ hg hgx]
    with n hbn htailN hn hprefix
  obtain ⟨r, hr, hval⟩ := hprefix u v hu
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
  have hc' : c ∈ S n ∧ c ≤ ⌊(7 / 30 : ℝ) * n⌋₊ := by
    rcases Finset.mem_insert.mp hc with rfl | h
    · exact ⟨zero_mem _, Nat.zero_le _⟩
    exact ⟨(mem_positivePrefix.mp h).2.2, (mem_positivePrefix.mp h).2.1⟩
  have hcR : (c : ℝ) ≤ 7 / 30 * n :=
    (Nat.cast_le.mpr hc'.2).trans (Nat.floor_le (by positivity))
  have hcn : c ≤ n := by exact_mod_cast (show (c : ℝ) ≤ n by linarith)
  have hmem := htailN (n - c) (by rw [Nat.cast_sub hcn, hbn]; exact hw _ hval)
    (by rw [Nat.cast_sub hcn]; linarith)
  exact (hn (by simpa only [Nat.sub_add_cancel hcn] using add_mem hmem hc'.1)).elim

end Erdos361.Row0
