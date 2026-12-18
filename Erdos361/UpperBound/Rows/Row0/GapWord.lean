module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Anchors.HalfFullTail
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.OccupiedFiberCost
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # Target words built from half-full nonzero fibers -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- Two sufficiently large partial powers add to every label in the quotient. -/
theorem mem_add_power_of_growth {e k l : ℕ} [NeZero e] {B : Finset (ZMod e)}
    (hk : k * B.card ≤ (k • B).card + (k - 1))
    (hl : l * B.card ≤ (l • B).card + (l - 1))
    (hsize : e + (k - 1) + (l - 1) < k * B.card + l * B.card) (b : ZMod e) :
    b ∈ (k + l) • B := by
  obtain ⟨c, hc, d, hd, hcd⟩ := Shared.exists_add_eq_of_card_lt
    (A := k • B) (B := l • B) (by rw [ZMod.card]; omega) b
  rw [add_nsmul]
  exact Finset.mem_add.mpr ⟨c, hc, d, hd, hcd⟩

/-- For a target outside the support, a word of half-full nonzero labels gives
a tail at the number of slots times the cost of a half-full label. -/
theorem word_tail_of_half_fibers {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T : ℕ → ℕ} {Y t : ℝ} {e k : ℕ} {B : Finset (ZMod e)} {b : ZMod e}
    (hl : (U : Filter ℕ) ≤ atTop) (he : 0 < e) (hy : IsActualPeriod U S y Y)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (ht : Y / 2 ≤ t)
    (hdvd : ∀ᶠ n in U, e ∣ y n) (hzero : 0 ∈ B) (hmiss : b ∉ B)
    (hhalf : ∀ c ∈ B, c ≠ 0 →
      ∀ᶠ n in U, y n / e < 2 * (windowFiber (S n) (y n) e (T n) c).card)
    (hhit : b ∈ k • B) : LabelTail U S e b (k * (t - Y / 2)) := by
  classical
  let C := t - Y / 2
  have hC : 0 ≤ C := sub_nonneg.mpr ht
  have hraise {c : ZMod e} {u v : ℝ} (huv : u ≤ v) (h : LabelTail U S e c u) :
      LabelTail U S e c v := by
    intro ε hε
    filter_upwards [h ε hε] with n hn z hz hzn
    exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hzn)
  have hy₀ : ∀ᶠ n in U, 0 < y n ∧ y n ∈ S n :=
    (hy.tendsto.eventually (lt_mem_nhds hy.pos)).and hy.mem |>.mono fun n hn =>
      ⟨Nat.pos_of_ne_zero fun h => by have := hn.1; simp [h] at this, hn.2⟩
  have hrec (j : ℕ) : ∀ z ∈ j • B, z ∈ B ∨ LabelTail U S e z (j * C) := by
    induction j with
    | zero => simpa using Or.inl (b := LabelTail U S e 0 0) hzero
    | succ j ih =>
      intro z hz
      rw [succ_nsmul] at hz
      obtain ⟨x, hx, c, hc, rfl⟩ := Finset.mem_add.mp hz
      by_cases hc₀ : c = 0
      · subst c
        rw [add_zero]
        exact (ih x hx).imp_right (hraise (by push_cast; linarith))
      rcases ih x hx with hxB | htail
      · by_cases hx₀ : x = 0
        · simpa [hx₀] using Or.inl hc
        have hj : 1 ≤ j := by
          by_contra! hj
          have hj₀ : j = 0 := by omega
          simp [hj₀, hx₀] at hx
        have hpair := Anchors.labelTail_of_halfFull_windowFibers (α := x) (β := c) hl hy₀ he hy.tendsto hT hT
          (by filter_upwards [hdvd, hhalf x hxB hx₀, hhalf c hc hc₀] with n hd h₁ h₂
              exact ⟨hd, by omega⟩)
        right
        apply hraise _ hpair
        have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
        change t + t - Y ≤ (j + 1 : ℕ) * C
        dsimp only [C] at *
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hj') hC]
      · right
        have hcost := labelCost_of_halfFullWindow hl he hy.tendsto hT (hdvd.and (hhalf c hc hc₀))
        simpa only [Nat.cast_succ, add_mul, one_mul, C] using
          labelTail_add_labelCost (mul_nonneg (Nat.cast_nonneg j) hC) htail hcost
  exact (hrec k b hhit).resolve_left hmiss

end Erdos361.Row0
