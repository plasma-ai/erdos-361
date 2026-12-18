module

public import Erdos361.UpperBound.Rows.Row0.Window.PrimeCover
import Mathlib.Tactic.Linarith

/-! # The prime-order half-fiber estimate -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- The word budget covers half the quotient, even after reserving the extreme sums
when two distinct letters are needed. -/
private theorem prime_span {e h j l : ℕ} (hodd : e % 2 = 1)
    (hh : 4 ≤ h) (hj : j = 3 * h / 4) (hl : 2 ≤ l) (hs : e < h * (l + 1)) :
    ∃ c : ℕ, c ≤ 1 ∧ (c = 0 → 2 * h * (l + 1) ≤ 2 * e + h) ∧
      2 * c + e / 2 ≤ j * l + 1 := by
  have h₁ : h ≤ 2 * j := by omega
  have h₂ : 3 * h ≤ 2 * (2 * j) + 3 := by omega
  have hspan : h * (l + 1) ≤ 2 * (j * l) + 3 := by
    have h₃ := Nat.mul_le_mul_right (l - 2) h₁
    rw [Nat.mul_sub, Nat.mul_sub] at h₃
    have h₄ := Nat.mul_le_mul_left h hl
    have h₅ := Nat.mul_le_mul_left (2 * j) hl
    rw [Nat.mul_add, Nat.mul_one, ← mul_assoc]
    omega
  by_cases hfull : 2 * h * (l + 1) ≤ 2 * e + h
  · exact ⟨0, by decide, fun _ => hfull, by omega⟩
  rw [mul_assoc] at hfull
  exact ⟨1, by decide, by simp, by omega⟩

/-- The higher-rank prime cases require no finite list. -/
theorem half_zero_of_prime {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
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
    (hrank : h * B.card + 2 ≤ e + h) (hzero : 0 ∈ B) (hmiss : b ∉ h • B)
    (hp : e.Prime) (hh : 4 ≤ h) (hr : 3 ≤ B.card) (hs : e < h * B.card) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  have : Fact e.Prime := ⟨hp⟩
  obtain ⟨a, d, hd, hB⟩ := progression_of_omission hp (by omega) hzero (by omega) hs hmiss
  let l := B.card - 1
  let k := 3 * h / 4 - 2
  have hc : B.card = l + 1 := by omega
  have hl : l < e := by
    have := Finset.card_le_univ B
    rw [ZMod.card] at this
    omega
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨c, hc₁, hfull, hspan⟩ := prime_span (j := k + 2) (l := l)
    hodd hh (by omega) (by omega) (by rwa [← hc])
  apply half_zero_of_affine_cover (K := k) hP hdiv hexcess ha₁ ha₂ hg hgx hy he hT hz hfix hb
    ht hbudget hlarge hrank (by omega)
  exact prime_affine_cover (l := l) (by rwa [← hc]) hd (by omega) hl hc₁
    (by rwa [hc]) hspan

end Erdos361.Row0
