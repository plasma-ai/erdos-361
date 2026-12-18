module

public import Erdos361.UpperBound.Anchors.ReceiverWords
public import Erdos361.UpperBound.Anchors.ReceiverPhysicalTail
import Erdos361.UpperBound.Anchors.HalfFullTail
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Produce a receiver branch from the window deficits -/

@[expose] public section

open Filter Topology

namespace Erdos361.Anchors

/-- The maximum number of elevenths of a fiber that may be unoccupied. -/
def receiverDeficitNumerator : ℕ → ℕ
  | 39 => 4
  | 51 => 1
  | _ => 0

/-- One or two copies of a nearly full receiver fiber can supply a tail.
The order-39 bound uses the whole phase, and the order-51 bound uses the filled interval. -/
theorem receiverPairTail_of_windowHoles {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T₁ T₂ : ℕ → ℕ} {a t u : ℝ} {e : ℕ} {α β : ZMod e} (he : e = 39 ∨ e = 51)
    (hl : l ≤ atTop) (hx : ∀ᶠ n in l, 0 < x n ∧ x n ∈ S n)
    (hxlim : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a))
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) l (𝓝 t))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) l (𝓝 u))
    (hdiv : ∀ᶠ n in l, e ∣ x n)
    (h₁ : ∀ᶠ n in l, 11 * windowHoles (S n) (x n) e (T₁ n) α ≤
      receiverDeficitNumerator e * (x n / e))
    (h₂ : ∀ᶠ n in l, 11 * windowHoles (S n) (x n) e (T₂ n) β ≤
      receiverDeficitNumerator e * (x n / e)) :
    LabelTail l S e (α + β) (t + u - receiverSlope e * a) := by
  rcases he with rfl | rfl
  · have hfill := labelTail_of_halfFull_windowFibers hl hx (by decide : 0 < 39) hxlim hT₁ hT₂
      (α := α) (β := β)
    simp only [receiverSlope, one_mul]
    apply hfill
    filter_upwards [hx, hdiv, h₁, h₂] with n hxN hd h₁ h₂
    refine ⟨hd, ?_⟩
    have hφ : 0 < x n / 39 := Nat.div_pos (Nat.le_of_dvd hxN.1 hd) (by decide)
    simp only [receiverDeficitNumerator, windowHoles] at h₁ h₂
    omega
  · have hfill := labelTail_of_receiver51_windowHoles hl hx (by decide : 0 < 51) hxlim hT₁ hT₂
      (α := α) (β := β)
    rw [show t + u - receiverSlope 51 * a = t + u - 20 * a / 11 by
      norm_num [receiverSlope]; ring]
    apply hfill
    filter_upwards [hdiv, h₁, h₂] with n hd h₁ h₂
    simp only [receiverDeficitNumerator, one_mul] at h₁ h₂
    exact ⟨hd, by omega⟩

/-- The short and long projected supports produce the receiver branch once each occupied fiber
has the required small deficit and each support has lifts through its cutoff. -/
theorem receiverBranch_of_windowHoles {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    {x T₁ T₂ : ℕ → ℕ} {a t u : ℝ} {v : (ZMod e)ˣ} {A B : Finset (ZMod e)}
    (he : e = 39 ∨ e = 51) (hl : (U : Filter ℕ) ≤ atTop)
    (ha : 0 ≤ a) (hat : a ≤ t) (htu : t ≤ u)
    (hx : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n)
    (hxlim : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 u))
    (hdiv : ∀ᶠ n in U, e ∣ x n)
    (hTarget : ∀ᶠ n : ℕ in U, (v : ZMod e) * (n : ZMod e) = 3)
    (hshort : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T₁ n → (v : ZMod e) * (z : ZMod e) ∈ B)
    (hlong : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T₂ n → (v : ZMod e) * (z : ZMod e) ∈ A)
    (hA : ∀ r ∈ A, LabelCost U S e ((↑v⁻¹ : ZMod e) * r) u)
    (hB : ∀ r ∈ B, LabelCost U S e ((↑v⁻¹ : ZMod e) * r) t)
    (hholesA : ∀ r ∈ A, ∀ᶠ n in U, 11 * windowHoles (S n) (x n) e (T₂ n)
      ((↑v⁻¹ : ZMod e) * r) ≤ receiverDeficitNumerator e * (x n / e))
    (hholesB : ∀ r ∈ B, ∀ᶠ n in U, 11 * windowHoles (S n) (x n) e (T₁ n)
      ((↑v⁻¹ : ZMod e) * r) ≤ receiverDeficitNumerator e * (x n / e)) :
    ReceiverBranch U S e v A B a t u := by
  refine ⟨hTarget, ⟨T₁, hT₁, hshort⟩, ⟨T₂, hT₂, hlong⟩, ?_⟩
  intro p q hpq _ c hc
  refine receiverWordTail he ha hat htu hA hB ?_ ?_ ?_ p q hpq c hc
  · intro r hr s hs
    rw [mul_add, show receiverTail e 2 0 a t u = u + u - receiverSlope e * a by
      unfold receiverTail; push_cast; ring]
    exact receiverPairTail_of_windowHoles he hl hx hxlim hT₂ hT₂ hdiv (hholesA r hr) (hholesA s hs)
  · intro r hr s hs
    rw [mul_add, show receiverTail e 1 1 a t u = u + t - receiverSlope e * a by
      unfold receiverTail; push_cast; ring]
    exact receiverPairTail_of_windowHoles he hl hx hxlim hT₂ hT₁ hdiv (hholesA r hr) (hholesB s hs)
  · intro r hr s hs
    rw [mul_add, show receiverTail e 0 2 a t u = t + t - receiverSlope e * a by
      unfold receiverTail; push_cast; ring]
    exact receiverPairTail_of_windowHoles he hl hx hxlim hT₁ hT₁ hdiv (hholesB r hr) (hholesB s hs)

end Erdos361.Anchors
