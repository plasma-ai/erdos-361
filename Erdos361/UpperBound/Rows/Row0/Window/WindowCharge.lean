module

public import Erdos361.UpperBound.Rows.Row0.Window.CompositeWindow
public import Erdos361.UpperBound.Rows.Row0.Window.RankTwo
public import Erdos361.UpperBound.Rows.Row0.Window.PrimeWindow
public import Erdos361.UpperBound.Rows.Row0.Window.SmallWindow

/-! # The zero-fiber charge for the central windows -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- Each composite case gives a minimum number of slots. -/
def compositeCharge (e r h : ℕ) : Prop :=
  (e = 16 ∧ r = 3 ∧ 6 ≤ h) ∨
  (e = 18 ∧ r = 3 ∧ 7 ≤ h) ∨
  (e = 18 ∧ r = 4 ∧ 5 ≤ h) ∨
  (e = 24 ∧ r = 3 ∧ 9 ≤ h) ∨
  (e = 24 ∧ r = 4 ∧ 7 ≤ h) ∨
  (e = 27 ∧ r = 3 ∧ 10 ≤ h) ∨
  (e = 27 ∧ r = 4 ∧ 7 ≤ h) ∨
  (e = 27 ∧ r = 5 ∧ 6 ≤ h) ∨
  (e = 27 ∧ r = 6 ∧ 5 ≤ h) ∨
  (e = 27 ∧ r = 7 ∧ 4 ≤ h) ∨
  (e = 32 ∧ r = 3 ∧ 12 ≤ h) ∨
  (e = 32 ∧ r = 4 ∧ 9 ≤ h) ∨
  (e = 32 ∧ r = 7 ∧ 5 ≤ h)

instance (e r h : ℕ) : Decidable (compositeCharge e r h) := by
  unfold compositeCharge
  infer_instance

private theorem charge_slot {e r h : ℕ} (hc : compositeCharge e r h) :
    ∃ q, 1 ≤ q ∧ q ≤ h ∧ CompositeSlot e r q := by
  rcases hc with
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩ |
    ⟨rfl, rfl, hq⟩
  · exact ⟨6, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨7, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨5, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨9, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨7, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨10, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨7, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨6, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨5, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨4, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨12, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨9, by decide, hq, by unfold CompositeSlot; decide⟩
  · exact ⟨5, by decide, hq, by unfold CompositeSlot; decide⟩

/-- The rank at the given order is fixed by the strict surplus. -/
def windowCharge (h e : ℕ) : Prop :=
  8 ≤ e ∧ 4 ≤ h ∧
  let r := e / h + 1
  (r = 1 ∧ (e = 8 ∨ e = 9)) ∨ r = 2 ∨ (3 ≤ r ∧ e.Prime) ∨ compositeCharge e r h

instance (h e : ℕ) : Decidable (windowCharge h e) := by
  unfold windowCharge
  infer_instance

/-- The zero fiber is at most half full at each charged order. -/
theorem half_zero_of_window_charge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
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
    (hgrow : ∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1))
    (hY : 11 / 1000 ≤ Y) (hsize : e < h * B.card) (hc : windowCharge h e) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  obtain ⟨he₈, hh, hc⟩ := hc
  have hpos : 0 < h := by omega
  have hr : e / h + 1 = B.card := by
    have hcard := Finset.card_pos.mpr (show B.Nonempty from ⟨0, hzero⟩)
    have hle : B.card - 1 ≤ e / h := by
      rw [Nat.le_div_iff_mul_le hpos, mul_comm, Nat.mul_sub, Nat.mul_one]
      omega
    have hlt : e / h < B.card := (Nat.div_lt_iff_lt_mul hpos).mpr (by rwa [mul_comm])
    omega
  dsimp only at hc
  rw [hr] at hc
  rcases hc with ⟨hB, ho⟩ | hB | ⟨hB, hp⟩ | hcomp
  · rw [hB, Nat.mul_one] at hsize
    exact half_zero_of_small_order hP hdiv hexcess hy hT (hfix.mono fun _ hn => hn.2.2.1)
      ho hsize ht hbudget
  · exact half_zero_of_rank_two hP hdiv hexcess ha₁ ha₂ hg hgx hy he hT hz hfix hb ht
      hbudget hlarge hrank hB hzero he₈ hY hsize (hgrow h le_rfl hpos)
  · exact half_zero_of_prime hP hdiv hexcess ha₁ ha₂ hg hgx hy he hT hz hfix hb ht
      hbudget hlarge hrank hzero hmiss hp hh hB hsize
  · obtain ⟨q, hq, hqh, hs⟩ := charge_slot hcomp
    exact half_zero_of_composite_slot hP hdiv hexcess ha₁ ha₂ hg hgx hy he hT hz hfix hb ht
      hbudget hlarge hrank hzero hmiss (hgrow q hqh hq) hqh hs

end Erdos361.Row0
