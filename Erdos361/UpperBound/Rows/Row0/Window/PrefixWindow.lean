module

public import Erdos361.UpperBound.Rows.Row0.Window.HalfInterval
public import Erdos361.UpperBound.Rows.Row0.PairForced
import Erdos361.UpperBound.Anchors.A1.SixTails
import Mathlib.Tactic.Linarith

/-! # Using one prefix letter against a projected window -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- Outside an affine half interval, a pair and a word suffice to hit the target. -/
def AffineCover {e : ℕ} (B : Finset (ZMod e)) (b : ZMod e) (K : ℕ)
    (good : ZMod e → ZMod e → Prop) : Prop :=
  ∃ u v : ZMod e, u ≠ 0 ∧ ∀ r : ZMod e, e ≤ 2 * (r * u + v).val →
    ∃ α ∈ B, ∃ β ∈ B, good α β ∧ b - r - (α + β) ∈ K • B

/-- The prefix and the covered part of the window cannot fit under one omitted target. -/
theorem prefix_window_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y d : ℝ} {x T D : ℕ → ℕ} {e g K : ℕ} [NeZero e] {B : Finset (ZMod e)}
    {b : ZMod e} {good : ZMod e → ZMod e → Prop}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45)
    (hg : 0 < g) (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hy : IsActualPeriod U S x Y) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 d))
    (hfix : ∀ᶠ n : ℕ in U, e ∣ x n ∧ (n : ZMod e) = b)
    (hcover : AffineCover B b K good)
    (hsmall : ∀ᶠ n in U, D n < x n / e ∧
      (∀ α ∈ B, windowHoles (S n) (x n) e (T n) α ≤ D n) ∧
      ∀ α ∈ B, ∀ β ∈ B, good α β →
        windowHoles (S n) (x n) e (T n) α + windowHoles (S n) (x n) e (T n) β ≤ D n) :
    1 ≤ 7 / 30 + ((K : ℝ) + 2) * (t - Y) + ((K : ℝ) + 1) * d := by
  obtain ⟨u, v, hu, hcov⟩ := hcover
  have hlim := A1.tendsto_runStart hP.le_atTop hT hy.tendsto hD
    ((K : ℝ) + 2) ((K : ℝ) + 1) ((K : ℝ) + 2)
  by_contra! hcost
  have hshort := hlim.eventually (gt_mem_nhds (show
    ((K : ℝ) + 2) * (t - Y) + ((K : ℝ) + 1) * d < 23 / 30 by linarith))
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, ⟨hex, hb⟩, ⟨hsmallN, hsingle, hpair⟩, hshortN, hx, hn, hn₀, hprefix⟩ :=
    (hfix.and (hsmall.and (hshort.and (hy.mem.and (hP.omits.and
      (hpos.and
        (no_affine_half_interval hP hdiv hexcess ha₁ ha₂ hg hgx))))))).exists
  obtain ⟨r, hr, hval⟩ := hprefix u v hu
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨α, hα, β, hβ, hgood, hrest⟩ := hcov _ hval
  have hc' : c ∈ S n ∧ c ≤ ⌊(7 / 30 : ℝ) * n⌋₊ := by
    rcases Finset.mem_insert.mp hc with rfl | h
    · exact ⟨zero_mem _, Nat.zero_le _⟩
    exact ⟨(mem_positivePrefix.mp h).2.2, (mem_positivePrefix.mp h).2.1⟩
  have hcR : (c : ℝ) ≤ 7 / 30 * n :=
    (Nat.cast_le.mpr hc'.2).trans (Nat.floor_le (by positivity))
  have hcn : c ≤ n := by exact_mod_cast (show (c : ℝ) ≤ n by linarith)
  have hno : n - c ∉ S n := fun h => hn (by simpa only [Nat.sub_add_cancel hcn] using add_mem h hc'.1)
  have hlt := lt_of_fiber_pair_word (K := K) hx he hex hno hsmallN
    (hpair α hα β hβ hgood) hsingle (by rwa [Nat.cast_sub hcn, hb])
  have hcast : ((n - c : ℕ) : ℝ) <
      ((K : ℝ) + 2) * ((T n : ℝ) - x n + e) +
        ((K : ℝ) + 1) * (e * D n) := by exact_mod_cast hlt
  rw [Nat.cast_sub hcn] at hcast
  rw [div_lt_iff₀ (by exact_mod_cast hn₀ : 0 < (n : ℝ))] at hshortN
  linarith only [hcast, hcR, hshortN]

end Erdos361.Row0
