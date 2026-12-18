module

public import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! # Prime fibers in the tripled quotient search -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

/-- When the omitted target in `ℤ/(3p)` is zero modulo three, each fiber over
`ℤ/3` separately omits its image modulo `p` after three summands. -/
theorem triple_card_le_of_three_dvd {p n : ℕ} [Fact p.Prime] (hp : Nat.Coprime 3 p)
    (Q : Finset (ZMod (3 * p))) (hn : 3 ∣ n) (hmiss : (n : ZMod (3 * p)) ∉ Q + Q + Q) :
    Q.card ≤ 3 * ((p + 1) / 3) := by
  classical
  let crt := ZMod.chineseRemainder hp
  let fiber (r : ZMod 3) := Q.filter fun x => (crt x).1 = r
  let image (r : ZMod 3) := (fiber r).image fun x => (crt x).2
  have hzero : (crt (n : ZMod (3 * p))).1 = 0 := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff n 3).mpr hn
  have htriple : ∀ r : ZMod 3, r + r + r = 0 := by decide +kernel
  have homit (r : ZMod 3) : (crt (n : ZMod (3 * p))).2 ∉ image r + image r + image r := by
    intro h
    obtain ⟨xy, hxy, z', hz', hxyz⟩ := Finset.mem_add.mp h
    obtain ⟨x', hx', y', hy', hxy'⟩ := Finset.mem_add.mp hxy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨hxQ, hx₁⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyQ, hy₁⟩ := Finset.mem_filter.mp hy
    obtain ⟨hzQ, hz₁⟩ := Finset.mem_filter.mp hz
    have hsum : x + y + z = (n : ZMod (3 * p)) := crt.injective (by
      rw [map_add, map_add]
      apply Prod.ext
      · change (crt x).1 + (crt y).1 + (crt z).1 = (crt (n : ZMod (3 * p))).1
        rw [hx₁, hy₁, hz₁, hzero, htriple]
      · change (crt x).2 + (crt y).2 + (crt z).2 = (crt (n : ZMod (3 * p))).2
        rwa [hxy'])
    exact hmiss (hsum ▸ Finset.mem_add.mpr ⟨_, Finset.mem_add.mpr ⟨_, hxQ, _, hyQ, rfl⟩, _, hzQ, rfl⟩)
  have hcard (r : ZMod 3) : (image r).card = (fiber r).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    apply crt.injective
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  have hmax (r : ZMod 3) : (fiber r).card ≤ (p + 1) / 3 := by
    rw [← hcard]
    by_cases hr : (image r).Nonempty
    · have hp' : p.Prime := Fact.out
      have : NeZero p := ⟨hp'.ne_zero⟩
      have h₂ := ZMod.cauchy_davenport hp' hr hr
      have h₃ := ZMod.cauchy_davenport hp' (hr.add hr) hr
      have hlt := Finset.card_lt_univ_of_notMem (homit r)
      rw [ZMod.card] at hlt
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hr, Finset.card_empty]
      exact Nat.zero_le _
  calc
    Q.card = ∑ r : ZMod 3, (fiber r).card := Finset.card_eq_sum_card_fiberwise (fun _ _ => by simp)
    _ ≤ ∑ _r : ZMod 3, (p + 1) / 3 := Finset.sum_le_sum fun r _ => hmax r
    _ = 3 * ((p + 1) / 3) := by simp [ZMod.card]

/-- The 13-label core at order 39 is impossible, without a search or an
aperiodicity hypothesis. -/
theorem no_order39_core (Q : Finset (ZMod 39)) {n : ℕ} (hn : 3 ∣ n) (hQ : 13 ≤ Q.card) :
    (n : ZMod 39) ∈ Q + Q + Q := by
  by_contra hmiss
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := triple_card_le_of_three_dvd (p := 13) (by decide) Q hn hmiss
  omega

end Erdos361
