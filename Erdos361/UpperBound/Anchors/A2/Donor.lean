module

public import Erdos361.Certificates.T7Donors.Sound
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A15.DonorGeometry
import Mathlib.Tactic.Linarith

/-! # The donor split of the phase cells

A phase cell with a donor cap `π` assumes `p ≤ π(a)` for the mass `p = P(c)` of the bottom donor
`S ∩ [x_n, c n]` (case A). Case B, `p > π(a)`, is impossible on multiples of `420`: the donor
has a Lev type `(d, k)` with `d k p ≤ w ≤ d (k + 1) p` and span `w ≤ c - a`
(`A15.exists_donorGeometry_at_cutoff`), and the certificate `T7Donors` gives `d ∣ 420` and a
block `h ∈ dℤ` that strictly straddles `n`, which the donor geometry forbids. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A2

open Shared Certificates Certificates.T7Donors

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Case A of the donor split.** On multiples of `420`, at a scale of a checked domain, the
bottom donor below the cutoff `c(a)` has mass at most the cap: `P(c(a)) ≤ π(a)`. -/
theorem donor_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {D : Domain}
    (hD : D.ok = true) (hlo : (D.lo.val : ℝ) ≤ a) (hhi : a ≤ (D.hi.val : ℝ)) :
    P (D.c.real a) ≤ D.pi.real a := by
  obtain ⟨hπ, hc, -⟩ := Domain.ends_real hD hlo hhi
  by_contra! hp
  have ha0 : 0 < a := (Domain.lo_pos hD).trans_le hlo
  have hpos : ∀ᶠ n in U, 0 < leastPositive (S n) := by
    filter_upwards [hP.scale.eventually (lt_mem_nhds ha0)] with n hn
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, Nat.cast_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  obtain ⟨G, -⟩ := A15.exists_donorGeometry_at_cutoff hP hc (hπ.trans hp) hpos
  obtain ⟨hd420, h, hdh, hkh, hA, hZ⟩ := Domain.hit hD hlo hhi hp G.positive.1 G.positive.2
    G.packing.1 G.packing.2.1 G.packing.2.2
  have hclass : ∀ᶠ n : ℕ in U, (n : ZMod G.step) = ((h + 0 + 0 : ℕ) : ZMod G.step) * G.residue := by
    filter_upwards [h420] with n hn
    rw [add_zero, add_zero, (ZMod.natCast_eq_zero_iff n G.step).mpr (hd420.trans hn),
      (ZMod.natCast_eq_zero_iff h G.step).mpr hdh, zero_mul]
  rcases G.cannot_straddle h 0 0 hkh hclass with hle | hle
  · push_cast at hle
    linarith
  · push_cast at hle
    linarith

end Erdos361.A2
