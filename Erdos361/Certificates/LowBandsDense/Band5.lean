module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Sound
import Erdos361.Certificates.LowBandsDense.Band5Top.Verified

/-!
# The bounded band-five top caps

The twelve order and target pairs in the range `40 ≤ d < 52` exhaust the proper
divisors of `d` divisible by `gcd(d, 420)`. At the cutoff `4/21`, every
aperiodic fivefold support missing its target has mass at most `d/42`, or has
order 44, normalized target 4 and at most five doubled labels. At orders 38 and
39 the two normalized targets satisfy the mass cap.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense

open Erdos361

/-- The orders and targets of the bounded band-five top supports. -/
def band5TopPairs : List (ℕ × ℕ) :=
  [(40, 20), (41, 1), (43, 1), (44, 4), (45, 15), (46, 2), (47, 1), (48, 12),
    (48, 24), (49, 7), (50, 10), (51, 3)]

/-- The listed pairs exhaust the proper divisors divisible by `gcd(d, 420)` in the order range. -/
theorem band5_pairs_iff :
    ∀ d ∈ List.range 52, ∀ b ∈ List.range 52,
      ((d, b) ∈ band5TopPairs ↔ 40 ≤ d ∧ b ∣ d ∧ b < d ∧ Nat.gcd d 420 ∣ b) := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
/-- **Band-five top caps.** A bounded top support satisfies the cap or the exceptional
projection bound. -/
theorem band5_topCap {d b : ℕ} [NeZero d] (hd40 : 40 ≤ d) (hd52 : d < 52)
    (hb : b ∣ d) (hbl : b < d) (hg : Nat.gcd d 420 ∣ b) {A : Finset (ZMod d)}
    (hA : Support d 5 A) (hmiss : ¬ WordSum A 5 (b : ZMod d))
    {μ : ZMod d → ℝ} (hrows : PackingRows d A b (4 / 21) μ) :
    (∑ r, μ r ≤ d * (1 / 42)) ∨ (d = 44 ∧ b = 4 ∧ (A.image (fun r => r + r)).card ≤ 5) := by
  have hp := (band5_pairs_iff d (List.mem_range.mpr hd52) b
    (List.mem_range.mpr (hbl.trans hd52))).mpr ⟨hd40, hb, hbl, hg⟩
  refine Band5Top.topCap_of_check (by omega) ?_ hA hmiss hrows
  simp only [band5TopPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [Nat.reduceSub] using Band5Top.check40_20
  · simpa only [Nat.reduceSub] using Band5Top.check41_1
  · simpa only [Nat.reduceSub] using Band5Top.check43_1
  · simpa only [Nat.reduceSub] using Band5Top.check44_4
  · simpa only [Nat.reduceSub] using Band5Top.check45_15
  · simpa only [Nat.reduceSub] using Band5Top.check46_2
  · simpa only [Nat.reduceSub] using Band5Top.check47_1
  · simpa only [Nat.reduceSub] using Band5Top.check48_12
  · simpa only [Nat.reduceSub] using Band5Top.check48_24
  · simpa only [Nat.reduceSub] using Band5Top.check49_7
  · simpa only [Nat.reduceSub] using Band5Top.check50_10
  · simpa only [Nat.reduceSub] using Band5Top.check51_3

private theorem edgePairs :
    ∀ d ∈ List.range 40, ∀ b ∈ List.range 40,
      (d = 38 ∨ d = 39) → b ∣ d → b < d → Nat.gcd d 420 ∣ b →
        (d = 38 ∧ b = 2) ∨ (d = 39 ∧ b = 3) := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
/-- **Band-five top caps at orders 38 and 39.** Every normalized top support satisfies the
mass cap at these orders. -/
theorem band5_topEdgeCap {d b : ℕ} [NeZero d] (hd : d = 38 ∨ d = 39)
    (hb : b ∣ d) (hbl : b < d) (hg : Nat.gcd d 420 ∣ b) : TopCap d b 5 (4 / 21) (1 / 42) := by
  intro A hA hmiss μ hrows
  have hd40 : d < 40 := by omega
  have hp := edgePairs d (List.mem_range.mpr hd40) b (List.mem_range.mpr (hbl.trans hd40))
    hd hb hbl hg
  have hcheck : Band5Top.check d b (List.range' 1 (d - 1)) = true := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [Nat.reduceSub] using Band5Top.check38_2
    · simpa only [Nat.reduceSub] using Band5Top.check39_3
  exact (Band5Top.topCap_of_check (by omega) hcheck hA hmiss hrows).resolve_right (by omega)

end Erdos361.Certificates.LowBandsDense
