module

public import Erdos361.Certificates.A15Powers.Checker

/-! # Fourth-slot sevenfold gate on the 420 class (generated) -/

@[expose] public section

namespace Erdos361.Certificates.T5bSeven

open Erdos361.Certificates.A15Powers

/-- The sevenfold gate of order `e`, target `b` and rank `r`: least scale `41/1000`,
cutoff `7/23` and sample `7/23 - 4 · 41/1000`; the total is the order-11 bound. -/
def seven420 (e b r : ℕ) : Gate :=
  ⟨e, b, 7, e, NQ.ofFrac 41 1000, NQ.ofFrac 1 23, NQ.ofFrac (6 + e - 6 * r) 3,
    NQ.ofFrac 7 23, NQ.ofFrac 5078 8625, some (NQ.ofFrac 807 5750)⟩

/-- The floor and symmetric witnesses for each order-11 support `[0, u]`. -/
def elevenChoices : ℕ → List Choice
  | 5 => [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨6, 1, 0⟩, ⟨8, 1, 0⟩,
      ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨5, 1, 0⟩, ⟨7, 1, 0⟩]
  | 7 => [⟨8, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨6, 1, 0⟩, ⟨2, 3, 0⟩, ⟨2, 1, 0⟩,
      ⟨4, 1, 0⟩, ⟨7, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨5, 1, 0⟩]
  | 10 => [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨4, 1, 0⟩,
      ⟨5, 1, 0⟩, ⟨2, 2, 0⟩, ⟨4, 2, 0⟩, ⟨2, 4, 5⟩, ⟨2, 8, 10⟩]
  | _ => []

/-- Every order-11 support omitting the normalized target passes the width check. -/
theorem eleven_checked : ∀ u : Fin 11, 0 < u.val → 1 ∉ power 11 [0, u.val] 7 →
    supportScoreOK (seven420 11 1 2) [0, u.val] (elevenChoices u.val) = true := by
  decide +kernel

end Erdos361.Certificates.T5bSeven
