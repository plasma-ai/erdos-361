module

public import Erdos361.UpperBound.Shared.Basic

/-! # Density of a residue class through three tenths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The positive multiples of the modulus have a vanishing proportion of holes. -/
def ElevenFull (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (d : ℕ) : Prop :=
  Tendsto (fun n : ℕ => (d : ℝ) *
    (labelMembers (S n) ⌊(3 / 10 : ℝ) * n⌋₊ d 0).card / n) U (𝓝 (3 / 10))

end Erdos361.Reciprocal
