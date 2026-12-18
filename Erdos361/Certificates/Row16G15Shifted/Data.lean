module

public import Erdos361.Certificates.Row16G15Shifted.Sample

/-! # Generated shifted half-pair occupancy cells -/

@[expose] public section

namespace Erdos361.Certificates.Row16G15Shifted

/-- The two cutoff intervals. -/
def cutoffStrips : List (NQ × NQ) := [
  ⟨⟨256, 824⟩, ⟨2069, 6599⟩⟩,
  ⟨⟨2069, 6599⟩, ⟨19, 59⟩⟩]

/-- The four minimum intervals. -/
def minimumStrips : List (NQ × NQ) := [
  ⟨⟨3, 99⟩, ⟨7, 159⟩⟩,
  ⟨⟨7, 159⟩, ⟨23, 399⟩⟩,
  ⟨⟨23, 399⟩, ⟨57, 799⟩⟩,
  ⟨⟨57, 799⟩, ⟨17, 199⟩⟩]

/-- Two cutoff strips and four minimum strips cover the shifted domain. -/
def cells : List Cell := cutoffStrips.flatMap fun x =>
  minimumStrips.map fun y => ⟨x.1, x.2, y.1, y.2⟩

/-- Every frozen rank integral in the mesh is strictly below the benchmark. -/
theorem cells_ok : cells.all (fun C => C.gate && orders.all (fun e => C.scoreOK e)) = true := by
  decide +kernel

end Erdos361.Certificates.Row16G15Shifted
