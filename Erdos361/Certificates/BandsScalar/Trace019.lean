module

public import Erdos361.Certificates.BandsScalar.Profile
public import Erdos361.Certificates.BandsScalar.Data019

/-! # Scalar arity breakpoints from band 19 -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The range of constant small and large caps begins at each listed integer. -/
def profiles019 : List Profile := [
  ⟨19, (⟨2, 22⟩, ⟨3, 40⟩),
     [(20, (⟨2, 22⟩, ⟨3, 42⟩)),
      (21, (⟨2, 22⟩, ⟨3, 45⟩)),
      (22, (⟨2, 24⟩, ⟨3, 45⟩)),
      (23, (⟨2, 24⟩, ⟨3, 48⟩)),
      (24, (⟨2, 26⟩, ⟨3, 49⟩)),
      (25, (⟨2, 26⟩, ⟨3, 52⟩)),
      (26, (⟨2, 28⟩, ⟨1, 17⟩)),
      (27, (⟨2, 28⟩, ⟨2, 36⟩)),
      (28, (⟨2, 30⟩, ⟨2, 36⟩)),
      (30, (⟨1, 15⟩, ⟨2, 36⟩)),
      (31, (⟨1, 22⟩, ⟨2, 36⟩)),
      (36, (⟨1, 22⟩, ⟨2, 40⟩)),
      (40, (⟨1, 22⟩, ⟨2, 42⟩)),
      (42, (⟨1, 22⟩, ⟨1, 22⟩)),
      (45, (⟨1, 22⟩, ⟨2, 46⟩)),
      (46, (⟨1, 22⟩, ⟨2, 48⟩)),
      (48, (⟨1, 22⟩, ⟨1, 24⟩)),
      (49, (⟨1, 22⟩, ⟨2, 52⟩)),
      (52, (⟨1, 22⟩, ⟨1, 26⟩)),
      (53, (⟨1, 22⟩, ⟨1, 28⟩)),
      (57, (⟨1, 22⟩, ⟨2, 58⟩)),
      (58, (⟨1, 22⟩, ⟨2, 60⟩)),
      (60, (⟨1, 22⟩, ⟨1, 30⟩)),
      (61, (⟨1, 22⟩, ⟨1, 31⟩)),
      (63, (⟨1, 22⟩, ⟨2, 66⟩)),
      (66, (⟨1, 22⟩, ⟨2, 68⟩)),
      (68, (⟨1, 22⟩, ⟨2, 70⟩)),
      (70, (⟨1, 22⟩, ⟨2, 72⟩)),
      (72, (⟨1, 22⟩, ⟨1, 36⟩))]⟩]

/-- The profiles paired with the corresponding affine cover branches. -/
def traces019 : List (Profile × List Branch) := profiles019.zip (data019.map Prod.snd)

/-- The paired profiles recover exactly the original branch records. -/
theorem traces019_data :
    traces019.map (fun q => (q.1.index, q.2)) = data019 := by rfl

set_option maxRecDepth 10000 in
/-- Every breakpoint, staircase moment and frozen row in this shard passes. -/
theorem traces019_ok :
    traces019.all (fun q => profileOK q.1 && q.2.all (traceOK q.1)) = true := by
  decide +kernel

end Erdos361.Certificates.BandsScalar
