module

public import Erdos361.Certificates.T7Z2.Data01
public import Erdos361.Certificates.T7Z2.Data02
public import Erdos361.Certificates.T7Z2.Data03
public import Erdos361.Certificates.T7Z2.Data04
public import Erdos361.Certificates.T7Z2.Data05
public import Erdos361.Certificates.T7Z2.Data06
public import Erdos361.Certificates.T7Z2.Data07
public import Erdos361.Certificates.T7Z2.Data08
public import Erdos361.Certificates.T7Z2.Data09

/-! # The bands of case B for the bottom donor at 23/60

Each band lists its types from the data modules. Its ends and the list of types pass by `decide
+kernel`, and each type passes by its own theorem.

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T7Z2

/-- The band `b6`, `[4/45, 4267/48000]`, with its 16 types. -/
noncomputable def piece_b6 : Piece :=
  ⟨⟨4, 44⟩, ⟨4267, 47999⟩, 13, 6,
    [entry_b6_111, entry_b6_121, entry_b6_131, entry_b6_141, entry_b6_151, entry_b6_211,
     entry_b6_212, entry_b6_221, entry_b6_222, entry_b6_311, entry_b6_313, entry_b6_411,
     entry_b6_412, entry_b6_414, entry_b6_511, entry_b6_515]⟩

/-- The ends and the types of `b6` pass. -/
theorem piece_b6_basicOK : piece_b6.basicOK = true := by
  decide +kernel

/-- Every type of `b6` passes. -/
theorem piece_b6_entries :
    ∀ e ∈ piece_b6.entries, e.ok piece_b6.lo piece_b6.hi piece_b6.hmax = true := by
  simp only [piece_b6, List.forall_mem_cons]
  exact
    ⟨entry_b6_111_ok, entry_b6_121_ok, entry_b6_131_ok, entry_b6_141_ok, entry_b6_151_ok,
     entry_b6_211_ok, entry_b6_212_ok, entry_b6_221_ok, entry_b6_222_ok, entry_b6_311_ok,
     entry_b6_313_ok, entry_b6_411_ok, entry_b6_412_ok, entry_b6_414_ok, entry_b6_511_ok,
     entry_b6_515_ok, by simp⟩

/-- The band `b7`, `[12803/144000, 179/2000]`, with its 16 types. -/
noncomputable def piece_b7 : Piece :=
  ⟨⟨12803, 143999⟩, ⟨179, 1999⟩, 13, 6,
    [entry_b7_111, entry_b7_121, entry_b7_131, entry_b7_141, entry_b7_151, entry_b7_211,
     entry_b7_212, entry_b7_221, entry_b7_222, entry_b7_311, entry_b7_313, entry_b7_411,
     entry_b7_412, entry_b7_414, entry_b7_511, entry_b7_515]⟩

/-- The ends and the types of `b7` pass. -/
theorem piece_b7_basicOK : piece_b7.basicOK = true := by
  decide +kernel

/-- Every type of `b7` passes. -/
theorem piece_b7_entries :
    ∀ e ∈ piece_b7.entries, e.ok piece_b7.lo piece_b7.hi piece_b7.hmax = true := by
  simp only [piece_b7, List.forall_mem_cons]
  exact
    ⟨entry_b7_111_ok, entry_b7_121_ok, entry_b7_131_ok, entry_b7_141_ok, entry_b7_151_ok,
     entry_b7_211_ok, entry_b7_212_ok, entry_b7_221_ok, entry_b7_222_ok, entry_b7_311_ok,
     entry_b7_313_ok, entry_b7_411_ok, entry_b7_412_ok, entry_b7_414_ok, entry_b7_511_ok,
     entry_b7_515_ok, by simp⟩

end Erdos361.Certificates.T7Z2
