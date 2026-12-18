module

public import Erdos361.Certificates.LowBandsResidual.Band6Slots

/-! # Band-six cells closed by ordinary row caps

The checker computes both sums from the frozen rank profile at each leaf. -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar (real le_real)

/-- An interval whose two recorded branch caps equal the band baseline. -/
def band6PlainCell (lo hi : NQ) (rows : ℕ) : Band6TerminalCell :=
  ⟨lo, hi, rows, .plain (NQ.ofFrac 1 56), .plain (NQ.ofFrac 1 56)⟩

def band6PlainChunk1 : List Band6TerminalCell :=
  [band6PlainCell ⟨9, 7167⟩ ⟨9, 7111⟩ 127,
    band6PlainCell ⟨9, 7111⟩ ⟨1, 783⟩ 126,
    band6PlainCell ⟨1, 783⟩ ⟨9, 6999⟩ 125,
    band6PlainCell ⟨9, 6999⟩ ⟨9, 6943⟩ 124,
    band6PlainCell ⟨9, 6943⟩ ⟨3, 2295⟩ 123,
    band6PlainCell ⟨3, 2295⟩ ⟨9, 6831⟩ 122]

def band6PlainChunk2 : List Band6TerminalCell :=
  [band6PlainCell ⟨9, 6831⟩ ⟨9, 6775⟩ 121,
    band6PlainCell ⟨9, 6775⟩ ⟨3, 2239⟩ 120,
    band6PlainCell ⟨3, 2239⟩ ⟨9, 6663⟩ 119,
    band6PlainCell ⟨9, 6663⟩ ⟨9, 6607⟩ 118,
    band6PlainCell ⟨9, 6607⟩ ⟨1, 727⟩ 117,
    band6PlainCell ⟨1, 727⟩ ⟨9, 6495⟩ 116,
    band6PlainCell ⟨9, 6495⟩ ⟨9, 6439⟩ 115]

def band6PlainChunk3 : List Band6TerminalCell :=
  [band6PlainCell ⟨9, 6439⟩ ⟨3, 2127⟩ 114,
    band6PlainCell ⟨3, 2127⟩ ⟨9, 6327⟩ 113,
    band6PlainCell ⟨9, 6327⟩ ⟨9, 6271⟩ 112,
    band6PlainCell ⟨9, 6271⟩ ⟨3, 2071⟩ 111,
    band6PlainCell ⟨3, 2071⟩ ⟨9, 6159⟩ 110,
    band6PlainCell ⟨9, 6159⟩ ⟨9, 6103⟩ 109,
    band6PlainCell ⟨9, 6103⟩ ⟨1, 671⟩ 108]

def band6PlainChunk4 : List Band6TerminalCell :=
  [band6PlainCell ⟨1, 671⟩ ⟨9, 5991⟩ 107,
    band6PlainCell ⟨9, 5991⟩ ⟨9, 5935⟩ 106,
    band6PlainCell ⟨9, 5935⟩ ⟨3, 1959⟩ 105,
    band6PlainCell ⟨3, 1959⟩ ⟨9, 5823⟩ 104,
    band6PlainCell ⟨9, 5823⟩ ⟨9, 5767⟩ 103,
    band6PlainCell ⟨9, 5767⟩ ⟨3, 1903⟩ 102,
    band6PlainCell ⟨3, 1903⟩ ⟨9, 5655⟩ 101,
    band6PlainCell ⟨9, 5655⟩ ⟨9, 5599⟩ 100]

def band6PlainChunk5 : List Band6TerminalCell :=
  [band6PlainCell ⟨9, 5599⟩ ⟨1, 615⟩ 99,
    band6PlainCell ⟨1, 615⟩ ⟨9, 5487⟩ 98,
    band6PlainCell ⟨9, 5487⟩ ⟨9, 5431⟩ 97,
    band6PlainCell ⟨9, 5431⟩ ⟨3, 1791⟩ 96,
    band6PlainCell ⟨3, 1791⟩ ⟨9, 5319⟩ 95,
    band6PlainCell ⟨9, 5319⟩ ⟨9, 5263⟩ 94,
    band6PlainCell ⟨9, 5263⟩ ⟨3, 1735⟩ 93,
    band6PlainCell ⟨3, 1735⟩ ⟨9, 5151⟩ 92]

def band6PlainChunk6 : List Band6TerminalCell :=
  [band6PlainCell ⟨9, 5151⟩ ⟨9, 5095⟩ 91,
    band6PlainCell ⟨9, 5095⟩ ⟨1, 559⟩ 90,
    band6PlainCell ⟨1, 559⟩ ⟨9, 4983⟩ 89,
    band6PlainCell ⟨9, 4983⟩ ⟨9, 4927⟩ 88,
    band6PlainCell ⟨9, 4927⟩ ⟨3, 1623⟩ 87,
    band6PlainCell ⟨3, 1623⟩ ⟨9, 4815⟩ 86,
    band6PlainCell ⟨9, 4815⟩ ⟨9, 4759⟩ 85,
    band6PlainCell ⟨9, 4759⟩ ⟨3, 1567⟩ 84,
    band6PlainCell ⟨3, 1567⟩ ⟨9, 4647⟩ 83]

def band6PlainChunk7 : List Band6TerminalCell :=
  [band6PlainCell ⟨9, 4647⟩ ⟨9, 4591⟩ 82,
    band6PlainCell ⟨9, 4591⟩ ⟨1, 503⟩ 81,
    band6PlainCell ⟨1, 503⟩ ⟨9, 4479⟩ 80,
    band6PlainCell ⟨9, 4479⟩ ⟨9, 4423⟩ 79,
    band6PlainCell ⟨9, 4423⟩ ⟨3, 1455⟩ 78,
    band6PlainCell ⟨3, 1455⟩ ⟨9, 4311⟩ 77,
    band6PlainCell ⟨9, 4311⟩ ⟨9, 4255⟩ 76,
    band6PlainCell ⟨9, 4255⟩ ⟨3, 1399⟩ 75,
    band6PlainCell ⟨3, 1399⟩ ⟨9, 4143⟩ 74,
    band6PlainCell ⟨9, 4143⟩ ⟨9, 4087⟩ 73,
    band6PlainCell ⟨9, 4087⟩ ⟨1, 447⟩ 72]

def band6PlainChunk8 : List Band6TerminalCell :=
  [band6PlainCell ⟨1, 447⟩ ⟨9, 3975⟩ 71,
    band6PlainCell ⟨9, 3975⟩ ⟨9, 3919⟩ 70,
    band6PlainCell ⟨9, 3919⟩ ⟨3, 1287⟩ 69,
    band6PlainCell ⟨3, 1287⟩ ⟨9, 3807⟩ 68,
    band6PlainCell ⟨9, 3807⟩ ⟨9, 3751⟩ 67,
    band6PlainCell ⟨9, 3751⟩ ⟨3, 1231⟩ 66,
    band6PlainCell ⟨3, 1231⟩ ⟨9, 3639⟩ 65,
    band6PlainCell ⟨9, 3583⟩ ⟨1, 391⟩ 63,
    band6PlainCell ⟨1, 391⟩ ⟨9, 3471⟩ 62,
    band6PlainCell ⟨9, 3471⟩ ⟨9, 3415⟩ 61,
    band6PlainCell ⟨9, 3415⟩ ⟨3, 1119⟩ 60,
    band6PlainCell ⟨9, 3303⟩ ⟨9, 3247⟩ 58,
    band6PlainCell ⟨9, 3247⟩ ⟨3, 1063⟩ 57]

def band6PlainChunk9 : List Band6TerminalCell :=
  [band6PlainCell ⟨9, 3079⟩ ⟨1, 335⟩ 54,
    band6PlainCell ⟨1, 335⟩ ⟨9, 2967⟩ 53,
    band6PlainCell ⟨9, 2967⟩ ⟨9, 2911⟩ 52,
    band6PlainCell ⟨9, 2911⟩ ⟨3, 951⟩ 51,
    band6PlainCell ⟨3, 951⟩ ⟨303, 95199⟩ 50,
    band6PlainCell ⟨303, 95199⟩ ⟨9, 2799⟩ 50,
    band6PlainCell ⟨9, 2799⟩ ⟨9, 2743⟩ 49,
    band6PlainCell ⟨9, 2575⟩ ⟨13, 3679⟩ 45,
    band6PlainCell ⟨13, 3679⟩ ⟨1, 279⟩ 45,
    band6PlainCell ⟨3, 783⟩ ⟨249, 64287⟩ 41,
    band6PlainCell ⟨9, 2239⟩ ⟨237, 58239⟩ 39,
    band6PlainCell ⟨9, 2071⟩ ⟨73, 16575⟩ 36,
    band6PlainCell ⟨73, 16575⟩ ⟨1, 223⟩ 36,
    band6PlainCell ⟨9, 1959⟩ ⟨621, 133279⟩ 34,
    band6PlainCell ⟨9, 1903⟩ ⟨201, 41887⟩ 33,
    band6PlainCell ⟨9, 1735⟩ ⟨183, 34719⟩ 30,
    band6PlainCell ⟨9, 1623⟩ ⟨513, 90943⟩ 28,
    band6PlainCell ⟨1, 167⟩ ⟨53, 8735⟩ 26,
    band6PlainCell ⟨9, 1455⟩ ⟨459, 72799⟩ 25,
    band6PlainCell ⟨9, 1399⟩ ⟨21, 3199⟩ 24,
    band6PlainCell ⟨261, 34495⟩ ⟨3, 391⟩ 21,
    band6PlainCell ⟨711, 85119⟩ ⟨9, 1063⟩ 19]

def band6PlainChunk10 : List Band6TerminalCell :=
  [band6PlainCell ⟨1, 111⟩ ⟨5, 543⟩ 17,
    band6PlainCell ⟨603, 60927⟩ ⟨9, 895⟩ 16,
    band6PlainCell ⟨9, 895⟩ ⟨93, 8959⟩ 15,
    band6PlainCell ⟨5, 255⟩ ⟨9, 447⟩ 8,
    band6PlainCell ⟨9, 447⟩ ⟨261, 12543⟩ 7,
    band6PlainCell ⟨57, 1791⟩ ⟨9, 279⟩ 5,
    band6PlainCell ⟨9, 279⟩ ⟨153, 4479⟩ 4,
    band6PlainCell ⟨153, 4479⟩ ⟨81, 2239⟩ 4,
    band6PlainCell ⟨9, 223⟩ ⟨75, 1791⟩ 3,
    band6PlainCell ⟨75, 1791⟩ ⟨39, 895⟩ 3,
    band6PlainCell ⟨3, 55⟩ ⟨27, 447⟩ 2,
    band6PlainCell ⟨9, 111⟩ ⟨1, 9⟩ 1]

/-- The leaves that close by ordinary row caps in both top alternatives. -/
def band6PlainCells : List Band6TerminalCell :=
  band6PlainChunk1 ++
    band6PlainChunk2 ++
    band6PlainChunk3 ++
    band6PlainChunk4 ++
    band6PlainChunk5 ++
    band6PlainChunk6 ++
    band6PlainChunk7 ++
    band6PlainChunk8 ++
    band6PlainChunk9 ++
    band6PlainChunk10

/-- Check the row count and the two ordinary cap sums of a plain leaf. -/
def band6PlainCellOK (c : Band6TerminalCell) : Bool :=
  c.check && (band6FrozenRowSum c false).le (NQ.ofFrac 1 56) &&
    (band6FrozenRowSum c true).le (NQ.ofFrac 1 56)

private theorem band6PlainChunk1_ok : band6PlainChunk1.all band6PlainCellOK = true := by
  decide +kernel

private theorem band6PlainChunk2_ok : band6PlainChunk2.all band6PlainCellOK = true := by
  decide +kernel

private theorem band6PlainChunk3_ok : band6PlainChunk3.all band6PlainCellOK = true := by
  decide +kernel

private theorem band6PlainChunk4_ok : band6PlainChunk4.all band6PlainCellOK = true := by
  decide +kernel

private theorem band6PlainChunk5_ok : band6PlainChunk5.all band6PlainCellOK = true := by
  decide +kernel

private theorem band6PlainChunk6_ok : band6PlainChunk6.all band6PlainCellOK = true := by
  decide +kernel

private theorem band6PlainChunk7_ok : band6PlainChunk7.all band6PlainCellOK = true := by
  decide +kernel

private theorem band6PlainChunk8_ok : band6PlainChunk8.all band6PlainCellOK = true := by
  decide +kernel

private theorem band6PlainChunk9_ok : band6PlainChunk9.all band6PlainCellOK = true := by
  decide +kernel

private theorem band6PlainChunk10_ok : band6PlainChunk10.all band6PlainCellOK = true := by
  decide +kernel

/-- The plain leaves all close in both top alternatives. -/
theorem band6PlainCells_checked :
    band6PlainCells.length = 103 ∧ band6PlainCells.all band6PlainCellOK = true := by
  constructor
  · decide +kernel
  · simp only [band6PlainCells, List.all_append, band6PlainChunk1_ok, band6PlainChunk2_ok, band6PlainChunk3_ok, band6PlainChunk4_ok,
      band6PlainChunk5_ok, band6PlainChunk6_ok, band6PlainChunk7_ok, band6PlainChunk8_ok,
      band6PlainChunk9_ok, band6PlainChunk10_ok, Bool.and_self]

/-- The row-count and endpoint checks of a plain leaf pass. -/
theorem band6PlainCells_geometry {c : Band6TerminalCell} (hc : c ∈ band6PlainCells) :
    c.check = true := by
  have h := List.all_eq_true.mp band6PlainCells_checked.2 c hc
  simp only [band6PlainCellOK, Bool.and_eq_true] at h
  exact h.1.1

/-- Either branch of a plain leaf closes once its rows obey their frozen caps. -/
theorem band6PlainCells_mass_le {c : Band6TerminalCell} (hc : c ∈ band6PlainCells)
    (fixed : Bool) {mass : ℕ → ℝ} (hrow : ∀ i < c.rows, mass i ≤ real (band6FrozenRowCap c fixed i)) :
    (∑ i ∈ Finset.range c.rows, mass i) ≤ real (NQ.ofFrac 1 56) := by
  have h := List.all_eq_true.mp band6PlainCells_checked.2 c hc
  simp only [band6PlainCellOK, Bool.and_eq_true] at h
  have hsum : (band6FrozenRowSum c fixed).le (NQ.ofFrac 1 56) = true := by
    cases fixed
    · exact h.1.2
    · exact h.2
  exact (band6FrozenRowSum_sound hrow).trans (le_real hsum)

end Erdos361.Certificates.LowBandsResidual
