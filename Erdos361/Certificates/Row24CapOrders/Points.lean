module

public import Erdos361.Certificates.Row24CapOrders.Checker

/-!
# The ends of the ramp at the three cells

The cutoff, tail ceiling, least scale, dense-zero bounds and target of each
cell at `s = 61/140` and `s = 4/9`, in units of `1/unit`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24CapOrders

/-- Cell A (`c = 23/50`, `a₀ = 1/400`) at `s = 61/140`. -/
def pointA0 : Point := ⟨2800, 1220, 1288, 7, 1040, 1060, 300⟩

/-- Cell A (`c = 23/50`, `a₀ = 1/400`) at `s = 4/9`. -/
def pointA1 : Point := ⟨3600, 1600, 1656, 9, 1400, 1400, 400⟩

/-- Cell B (`c = 7/15`, `a₀ = 3/400`) at `s = 61/140`. -/
def pointB0 : Point := ⟨8400, 3660, 3920, 63, 3120, 3180, 900⟩

/-- Cell B (`c = 7/15`, `a₀ = 3/400`) at `s = 4/9`. -/
def pointB1 : Point := ⟨3600, 1600, 1680, 27, 1400, 1400, 400⟩

/-- Cell C (`c = 47/100`, `a₀ = 9/500`) at `s = 61/140`. -/
def pointC0 : Point := ⟨3500, 1525, 1645, 63, 1300, 1325, 375⟩

/-- Cell C (`c = 47/100`, `a₀ = 9/500`) at `s = 4/9`. -/
def pointC1 : Point := ⟨4500, 2000, 2115, 81, 1750, 1750, 500⟩

end Erdos361.Certificates.Row24CapOrders
