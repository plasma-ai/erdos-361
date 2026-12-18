module

public import Erdos361.Certificates.T6Order50.CoreData
public import Erdos361.Certificates.T6Order50.WidthChecker

/-! # Exact order-50 width bounds (generated) -/

@[expose] public section

namespace Erdos361.Certificates.T6Order50

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The exact individual-width bound at core 1. -/
theorem checkedWidth0 : directWidth (cores[0]!) = 200911497610339 / 4026979687500000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[0]!) 200911497610339 4026979687500000 = true)

/-- The exact individual-width bound at core 2. -/
theorem checkedWidth1 : directWidth (cores[1]!) = 200911497610339 / 4026979687500000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[1]!) 200911497610339 4026979687500000 = true)

/-- The exact individual-width bound at core 3. -/
theorem checkedWidth2 : directWidth (cores[2]!) = 200911497610339 / 4026979687500000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[2]!) 200911497610339 4026979687500000 = true)

/-- The exact individual-width bound at core 4. -/
theorem checkedWidth3 : directWidth (cores[3]!) = 200911497610339 / 4026979687500000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[3]!) 200911497610339 4026979687500000 = true)

/-- The exact individual-width bound at core 5. -/
theorem checkedWidth4 : directWidth (cores[4]!) = 200911497610339 / 4026979687500000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[4]!) 200911497610339 4026979687500000 = true)

/-- The exact individual-width bound at core 6. -/
theorem checkedWidth5 : directWidth (cores[5]!) = 587504063972359 / 12080939062500000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[5]!) 587504063972359 12080939062500000 = true)

/-- The exact individual-width bound at core 7. -/
theorem checkedWidth6 : directWidth (cores[6]!) = 587504063972359 / 12080939062500000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[6]!) 587504063972359 12080939062500000 = true)

/-- The exact individual-width bound at core 8. -/
theorem checkedWidth7 : directWidth (cores[7]!) = 587504063972359 / 12080939062500000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[7]!) 587504063972359 12080939062500000 = true)

/-- The exact individual-width bound at core 9. -/
theorem checkedWidth8 : directWidth (cores[8]!) = 587504063972359 / 12080939062500000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[8]!) 587504063972359 12080939062500000 = true)

/-- The exact individual-width bound at core 10. -/
theorem checkedWidth9 : directWidth (cores[9]!) = 587504063972359 / 12080939062500000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[9]!) 587504063972359 12080939062500000 = true)

/-- The exact individual-width bound at core 11. -/
theorem checkedWidth10 : directWidth (cores[10]!) = 101611610340913 / 2255108625000000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[10]!) 101611610340913 2255108625000000 = true)

/-- The exact individual-width bound at core 12. -/
theorem checkedWidth11 : directWidth (cores[11]!) = 2804549158643 / 64431675000000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[11]!) 2804549158643 64431675000000 = true)

/-- The exact individual-width bound at core 13. -/
theorem checkedWidth12 : directWidth (cores[12]!) = 101611610340913 / 2255108625000000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[12]!) 101611610340913 2255108625000000 = true)

/-- The exact individual-width bound at core 14. -/
theorem checkedWidth13 : directWidth (cores[13]!) = 101611610340913 / 2255108625000000 :=
  exactWidthOK_sound (by decide +kernel :
    exactWidthOK (cores[13]!) 101611610340913 2255108625000000 = true)

end Erdos361.Certificates.T6Order50
