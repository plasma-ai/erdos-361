module

public import Erdos361.Certificates.Row25Missing13.Cover
public import Erdos361.UpperBound.Anchors.A11.Statement

/-! # Anchor A11 for row 25

On multiples of `4620`, from least-element scale `1/40` on, the bounded quotients carry mass at
most `(3s - 1/4)/13` at every cutoff `s` of row 25, by the certificate
`Erdos361/Certificates/Row25Missing13`.
-/

@[expose] public section

namespace Erdos361.A11

/-- **A11 for row 25.** At a cutoff `41/180 ≤ s ≤ 47/200` on multiples of `4620`, from scale
`1/40` on, the bounded quotients carry mass at most `3s/13 - 1/52`. -/
theorem fourFullWidthBound_row25 {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    FourFullWidthBound 4620 s (1 / 40) (3 / 13 * s - 1 / 52) := by
  intro e b _ A a w he hb hbe hdvd hgcd h0 hmiss haper ha hw
  exact Certificates.Row25Missing13.missing13_width_bound hs hs' he hb hbe hdvd hgcd h0 hmiss
    haper ha ⟨hw.nonneg, hw.offSupport, hw.site, hw.translation, hw.disjunction⟩

end Erdos361.A11
