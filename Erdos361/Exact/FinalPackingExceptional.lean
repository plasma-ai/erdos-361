module

public import Erdos361.Exact.FinalPackingTranslate
import Erdos361.Exact.FinalPackingDouble
import Erdos361.Exact.FinalPackingTriple
import Mathlib.Tactic.Linarith

/-!
# The remaining equality patterns in the lower packing certificates

The unit pattern contradicts translation. Both parameter-four
patterns force minimal doubling for the same shorter prefix.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t L H : ℝ}

/-- Translating the gap puts the entire mass below the shorter cutoff.
The equality in triple growth then puts the omitted target in the tenfold sum. -/
theorem final_packing_four (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (D : PackingPrefix U S P a t) (hp : 0 < P t)
    (hd : D.d = 1) (hk : D.k = 4) (hL : 0 < L) (hH : L ≤ H)
    (hwidth : 2 * L < D.b - a) (hshort : L < 3 * P t)
    (hlo : 10 * a < 1) (hhi : 1 < 10 * (a + P t))
    (hm : P (a + H) = P t) (hg : P (2 * a + L) = P (2 * a + H))
    (h3 : P (3 * D.b) - P (3 * a) = 6 * P t) : False := by
  have h := (final_packing_translate hP ha hL.le hH hg).trans hm
  exact final_packing_double hP h420 (by linarith : 0 ≤ a + L) hp h (by linarith) hlo hhi
    (final_packing_triple hP D hp hd hk hL hwidth h h3)

/-- Two strict tests that any surviving short prefix must pass. -/
def FinalPackingStrict (D : PackingPrefix U S P a (s - 3 * a)) : Prop :=
  let p := P (s - 3 * a)
  let w := D.b - a
  let l := 1 - 2 * s - a
  let u := s - 25 * a / 6
  (p < w → P (2 * a) < P (2 * a + 2 * (w - p))) ∧
  (D.d = 1 → D.k = 4 → 2 * l < w → l < 3 * p → l < u →
    10 * a < 1 → 1 < 10 * (a + p) → P (a + u) = p →
    P (2 * a + l) = P (2 * a + u) → P (3 * D.b) - P (3 * a) ≠ 6 * p)

theorem final_packing_strict (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hu : s < 4 / 9) (ha : 0 < a) (ht : a < 27 / 250)
    (D : PackingPrefix U S P a (s - 3 * a)) (hp : 0 < P (s - 3 * a)) :
    FinalPackingStrict D := by
  refine ⟨final_packing_unit_growth hP ha D hp, ?_⟩
  intro hd hk hw hs hl hlo hhi hm hg
  exact final_packing_four hP h420 ha D hp hd hk (by linarith only [hu, ht])
    hl.le hw hs hlo hhi hm hg

end Erdos361.Reciprocal
