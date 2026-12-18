module

public import Erdos361.Exact.ThirteenJoinData
import Erdos361.Exact.ThirteenJoinLev
import Erdos361.Exact.ThirteenJoinLevShell
import all Erdos361.UpperBound.Rows.Row26.G27ShellGates
import all Erdos361.UpperBound.Rows.Row26.G27ShortPowers
import Erdos361.UpperBound.Rows.T5b.MixedSix
import Erdos361.UpperBound.Rows.T5b.PureSix
import Erdos361.UpperBound.Rows.T5b.Removed
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short prefixes at the order-thirteen transition

Equality at 11/36 still exceeds the fixed thresholds for the sixth
and seventh powers. Pairing the top windows and trimming the mixed
region gives lower bounds for the shorter prefixes.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared G27 Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem short_early (D : ThirteenJoinData U S P a)
    (ha : 1 / 25 ≤ a) (hb : a ≤ 43 / 1050) :
    windowMass P a (11 / 36 - 4 * a) ≤ 4 / 25 * a := by
  have h := T5b.sevenfoldGate shortSevenEarly_ok D.hP D.hS
    (by simpa [shortSevenEarly, NQ.val_ofFrac] using ha)
    (by simpa [shortSevenEarly, NQ.val_ofFrac] using hb)
    (by simpa [shortSevenEarly, NQ.val_ofFrac] using D.hR')
    (by linarith : 0 ≤ 11 / 36 - 4 * a)
    (by norm_num [shortSevenEarly, NQ.val_ofFrac]; linarith)
    (by linarith) (fun _ _ _ he => by simp [shortSevenEarly] at he)
  simpa [shortSevenEarly] using h

private theorem short_middle (D : ThirteenJoinData U S P a)
    (ha : 43 / 1050 ≤ a) (hb : a ≤ 21 / 500) :
    windowMass P a (11 / 36 - 4 * a) ≤ 3 / 20 * a := by
  have h := T5b.sevenfoldGateRemoved shortSevenMiddle_ok D.hP D.hS
    (by simpa [shortSevenMiddle, NQ.val_ofFrac] using ha)
    (by simpa [shortSevenMiddle, NQ.val_ofFrac] using hb)
    (by simpa [shortSevenMiddle, NQ.val_ofFrac] using D.hR')
    (by linarith : 0 ≤ 11 / 36 - 4 * a)
    (by norm_num [shortSevenMiddle, NQ.val_ofFrac]; linarith)
    (by linarith) (fun _ _ _ he => by simp [shortSevenMiddle] at he)
  simpa [shortSevenMiddle] using h

private theorem short_late (D : ThirteenJoinData U S P a)
    (ha : 21 / 500 ≤ a) (hb : a ≤ 2 / 45) :
    windowMass P a (11 / 36 - 4 * a) ≤ 37 / 250 * a := by
  have h := T5b.sevenfoldGateRemoved shortSevenLate_ok D.hP D.hS
    (by simpa [shortSevenLate, NQ.val_ofFrac] using ha)
    (by simpa [shortSevenLate, NQ.val_ofFrac] using hb)
    (by simpa [shortSevenLate, NQ.val_ofFrac] using D.hR')
    (by linarith : 0 ≤ 11 / 36 - 4 * a)
    (by norm_num [shortSevenLate, NQ.val_ofFrac]; linarith)
    (by linarith) (fun _ _ _ he => by simp [shortSevenLate] at he)
  simpa [shortSevenLate] using h

private theorem short_shell (D : ThirteenJoinData U S P a)
    (ha : 107 / 2000 ≤ a) (hb : a ≤ 59 / 1050) :
    windowMass P a (11 / 36 - 3 * a) ≤ 4 / 25 * a := by
  have h := T5b.sevenfoldGate shellSeven_ok D.hP D.hS
    (by simpa [shellSeven, NQ.val_ofFrac] using ha)
    (by simpa [shellSeven, NQ.val_ofFrac] using hb)
    (by simpa [shellSeven, NQ.val_ofFrac] using D.hR')
    (by linarith : 0 ≤ 11 / 36 - 3 * a)
    (by norm_num [shellSeven, NQ.val_ofFrac]; linarith)
    (by linarith) (fun _ _ _ he => by simp [shellSeven] at he)
  simpa [shellSeven] using h

private theorem short_mixed (D : ThirteenJoinData U S P a)
    (ha : 43 / 1000 ≤ a) (hb : a ≤ 2 / 45)
    (hp : WindowPairCapUpTo P a (11 / 36)) : 73 * a / 500 ≤ P (11 / 36 - 5 * a) := by
  have h420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    D.hS.mono fun _ hn => ⟨(by decide : 420 ∣ 4620).trans hn.1, hn.2⟩
  have h6 : 2 * windowMass P a (11 / 36 - 3 * a) + windowMass P a (11 / 36 - 4 * a)
      ≤ 14 / 25 * a := by
    refine T5b.mixedSixGate_of_widths shortMixed_ok D.hP h420 (by linarith) ?_
      (by linarith) (by linarith) (by linarith) (by linarith)
    intro e he
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    norm_num [shortMixedTotal, NQ.val_ofFrac, Nat.cast_mul]
    nlinarith only [mul_lt_mul_of_pos_left D.hT he']
  have h7 := short_late D (by linarith) hb
  let c := 1 / 4 + 5 * a / 4
  have hc : c ≤ 11 / 36 := by dsimp [c]; linarith
  have hthree := reverseWindowsUpTo D.hP.toIsProfile D.ha.le (by norm_num) hp c 3 hc
    (by linarith) (by norm_num [c]; linarith)
  rw [sum_windowMass_range] at hthree
  norm_num at hthree
  have htrim := profile_sub_le D.hP.toIsProfile hc
  have hrest := profile_monotone D.hP.toIsProfile (sub_le_sub_right hc (3 * a))
  simp only [windowMass, show 11 / 36 - 3 * a - a = 11 / 36 - 4 * a by ring,
    show 11 / 36 - 4 * a - a = 11 / 36 - 5 * a by ring] at h6 h7
  dsimp [c] at hthree htrim hrest
  linarith only [D.hm, hthree, htrim, hrest, h6, h7]

private theorem short_five (D : ThirteenJoinData U S P a) (ha : 1 / 25 ≤ a)
    (hp : WindowPairCapUpTo P a (11 / 36)) {r : ℝ}
    (h7 : windowMass P a (11 / 36 - 4 * a) ≤ r * a) :
    1 / 18 - (1 + r) * a ≤ P (11 / 36 - 5 * a) := by
  have hfour := reverseWindowsUpTo D.hP.toIsProfile D.ha.le (by norm_num) hp (11 / 36) 4
    le_rfl (by linarith) (by norm_num; linarith)
  rw [sum_windowMass_range] at hfour
  norm_num at hfour
  rw [windowMass, show 11 / 36 - 4 * a - a = 11 / 36 - 5 * a by ring] at h7
  linarith only [D.hm, hfour, h7]

theorem thirteen_join_short (D : ThirteenJoinData U S P a) (ha : 1 / 25 ≤ a) (hb : a ≤ 59 / 1050)
    (hp : WindowPairCapUpTo P a (11 / 36)) : False := by
  rcases le_total a (43 / 1050) with h₁ | h₁
  · have h := short_five D ha hp (short_early D ha h₁)
    linarith only [h, thirteen_join_short_lev1 D ha h₁]
  rcases le_total a (21 / 500) with h₂ | h₂
  · have h := short_five D ha hp (short_middle D h₁ h₂)
    linarith only [h, thirteen_join_short_lev2 D h₁ h₂]
  rcases le_total a (43 / 1000) with h₃ | h₃
  · have h := short_five D ha hp (short_late D h₂ (by linarith))
    linarith only [h, thirteen_join_short_lev3 D h₂ h₃]
  rcases le_total a (2 / 45) with h₄ | h₄
  · exact (thirteen_join_short_lev4 D h₃ h₄).not_ge (short_mixed D h₃ h₄ hp)
  have hthree := reverseWindowsUpTo D.hP.toIsProfile D.ha.le (by norm_num) hp (11 / 36) 3
    le_rfl (by linarith) (by norm_num; linarith)
  rw [sum_windowMass_range] at hthree
  norm_num at hthree
  rcases le_total a (107 / 2000) with h₅ | h₅
  · have h420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
      D.hS.mono fun _ hn => ⟨(by decide : 420 ∣ 4620).trans hn.1, hn.2⟩
    have h6 := T5b.pureSixGate (t := 11 / 36 - 3 * a) D.hP h420
      (by linarith) (by linarith) D.hR (by linarith) (by linarith)
    rw [windowMass, show 11 / 36 - 3 * a - a = 11 / 36 - 4 * a by ring] at h6
    linarith only [D.hm, hthree, h6, thirteen_join_short_lev5 D h₄ h₅]
  · have h7 := short_shell D h₅ hb
    rw [windowMass, show 11 / 36 - 3 * a - a = 11 / 36 - 4 * a by ring] at h7
    linarith only [D.hm, hthree, h7, thirteen_join_short_lev6 D h₅ hb]

end Erdos361.Reciprocal
