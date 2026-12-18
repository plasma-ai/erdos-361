module

public import Erdos361.UpperBound.Anchors.A15.PureSupport
import all Erdos361.UpperBound.Anchors.A15.PureEightProfile
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.Certificates.A15Powers.Order11
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The eighth-power bound at equality on multiples of 420

Both exceptional orders have physical scores strictly below 3/56.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared A15 Certificates Certificates.A15Powers

theorem ordinary420_pureEight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 27 / 1000 ≤ a) (hhi : a ≤ 1223 / 29260)
    (hm : 3 / 56 ≤ P (921 / 3080)) {t : ℝ} (ht : 0 ≤ t) (hbudget : 8 * t ≤ 1 + a) :
    windowMass P a t ≤ 31 / 200 * a := by
  by_contra! hviol
  have ha : 0 < a := by linarith only [hlo]
  let x := fun n => leastPositive (S n)
  have hx₀ : ∀ᶠ n in U, 0 < x n := hclass.mono fun _ hn => hn.2
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP hx₀ ha
  obtain ⟨e, T, he, hT, hz, hquot⟩ := exists_actualEightfold_of_excess hP ha hclass ht hbudget hviol
  have hact : ∀ᶠ n in U, ActualEightfoldQuotient (S n) n (x n) e (T n) :=
    hquot.mono fun _ hn => hn.2.2
  rcases he with rfl | rfl
  · have : Fact eightEleven.order.Prime := ⟨by decide⟩
    have hrank : ∀ᶠ n in U, ((rowResidues (S n) (x n) (T n)).image
        (ZMod.cast : ZMod (x n) → ZMod eightEleven.order)).card = 2 :=
      hact.mono fun _ hn => by
        obtain ⟨_, _, _, _, _, hr⟩ := hn
        exact hr.elim And.right (fun h => by omega)
    have h := pure_eight_gate_score (g := eightEleven) (rate := 31 / 100)
      hP hx hx₀ hT hz hact hrank (by linarith only [hviol]) hbudget
      (by simpa [eightEleven, NQ.val_ofFrac] using hlo)
      (by norm_num [eightEleven, NQ.val_ofFrac])
      (by simpa [eightEleven, NQ.val_ofFrac] using hhi)
      (by norm_num [eightEleven, NQ.val_ofFrac]) rfl rfl rfl
      (by norm_num [eightEleven, NQ.val_ofFrac])
      (by norm_num [eightEleven, NQ.val_ofFrac])
      (by norm_num [eightEleven, NQ.val_ofFrac]) score_eleven
    norm_num [eightEleven, NQ.val_ofFrac] at h
    linarith only [hm, h]
  · have h := orderNineteen_pureEight_profile hP hx hx₀ hT hz hact
      (by linarith only [hlo]) hhi hbudget (by linarith only [ha, hviol])
    linarith only [hm, h]

end Erdos361.Reciprocal
