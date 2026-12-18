module

public import Erdos361.UpperBound.Rows.Row26.G27TerminalNine
import all Erdos361.UpperBound.Rows.Row26.G27TerminalSix
import Erdos361.UpperBound.Rows.Row26.LeftHighSix
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sixth powers at the order-thirteen transition

The power support comparison uses only the strict lower bound
33/598 at 11/36. The mass 1/18 at the transition exceeds this.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared G27 Row26 Certificates Certificates.T5bSevenfold

theorem thirteen_join_terminal_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₁ : a ≤ 327 / 5000)
    (hP' : 33 / 598 < P (11 / 36)) (hband : 36 * Row26.bound s ≤ 31 * a) :
    windowMass P a (s - 2 * a) ≤ a / 6 := by
  by_contra! hviol
  have ha₀ : (sharpMin : ℝ) ≤ a := by
    unfold Row26.bound at hband
    norm_num [sharpMin]; linarith
  have ha : 0 < a := by norm_num [sharpMin] at ha₀; linarith
  let t := s - 2 * a
  have ht₆ : 6 * t ≤ 1 + a := by
    dsimp [t]
    unfold Row26.bound at hband
    linarith
  have hv : (1 / 6 : ℝ) * a < windowMass P a t := by dsimp [t]; linarith
  obtain ⟨e, T, b, w, B, he, hed, hstrict, -, hodd, heven, hB₀, hw, hmiss, hgrow, hT, hz, hfix⟩ :=
    Row3.exists_powerIndexOn (h := 6) hP (leastPositive_actualPeriod hP ha) hD
      (by decide) (by decide) (by norm_num) (by dsimp [t]; linarith)
      (by exact_mod_cast ht₆) hv
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hj : e < 6 * B.card := by exact_mod_cast (show (e : ℝ) < 6 * B.card by linarith)
  have hrank : 6 * B.card ≤ e + if e % 2 = 0 then 2 else 3 := by
    split_ifs with he0
    · have := heven (by decide) he0
      omega
    · have := hodd (by decide) (by omega)
      omega
  have hcardR : (6 : ℚ) * B.card ≤ e + 3 := by
    exact_mod_cast (show 6 * B.card ≤ e + 3 by split at hrank <;> omega)
  have hδ₁ : sharpDeficit e B.card ≤ 1 / 2 := by
    unfold sharpDeficit
    linarith
  have hb := hfix.mono fun _ hn => hn.1
  have hB := hfix.mono fun _ hn => hn.2
  have hcore := hB.mono fun _ hn =>
    And.intro hn.1 (And.intro hn.2.2.1 hn.2.2.2.1)
  have hv' : a / 6 < windowMass P a t := hviol
  by_cases he₁ : 100 ≤ e
  · exact hP'.not_ge (sharp_large hP ha₀ ht₆ hv' he₁ hj hδ₁ hT hz hb hB hw (hgrow 5 (by decide) (by decide)))
  have her : e < 100 := by omega
  have hjr : B.card < 18 := by split at hrank <;> omega
  rcases sharpSix_checked ⟨e, her⟩ ⟨B.card, hjr⟩ he hed hj hrank with hsmall | hregular
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
    rcases hsmall with rfl | rfl | rfl
    · norm_num at hrank
      refine sixth_omission_false (Or.inl rfl) (by omega) hB₀ hmiss ?_
      obtain ⟨n, hbn, hn⟩ := (hb.and hD).exists
      rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
      exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 4620).trans hn)
    · norm_num at hrank
      have h := sixteen_score (G := sharpSixteenSpec) hP hD (by decide) ha
        (by simpa [sharpSixteenSpec, sharpMin, NQ.val_ofFrac] using ha₀)
        (by norm_num [sharpSixteenSpec, NQ.val_ofFrac]; linarith)
        (by norm_num [sharpSixteenSpec, NQ.val_ofFrac]; linarith)
        (by norm_num [sharpSixteenSpec]; linarith) (by decide) (by decide) (by decide)
        sharpSixteen_ok (by norm_num [sharpSixteenSpec, NQ.val_ofFrac])
        hT hz hb hcore hB₀ (by omega) hmiss
      exact hP'.not_ge (by simpa [sharpSixteenSpec, NQ.val_ofFrac] using h)
    · norm_num at hrank
      have hj₃ : B.card = 3 := by omega
      have hjR : (B.card : ℝ) = 3 := by exact_mod_cast hj₃
      have hdef : (B.card : ℝ) * a - 17 * windowMass P a t < a / 6 := by rw [hjR]; linarith
      have hfix' := hB.mono fun _ hn =>
        And.intro hn.1 (And.intro hn.2.1 (And.intro hn.2.2.1 hn.2.2.2.1))
      exact six_seventeen_false hP hT hz hb hfix' hB₀ hj₃ (by linarith)
        (by norm_num [sharpMin] at ha₀; linarith)
  · apply hP'.not_ge
    have hcast : ((sharpDeficit e B.card : ℚ) : ℝ) = (B.card : ℝ) - e / 6 := by simp [sharpDeficit]
    have hgap : (B.card : ℝ) * a - e * windowMass P a t < (sharpDeficit e B.card : ℝ) * a := by
      rw [hcast]
      nlinarith only [mul_lt_mul_of_pos_left hv' he']
    have hfull : (e == 23) = true → sharpDeficit e B.card ≤ 5 / 12 := by
      intro h
      have he23 := Nat.eq_of_beq_eq_true h
      subst e
      norm_num at hj hrank
      have hj₄ : B.card = 4 := by omega
      norm_num [sharpDeficit, hj₄]
    have h := six_layers (c := 11 / 36) (l := sharpMin) (full := e == 23) hP ha
      (by norm_num [sharpMin]) ha₀ (by norm_num [sharpMin]) (by norm_num) ht₆ hgap
      hT hz hb hB hw hgrow hδ₁ hfull
    rw [show ((11 / 36 : ℚ) : ℝ) = 11 / 36 by norm_num] at h
    have hsR : ((sharpSixScore e B.card : ℚ) : ℝ) ≤ (e : ℝ) * (33 / 598) := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hregular
    exact le_of_mul_le_mul_right (h.trans (by simpa [sharpSixScore, mul_comm] using hsR)) he'

end Erdos361.Reciprocal
