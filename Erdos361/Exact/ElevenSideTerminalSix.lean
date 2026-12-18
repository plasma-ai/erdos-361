module

public import Erdos361.UpperBound.Rows.Row26.G27TerminalNine
import all Erdos361.UpperBound.Rows.Row26.G27TerminalSix
import Erdos361.UpperBound.Rows.Row26.G27TerminalSixEleven
import Erdos361.UpperBound.Rows.Row26.LeftHighSix
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sixth powers at equality on the order-eleven ramp

The rank comparison only needs the mass at 43/140 to exceed
the bound at 7/23. This still holds when the moving cutoff
attains its bound strictly to the right of 7/23.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared G27 Row26 Certificates Certificates.T5bSevenfold

theorem eleven_side_terminal_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs : 7 / 23 < s) (ha₀ : 63 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hP' : 71 / 1265 < P (43 / 140)) (hbudget : 6 * s - 1 ≤ 13 * a) :
    windowMass P a (s - 2 * a) ≤ (167 / 1000) * a := by
  by_contra! hviol
  let t := s - 2 * a
  have ha : 0 < a := by linarith
  have ht : 6 * t ≤ 1 + a := by dsimp [t]; linarith
  have hv : (167 / 1000 : ℝ) * a < windowMass P a t := hviol
  obtain ⟨e, T, b, w, B, he, hed, hstrict, -, hodd, heven, hB₀, hw, hmiss, hgrow, hT, hz, hfix⟩ :=
    Row3.exists_powerIndexOn (h := 6) hP (leastPositive_actualPeriod hP ha) hD
      (by decide) (by decide) (by norm_num) (by dsimp [t]; linarith) (by exact_mod_cast ht) hv
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hjN : 167 * e < 1000 * B.card := by
    exact_mod_cast (show (167 : ℝ) * e < 1000 * B.card by linarith)
  have hjlow : e < 6 * B.card := by omega
  have hrank : 6 * B.card ≤ e + if e % 2 = 0 then 2 else 3 := by
    split_ifs with he0
    · have := heven (by decide) he0
      omega
    · have := hodd (by decide) (by omega)
      omega
  have he₁ : e < 1500 := by split at hrank <;> omega
  have hj : B.card = row21SixRank e := by
    unfold row21SixRank
    split <;> simp_all <;> omega
  have hδ : row21SixDeficit e B.card ≤ 1 / 2 := by
    have hJ : (6 : ℚ) * B.card ≤ e + 3 := by
      exact_mod_cast (show 6 * B.card ≤ e + 3 by split at hrank <;> omega)
    unfold row21SixDeficit
    linarith only [hJ, Nat.cast_nonneg (α := ℚ) e]
  have hgap : (B.card : ℝ) * a - e * windowMass P a t < (row21SixDeficit e B.card : ℝ) * a := by
    simp only [row21SixDeficit, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    nlinarith only [mul_lt_mul_of_pos_left hv he']
  obtain ⟨hfull, hcases⟩ := row21Six_checked ⟨e, he₁⟩ he hed (by simpa only [← hj] using hjN)
  have hb := hfix.mono fun _ hn => hn.1
  have hB := hfix.mono fun _ hn => hn.2
  have hcore := hB.mono fun _ hn =>
    And.intro hn.1 (And.intro hn.2.2.1 hn.2.2.2.1)
  rcases hcases with hsmall | hreg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
    rcases hsmall with rfl | rfl | rfl | rfl
    · refine sixth_omission_false (Or.inl rfl) (by simpa [row21SixRank] using hj) hB₀ hmiss ?_
      obtain ⟨n, hbn, hn⟩ := (hb.and hD).exists
      rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
      exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 420).trans hn)
    · exact hP'.not_ge (terminal420_sixfold_eleven hP ha₀ ha₁ ht hv hT hz hb hcore hB₀
        (by simpa [row21SixRank] using hj) hmiss)
    · have h := sixteen_score (G := row21SixteenSpec) hP hD (by decide) ha
        (by norm_num [row21SixteenSpec, NQ.val_ofFrac]; linarith)
        (by norm_num [row21SixteenSpec, NQ.val_ofFrac]; linarith)
        (by norm_num [row21SixteenSpec, NQ.val_ofFrac]; linarith)
        (by norm_num [row21SixteenSpec]; linarith) (by decide) (by decide) (by decide)
        row21Sixteen_ok (by norm_num [row21SixteenSpec, NQ.val_ofFrac])
        hT hz hb hcore hB₀ (by simpa [row21SixRank] using hj) hmiss
      exact hP'.not_ge (by simpa [row21SixteenSpec, NQ.val_ofFrac] using h)
    · have hj₃ : B.card = 3 := by simpa [row21SixRank] using hj
      have hjR : (B.card : ℝ) = 3 := by exact_mod_cast hj₃
      have hdef : (B.card : ℝ) * a - 17 * windowMass P a t < (161 / 1000 : ℝ) * a := by
        rw [hjR]
        linarith
      have hfix' := hB.mono fun _ hn =>
        And.intro hn.1 (And.intro hn.2.1 (And.intro hn.2.2.1 hn.2.2.2.1))
      exact six_seventeen_false hP hT hz hb hfix' hB₀ hj₃ (by linarith) (by linarith)
  · have h := six_layers (c := 43 / 140) (l := 63 / 1000) (full := row21SixFull e) hP ha
        (by norm_num) (by simpa only [Rat.cast_div, Rat.cast_ofNat] using ha₀) (by norm_num) (by norm_num)
        ht hgap hT hz hb hB hw hgrow hδ (by simpa only [← hj] using hfull)
    rw [show ((43 / 140 : ℚ) : ℝ) = 43 / 140 by norm_num] at h
    have hreg' : sixScore (43 / 140) (63 / 1000) (row21SixDeficit e B.card) e B.card (row21SixFull e) ≤
        (e : ℚ) * (71 / 1265) := by simpa only [← hj] using hreg
    have hsR : ((sixScore (43 / 140) (63 / 1000) (row21SixDeficit e B.card) e B.card (row21SixFull e) : ℚ) : ℝ)
        ≤ (e : ℝ) * (71 / 1265) := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hreg'
    exact hP'.not_ge (le_of_mul_le_mul_right (h.trans (by simpa only [mul_comm] using hsR)) he')

end Erdos361.Reciprocal
