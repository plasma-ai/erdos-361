module

public import Erdos361.Exact.QuarterBridgeLarge
public import Erdos361.Exact.QuarterBridgeShort
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two upper bounds for a positive minimum

Reflecting the outer shell after cutting the triple at its budget
gives the second bound. If either bound is attained, the first
part of the shell must be full. The fourfold parity interval
allows only half that mass.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem quarter_bridge_outer (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n)
    (hs : s < 4 / 9) (hm : s / 4 ≤ P s) (ha : 0 < a)
    (h : (9 * s - 2) / 14 ≤ a ∨ (4 - 3 * s) / 20 ≤ a)
    {t : ℝ} (ht : t = (1 + 2 * a) / 3) (hts : t < s)
    (hp : P t - P (t - 2 * a) ≤ 2 * a / 3) : False := by
  have hwidth := profile_sub_le hP.toIsProfile hts.le
  have hpos : 0 < P (t - 2 * a) := by linarith
  have hca : a < t - 2 * a := by
    by_contra! he
    exact hpos.ne' (profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ he)
  have href := reflectedShell_minimum hP ha 1 (by linarith) hts.le
  simp only [Nat.cast_one, one_mul] at href
  have hbound : 1 - 7 * a ≤ 6 * P (t - 2 * a) := by
    rcases h with h | h
    · linarith
    rcases le_max_iff.mp href with he | he <;> linarith
  obtain ⟨hw, ρ, hf⟩ := quarter_bridge_short hP hpos (by linarith) (by linarith)
    (by linarith) hbound
  obtain ⟨u, hu, hus, hua, hug⟩ : ∃ u : ℝ, t < u ∧ u < s ∧ u < 1 - 4 * a ∧ u - t < (4 - 9 * s) / 6 := by
    obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hts (lt_min (by linarith : t < 1 - 4 * a) (by linarith : t < t + (4 - 9 * s) / 6)))
    simp only [lt_min_iff] at hu'
    exact ⟨u, hu, hu'.1, hu'.2.1, by linarith [hu'.2.2]⟩
  have hhalf := quarter_bridge_half hP hev (hf 4 (by decide)) (by linarith) hu.le
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hwidth' := profile_sub_le hP.toIsProfile hus.le
  rcases h with h | h
  · linarith
  have href' := reflectedShell_minimum hP ha 1 (by linarith) hus.le
  simp only [Nat.cast_one, one_mul] at href'
  rcases le_max_iff.mp href' with he | he <;> linarith

theorem quarter_bridge_high (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 5 / 12 ≤ s) (hs1 : s < 4 / 9) (hm : s / 4 ≤ P s) :
    a < (9 * s - 2) / 14 ∧ a < (4 - 3 * s) / 20 := by
  have h₃ := quarter_bridge_large hP hS hs0 hs1 hm
  by_contra! hbad
  have h : (9 * s - 2) / 14 ≤ a ∨ (4 - 3 * s) / 20 ≤ a := by
    rcases lt_or_ge a ((9 * s - 2) / 14) with h | h
    · exact Or.inr (hbad h)
    exact Or.inl h
  have h210 := hS.mono fun _ h => h.1
  have hev := h210.mono fun _ hn => (by decide : 2 ∣ 210).trans hn
  have h₈ : 1 / 8 ≤ a := by rcases h with h | h <;> linarith
  have ha : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha
  -- The actual period `2x` and its pure triple.
  have h2x : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    refine ⟨hx.mem.mono fun n hn => ?_, ?_, by linarith⟩
    · show 2 * leastPositive (S n) ∈ S n
      rw [two_mul]
      exact (S n).add_mem hn hn
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hx.tendsto.const_mul 2
  have hpure (t : ℝ) (h₁ : 2 * a ≤ t) (h₂ : 3 * t ≤ 1 + 2 * a)
      (h₃ : 2 * a ≤ 6 * (1 - 4 * t + 3 * (2 * a))) : P t - P (t - 2 * a) ≤ 2 * a / 3 :=
    T3.pureTriple (by norm_num : 10 ∣ 210) U S P a _ (2 * a) t hP h210 h2x h₁ h₂ h₃
  rcases lt_or_ge ((1 + 2 * a) / 3) s with ht | ht
  · exact quarter_bridge_outer hP hev hs1 hm ha h rfl ht
      (hpure _ (by linarith) (by linarith) (by linarith))
  have hp := hpure s (by linarith) (by linarith) (by linarith)
  have hpos : 0 < P (s - 2 * a) := by linarith
  have h₁ : 3 * s / 10 ≤ a := by rcases h with h | h <;> linarith
  obtain ⟨hw, ρ, hf⟩ := quarter_bridge_short hP hpos (by linarith) (by linarith)
    (by linarith) (by linarith)
  have he : s = 5 / 12 := by rcases h with h | h <;> linarith
  have he' : a = 1 / 8 := by linarith
  rw [he, he', show (5 : ℝ) / 12 - 2 * (1 / 8) = 1 / 6 by norm_num] at hf hw
  have := quarter_bridge_parity hP hev (by linarith) hf
  rw [he] at hm
  exact this.not_ge hm

end Erdos361.Reciprocal
