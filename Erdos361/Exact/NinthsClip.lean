module

public import Erdos361.Exact.NinthsLowData
import Erdos361.Exact.NinthsEvenTerminal
import Erdos361.UpperBound.Rows.Row18.LeftMiddle
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The clipped prefix at four ninths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The donor carries at least a quarter of its length. Neither triple can put the
whole donor below its purity height, which would allow at most an eighth. -/
private theorem ninths_clip_triple (D : NinthsData U S P a) (ha : 2 / 21 ≤ a) (hu : a < 1 / 9)
    (hp : 1 / 9 - a ≤ P (4 / 9 - 3 * a)) {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u)
    (huτ : u ≤ (1 + 7 * a) / 4) (hsum : u + v = 2 * ((1 + 7 * a) / 4) - 2 * a) :
    windowMass P a ((1 + 7 * a) / 4) + windowMass P a u + windowMass P a v ≤
      a + 7 * (1 / 9 - a) / 32 := by
  by_contra! hgt
  let δ := windowMass P a ((1 + 7 * a) / 4) + windowMass P a u + windowMass P a v - a
  have h := Row18.triple_pure D.hP (D.hS.mono fun _ h => h.1) (by linarith)
    hvu huτ hv (by linarith) (by linarith) (δ := δ) (by unfold δ; linarith)
    (by unfold δ; ring) (4 / 9 - 3 * a) (by linarith) (by linarith) (by unfold δ; linarith)
  linarith

/-- Reflect the shell in the target minus a member just above the clipped prefix.
The small margin allows equality in the donor mass estimate. -/
private theorem ninths_clip_shell (D : NinthsData U S P a) (ha : 2 / 21 ≤ a) (hu : a < 1 / 9)
    (hp : 1 / 9 - a ≤ P (4 / 9 - 3 * a)) (hQ : P (a + (1 - 9 * a) / 4) ≤ (1 - 9 * a) / 16) :
    P (4 / 9) - P ((1 + 7 * a) / 4) ≤ 41 * (1 / 9 - a) / 32 := by
  by_contra! hgt
  set r := 1 / 9 - a with hr
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (show (0 : ℝ) < r / 4 by linarith)
    (sub_pos.mpr hgt))
  obtain ⟨hε₁, hε₂⟩ := lt_min_iff.mp hε'
  have hband : P (a + (1 - 9 * a) / 4) < P (a + 57 * r / 16 + ε) := by
    have := profile_sub_le D.hP.toIsProfile
      (show a + 57 * r / 16 + ε ≤ 4 / 9 - 3 * a by linarith)
    linarith
  obtain ⟨z, Y, hαY, hYβ, hzS, hzY⟩ :=
    T3.exists_member_of_lt D.hP (by linarith) (by linarith) hband
  have hrefl := T3.shell_le_of_reflect_mem D.hP hzS hzY (s := 4 / 9)
    (δ := 4 / 9 - (1 + 7 * a) / 4) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hrefl
  exact (max_lt (by linarith) (by linarith)).not_ge hrefl

/-- The clipped prefix has length `(1 - 9a)/4`. If it carried more than one
quarter of that length, its Lev parameters would satisfy `d j ≤ 3`. -/
private theorem ninths_clip_prefix {b : ℝ} {y : ℕ → ℕ}
    (D : NinthsData U S P a) (ha : 2 / 21 ≤ a) (hu : a < 1 / 9)
    (hbc : b ≤ 4 / 9 - 3 * a) (hw : 7 * (1 / 9 - a) / 2 ≤ b - a)
    (hy : ∀ᶠ n in U, y n ∈ S n) (hb : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hsh : 1 / 9 - a ≤ P (4 / 9) - P ((1 + 7 * a) / 4)) :
    P (a + (1 - 9 * a) / 4) ≤ (1 - 9 * a) / 16 := by
  by_contra! hp
  set c := a + (1 - 9 * a) / 4 with hc
  obtain ⟨d, j, ρ, _, b', hd, hj, -, hbc', -, hwLo, hwHi, -, -, hfill⟩ :=
    T3.prefixLevBlock D.hP (show 0 ≤ c by linarith) (by linarith)
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ P c by linarith)]
  -- Append copies of the longer prefix maximum to a filled interval.
  have hword (k : ℕ) (hk : 2 * j ≤ k) (p : ℕ)
      (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ + p * (y n : ZMod d))
      (hM1 : (p : ℝ) * b < 1) :
      1 - p * b ≤ k * a + 2 * j * (b' - a) - j * (j + 1) * d * P c ∨
        k * a + (k - 2 * j) * (b' - a) + j * (j + 1) * d * P c ≤ 1 - p * b := by
    refine T3.word_le D.hP (hfill k hk) (m := fun n => p * y n) ?_ ?_ hM1
    · filter_upwards [hres, hy] with n hn hyn
      exact ⟨by simpa using (S n).nsmul_mem hyn p, by rw [Nat.cast_mul, hn]⟩
    · refine (hb.const_mul (p : ℝ)).congr fun n => ?_
      push_cast
      ring
  have h1res (k p : ℕ) (σ : ZMod 1) :
      ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * σ + p * (y n : ZMod 1) :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  have hd3 : d ≤ 3 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj3 : j ≤ 3 := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> (try omega) <;> norm_num at hwLo hwHi
  · -- At type (1,1), use either one or two copies of the longer maximum.
    rcases hword 8 (by norm_num) 1 (h1res _ _ ρ) (by push_cast; linarith) with h | h
    · push_cast at h
      linarith
    push_cast at h
    rcases hword 7 (by norm_num) 2 (h1res _ _ ρ) (by push_cast; linarith) with h' | h' <;>
      push_cast at h' <;> linarith
  · rcases hword 9 (by norm_num) 0 (h1res _ _ ρ) (by norm_num) with h | h <;>
      push_cast at h <;> linarith
  · rcases hword 9 (by norm_num) 0 (h1res _ _ ρ) (by norm_num) with h | h <;>
      push_cast at h <;> linarith
  · -- At type (2,1), compare the terminal count with two parity intervals.
    have h5 := ninths_even_terminal D hu (hfill 5 (by norm_num)) (m := fun _ => 0)
      (M := 0) (Eventually.of_forall fun n => (S n).zero_mem) (by simp)
      (by norm_num) hsh (by push_cast; linarith)
    push_cast at h5
    have h4 := ninths_even_terminal D hu (hfill 4 (by norm_num)) hy hb
      (by linarith) hsh (by push_cast; linarith)
    push_cast at h4
    linarith
  · have h3 : ∀ᶠ n : ℕ in U, (n : ZMod 3) = 0 := D.hS.mono fun n hn =>
      (ZMod.natCast_eq_zero_iff n 3).mpr ((by norm_num : 3 ∣ 210).trans hn.1)
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod 3) = (9 : ℕ) * ρ + (0 : ℕ) * (y n : ZMod 3) := by
      filter_upwards [h3] with n hn
      rw [hn, show ((9 : ℕ) : ZMod 3) = 0 by decide, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    rcases hword 9 (by norm_num) 0 hres (by norm_num) with h | h <;>
      push_cast at h <;> linarith

/-- For the wide donors of types (1,3), (1,4) and (2,2), the shell, the clipped
prefix and the intervening three windows together carry less than one ninth. -/
theorem ninths_clip {b : ℝ} {d j : ℕ} {ρ : ZMod d} {y : ℕ → ℕ}
    (D : NinthsData U S P a) (hc : NinthsCap U S P) (ha : 2 / 21 ≤ a) (hu : a < 1 / 9)
    (hp : 1 / 9 - a ≤ P (4 / 9 - 3 * a)) (L : NinthsLev U S P a b d j ρ y)
    (hw : 7 * (1 / 9 - a) / 2 ≤ b - a) (h10 : 10 * (1 / 9 - a) ≤ a) : False := by
  have hQ := ninths_clip_prefix D ha hu L.hbc hw
    (L.hev.mono fun _ h => (mem_prefixMembers.mp h.1).2) L.hbLim
    (ninths_terminal_count D hc ha hu)
  have hsh := ninths_clip_shell D ha hu hp hQ
  have hT₁ := ninths_clip_triple D ha hu hp (u := (1 + 7 * a) / 4)
    (v := (1 + 7 * a) / 4 - 2 * a) (by linarith) (by linarith) le_rfl (by ring)
  have hT₂ := ninths_clip_triple D ha hu hp (u := (1 + 7 * a) / 4 - a)
    (v := (1 + 7 * a) / 4 - a) (by linarith) le_rfl (by linarith) (by ring)
  have hpair := hc (leastPositive_actualPeriod D.hP (by linarith))
    ((1 + 7 * a) / 4 - a) ((1 + 7 * a) / 4 - 2 * a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hτ3 : (1 + 7 * a) / 4 - 2 * a - a = a + (1 - 9 * a) / 4 := by ring
  have hτ2 : (1 + 7 * a) / 4 - a - a = (1 + 7 * a) / 4 - 2 * a := by ring
  simp only [windowMass, hτ3, hτ2] at hT₁ hT₂ hpair
  linarith [D.hm]

end Erdos361.Reciprocal
