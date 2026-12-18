module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A5.Types
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Rows.T7.FourfoldFill
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Anchor A6: the generator gap at large minima

On multiples of 420 with `5/42 ≤ a ≤ 17/133` and `P(10/23) > 3/28`, no members have a limiting
scale `c` with `K ≤ c ≤ G = 9/28`, where `K = max(3s - 1, 3(s - a - B)/2)`: the top triple
through `s` modulo such a member carries at most `c/3` (`T7.topTriple_le`), and packing below
the last window gives `P(s) ≤ c/3 + (s - c - a)₊ ≤ B`.

A donor whose members share one class modulo `d` then loses the doubled gap `[K/2, G/2]` and,
translated by its top `b ≥ G/2`, the gap `[K - b, G - b]`. Its mass is at most the remaining
width per step, `d P ≤ K - a - G/2 + (K/2 - G + b)₊`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The generator gap at ten twenty-thirds.** On multiples of 420 with `5/42 ≤ a ≤ 17/133` and
`P(10/23) > 3/28`, no members have a limiting scale `c` with `7/23 ≤ c`,
`3(10/23 - a - 3/28)/2 ≤ c` and `c ≤ 9/28`. -/
theorem generatorGap_large (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 5 / 42 ≤ a) (ha' : a ≤ 17 / 133) (hm : 3 / 28 < P (10 / 23)) {y : ℕ → ℕ} {c : ℝ}
    (hy : ∀ᶠ n in U, y n ∈ S n) (hc : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 c))
    (hK : 7 / 23 ≤ c) (hK' : 3 * (10 / 23 - a - 3 / 28) / 2 ≤ c) (hG : c ≤ 9 / 28) : False := by
  -- The top triple through `10/23` modulo the member carries at most a third of it.
  have h3 := T7.topTriple_le hP h420 ⟨hy, hc, by linarith⟩ (t := 10 / 23) (by linarith)
    (by linarith) (by linarith) (by linarith)
  simp only [windowMass] at h3
  -- Below the last window, the prefix packs from the least scale.
  have hpre := A5.mul_profile_le_of_class hP (e := 1) (κ := 0) (c := 10 / 23 - c) (by linarith)
    (Eventually.of_forall fun n z _ _ _ => Subsingleton.elim _ _)
  rw [Nat.cast_one, one_mul] at hpre
  rcases max_cases 0 (10 / 23 - c - a) with ⟨hmx, -⟩ | ⟨hmx, -⟩ <;> rw [hmx] at hpre <;>
    linarith

/-- **The donor class.** If the members of `S` in `[1, E]` have difference step `d` from the
least positive member `x` and lie in `[x, y]`, they are in the class of `x` modulo `d`. -/
theorem natCast_eq_of_differenceStep {S : AddSubmonoid ℕ} {E d y z : ℕ} {ρ : ZMod d}
    (hstep : differenceStep (prefixMembers S E) (leastPositive S) = d)
    (hx : (leastPositive S : ZMod d) = ρ)
    (hI : prefixMembers S E ⊆ Finset.Icc (leastPositive S) y) (hz : z ∈ S) (hz0 : 0 < z)
    (hzE : z ≤ E) : (z : ZMod d) = ρ := by
  have hzX : z ∈ prefixMembers S E := mem_prefixMembers.mpr ⟨⟨hz0, hzE⟩, hz⟩
  have hdvd : d ∣ z - leastPositive S :=
    hstep ▸ (Finset.gcd_dvd (f := fun w => w - leastPositive S) hzX :
      differenceStep (prefixMembers S E) (leastPositive S) ∣ z - leastPositive S)
  have hle : leastPositive S ≤ z := (Finset.mem_Icc.mp (hI hzX)).1
  rw [← hx, ← Nat.sub_add_cancel hle, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd,
    zero_add]

/-- **A donor above a generator gap.** Suppose no members have a limiting scale in `[K, G]`,
with `0 ≤ K ≤ G`, and the positive members up to `c n` share one class modulo `d`. Let members
`y n` have scale `b ≤ c` with `G/2 ≤ b`, `a ≤ K - b` and `P(b) = P(c)`. Doubling a member and
adding `y n` to one leave the gaps `[K/2, G/2]` and `[K - b, G - b]`, so
`d P(c) ≤ K - a - G/2 + (K/2 - G + b)₊`. -/
theorem mul_profile_le_of_generatorGap (hP : StandingProfile U S P a) {K G b c : ℝ} {d : ℕ}
    {ρ : ZMod d} {y : ℕ → ℕ}
    (hgap : ∀ (z : ℕ → ℕ) (Y : ℝ), (∀ᶠ n in U, z n ∈ S n) →
      Tendsto (fun n => (z n : ℝ) / n) U (𝓝 Y) → K ≤ Y → Y ≤ G → False)
    (hK : 0 ≤ K) (hKG : K ≤ G) (hy : ∀ᶠ n in U, y n ∈ S n)
    (hb : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b)) (hGb : G / 2 ≤ b) (hbc : b ≤ c)
    (hab : a ≤ K - b) (hPb : P b = P c)
    (hcls : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ ⌊c * n⌋₊ → (z : ZMod d) = ρ) :
    d * P c ≤ K - a - G / 2 + max 0 (K / 2 - G + b) := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  have hmono := profile_monotone hP.toIsProfile
  have hPa : P a = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  -- The profile is flat across the doubled gap and the translated gap.
  have hdouble : P (G / 2) ≤ P (K / 2) := by
    by_contra! hlt
    obtain ⟨z, Y, hY₁, hY₂, hz, hzY⟩ := T3.exists_member_of_lt hP (by linarith) (by linarith) hlt
    exact hgap (fun n => z n + z n) (2 * Y) (hz.mono fun n hn => (S n).add_mem hn hn)
      ((hzY.const_mul 2).congr fun n => by push_cast; ring) (by linarith) (by linarith)
  have hshift : P (G - b) ≤ P (K - b) := by
    by_contra! hlt
    obtain ⟨z, Y, hY₁, hY₂, hz, hzY⟩ := T3.exists_member_of_lt hP (by linarith) (by linarith) hlt
    exact hgap (fun n => z n + y n) (Y + b)
      ((hz.and hy).mono fun n hn => (S n).add_mem hn.1 hn.2)
      ((hzY.add hb).congr fun n => by push_cast; ring) (by linarith) (by linarith)
  -- Each shell below `c` carries its width per step `d`.
  have hshell {τ σ : ℝ} (hτ : 0 ≤ τ) (hτσ : τ ≤ σ) (hσ : σ ≤ c) : d * (P σ - P τ) ≤ σ - τ :=
    T3.mul_shell_le_of_class hP hτ hτσ (fun _ => ρ) (hcls.mono fun n hn z hz h₁ h₂ =>
      hn z hz (by omega)
        (h₂.trans (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg n)))))
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h₁ := hshell (τ := G / 2) (σ := b) (by linarith) hGb hbc
  have h₂ := hshell (τ := a) (σ := K - b) ha hab (by linarith)
  rw [hPa, sub_zero] at h₂
  have h₃ := mul_le_mul_of_nonneg_left hdouble hd
  have h₄ := mul_le_mul_of_nonneg_left hshift hd
  rw [← hPb]
  rcases le_total (G - b) (K / 2) with hGK | hGK
  · have h₅ := hshell (τ := G - b) (σ := K / 2) (by linarith) hGK (by linarith)
    have := le_max_right 0 (K / 2 - G + b)
    linarith
  · have h₅ := mul_le_mul_of_nonneg_left (hmono hGK) hd
    have := le_max_left 0 (K / 2 - G + b)
    linarith

end Erdos361.A6
