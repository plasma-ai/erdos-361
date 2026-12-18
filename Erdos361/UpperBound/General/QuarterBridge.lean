module

public import Erdos361.UpperBound.General.LeastWindows
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The quarter bridge

Take a cutoff `s` with `4 a < s ≤ 5 a`, least windows `z i` with tops `t i = s - i a`, and the
short donor `p = P(t₃)`. Then `P(s) = U₂/2 + (z₁ + z₂)/2 + z₁/2 + p` with `U₂ = 2 z₀ + z₂`.
The pair cap bounds `z₁ + z₂`, the pure triple bounds `z₁`, and the repeated-slot triple
bounds `U₂`.

* If `U₂ > a`, the saturated triple `(t₀, t₀, t₂)` has purity height `H₄ + e δ` above `t₃`,
  so the whole short donor has label zero and `p ≤ (s - 4 a)/8`.
* If `U₂ ≤ a`, strict excess bounds `p` below. Either the site bound `p ≤ s - 4 a` closes the
  case, or the fourfold Lev block of the short donor fills `(s n, σ n]` for `σ = s + a - B`,
  and four reversed windows below `σ` contradict the filled mass.

The bound on `z₁` is a hypothesis `z₁ ≤ a/3 + D`. The pure triple supplies it with `D = 0`;
rows 6 and 24 supply a defective bound. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- The gates of the Lev filling in the unsaturated case. With `p₀ = B - 11 a/12 - D/2` and
`σ = s + a - B`: the short donor's width is at most `2 p₀`, `σ ≥ s`, the fourfold block reaches
`σ`, and four reversed windows fit below `σ`. -/
def QuarterFillGates (s B a D : ℝ) : Prop :=
  s - 4 * a ≤ 2 * (B - 11 * a / 12 - D / 2) ∧ B ≤ a ∧
    s + a - B ≤ 4 * a + 4 * (B - 11 * a / 12 - D / 2) ∧
    3 * a ≤ s + a - B ∧ s + a - B ≤ 5 * a ∧ 4 * (s + a - B) ≤ 1 + 7 * a

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The targets, normalized, tend to one. -/
theorem tendsto_natCast_div_self (hl : (U : Filter ℕ) ≤ atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hl (eventually_gt_atTop 0)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  simp [hn']

/-- **The repeated-top triple saturates only with a pure short donor.** If the triple
`(t₀, t₀, t₂)` has mass above `a` within budget, and the purity height `H₄ = 1 - 3 s + 4 a`
is at least `t₃`, then the short donor has label zero modulo an order `e ≥ 8`, so
`8 P(t₃) ≤ (s - 4 a)₊`. -/
theorem shortDonor_le_of_repeatedTop (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) {s : ℝ} (h3a : 3 * a ≤ s) (hs3 : s - 3 * a ≤ 1)
    (hbudget : 3 * s - 2 * a ≤ 1 + a) (hpure : s - 3 * a ≤ 1 - 3 * s + 4 * a)
    (hsat : a < 2 * leastWindow P s a 0 + leastWindow P s a 2) :
    8 * P (s - 3 * a) ≤ max 0 (s - 4 * a) := by
  have hy := leastPositive_actualPeriod hP ha
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  set t : Fin 3 → ℝ := ![s, s, s - 2 * a] with htdef
  have hsumt : ∑ i, t i = 3 * s - 2 * a := by
    simp only [htdef, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hP.le_atTop) (by linarith)
    (fun i => by fin_cases i <;> simp [htdef] <;> linarith) (by rw [hsumt]; linarith)
  set δ := 2 * leastWindow P s a 0 + leastWindow P s a 2 - a
  have hsum : ∑ i, windowMass P a (t i) = a + δ := by
    simp only [htdef, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, δ, leastWindow, leastWindowTop,
      Nat.cast_zero, Nat.cast_ofNat, zero_mul, sub_zero]
    ring
  obtain ⟨e, b, A, θ, he, -, hθ, -, ⟨-, he8⟩, -, -, -, hpure'⟩ := saturatedTriple U S P a y a δ
    t T hP h420 hy hTlim hTbud (fun i j h => Eventually.of_forall (hTnest i j h)) hsum
    (by simp only [δ]; linarith)
  rw [hsumt] at hpure'
  have : NeZero e := ⟨he.ne'⟩
  have hfloor : Tendsto (fun n : ℕ => (⌊(s - 3 * a) * n⌋₊ : ℝ) / n) U (𝓝 (s - 3 * a)) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp
      tendsto_natCast_atTop_atTop).mono_left hP.le_atTop
  have hpack := mul_profile_le_of_labels hP he (Finset.mem_univ (0 : ZMod e))
    (T := fun n => ⌊(s - 3 * a) * n⌋₊) (η := 1 - 3 * s + 4 * a + e * δ) hfloor hθ
    (Eventually.of_forall fun n z _ _ _ => Finset.mem_univ _) (by
      filter_upwards [hpure'] with n hn z hz _ hzT hz0
      have hzn : z ≤ n := hzT.trans (Nat.floor_le_of_le
        (mul_le_of_le_one_left (Nat.cast_nonneg n) hs3))
      have := hn z hz hzn hz0
      linarith)
  have heδ : 0 < (e : ℝ) * δ := mul_pos (by exact_mod_cast he) (by simp only [δ]; linarith)
  rw [max_eq_left (show s - 3 * a - (1 - 3 * s + 4 * a + e * δ) ≤ 0 by linarith), mul_zero,
    add_zero, show s - 3 * a - a = s - 4 * a by ring] at hpack
  have he8' : (8 : ℝ) ≤ e := by exact_mod_cast he8
  have hp0 := profile_nonneg hP.toIsProfile (s - 3 * a)
  nlinarith

/-- **The fourfold Lev block of the short donor.** If the short donor mass exceeds
`p₀ = B - 11 a/12 - D/2` under the fill gates, the fourfold block fills `(s n, σ n]` for
`σ = s + a - B`, so `P(σ) = P(s) + σ - s`, and four reversed windows below `σ` give
`P(s) ≤ B`. -/
theorem profile_le_of_quarterFill (hP : StandingProfile U S P a) (ha : 0 < a)
    (hcap : WindowPairCap P a) {s B D : ℝ} (hs4 : 4 * a < s)
    (hgates : QuarterFillGates s B a D) (hp : B - 11 * a / 12 - D / 2 < P (s - 3 * a)) :
    P s ≤ B := by
  obtain ⟨hW, hBa, hσZ, hσ₃, hσ₅, hσ₇⟩ := hgates
  set p := P (s - 3 * a)
  have hp0 : 0 < p := by linarith
  obtain ⟨w, d, j, ρ, hw0, hwt, hd, hj, hlow, hup, -, hblock⟩ :=
    shortDonor_levBlock hP (by linarith) hp0
  -- The span is below `2 p`, so the difference step and the Lev parameter are one.
  have hdj : ((d * j : ℕ) : ℝ) < 2 := by
    push_cast
    have : (d : ℝ) * j * p < 2 * p := by linarith
    exact lt_of_mul_lt_mul_right this hp0.le
  have hdj' : d * j < 2 := by exact_mod_cast hdj
  have hd1 : d = 1 := le_antisymm (by nlinarith) hd
  have hj1 : j = 1 := le_antisymm (by nlinarith) hj
  subst hd1 hj1
  obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 4 (by norm_num)
  norm_num at hA hZ hlow
  have hσ := profile_eq_add_of_filled hP.toIsProfile (by linarith)
    (show s ≤ s + a - B by linarith) hA hZ (by linarith) (by linarith) (by
      filter_upwards [hfill] with n hn z hAz hzZ
      exact hn z (Subsingleton.elim _ _) hAz hzZ)
  have hwin := fourReversedWindows hcap ha.le
    (profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)) hσ₃ hσ₇
  linarith

/-- **The quarter bound.** Let `4 a < s ≤ 5 a` with the pair cap at the least scale,
`4 s - 1 ≤ 7 a`, the triple budget `3 s - 2 a ≤ 1 + a`, purity height `H₄ ≥ t₃`, and
`z₁ ≤ a/3 + D`. If the saturated bound `11 a/12 + D/2 + (4 s - 1 - 6 a)₊/32 + (s - 4 a)/8` is at
most `B`, and either the site bound `11 a/12 + D/2 + (s - 4 a)` is at most `B` or the fill gates
hold, then `P(s) ≤ B`. -/
theorem profile_le_of_quarterBridge (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hcap : WindowPairCap P a) (ha : 0 < a) {s B D : ℝ}
    (hs5 : s ≤ 5 * a) (hs4 : 4 * a < s) (hpair : 4 * s - 1 ≤ 7 * a)
    (hbudget : 3 * s - 2 * a ≤ 1 + a) (hpure : s - 3 * a ≤ 1 - 3 * s + 4 * a)
    (hz₁ : leastWindow P s a 1 ≤ a / 3 + D)
    (hsat : 11 * a / 12 + D / 2 + max 0 (4 * s - 1 - 6 * a) / 32 + (s - 4 * a) / 8 ≤ B)
    (hunsat : 11 * a / 12 + D / 2 + (s - 4 * a) ≤ B ∨ QuarterFillGates s B a D) :
    P s ≤ B := by
  by_contra! hm
  have hy := leastPositive_actualPeriod hP ha
  obtain ⟨hsum, hz₃⟩ := fourLeastWindows hP hs5
  have hQ := leastWindow_pair hcap ha.le (by linarith) hpair
  -- The repeated-slot triple at `(T, t) = (s, t₂)`.
  have hU₂ := repeatedSlotTriple U S P a (fun n => leastPositive (S n)) a (s - 2 * a) s 1 hP
    h420 hy (Or.inl rfl) (by linarith) (by linarith) (by linarith)
    (by push_cast; linarith) (fun h => absurd h (by norm_num))
  have hU₂' : 2 * leastWindow P s a 0 + leastWindow P s a 2 ≤
      a + max 0 (4 * s - 1 - 6 * a) / 16 := by
    have hmin := min_le_left a (s - 2 * a - a)
    have hmax : max 0 (((1 - 2 * ((1 : ℕ) : ℝ)) * a + ((1 : ℕ) : ℝ) * min a (s - 2 * a - a) +
        ((1 : ℕ) : ℝ) * (s - 2 * a - (1 - ((1 : ℕ) : ℝ) * (s - 2 * a) -
          (3 - ((1 : ℕ) : ℝ)) * s + 2 * a))) / (((1 : ℕ) : ℝ) + 1)) ≤
        max 0 (4 * s - 1 - 6 * a) / 2 := by
      push_cast
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), max_mul_of_nonneg _ _ (by norm_num),
        zero_mul]
      exact max_le_max le_rfl (by linarith)
    simp only [leastWindow, leastWindowTop, Nat.cast_zero, Nat.cast_ofNat, zero_mul,
      sub_zero]
    push_cast at hU₂ hmax
    linarith
  have hp0 := profile_nonneg hP.toIsProfile (s - 3 * a)
  have hz₃' : leastWindow P s a 3 = P (s - 3 * a) := by
    rw [hz₃]
    unfold leastWindowTop
    push_cast
    ring_nf
  rcases lt_or_ge a (2 * leastWindow P s a 0 + leastWindow P s a 2) with hU | hU
  · -- Saturated: the short donor is pure.
    have hpack := shortDonor_le_of_repeatedTop hP h420 ha (by linarith) (by linarith) hbudget
      hpure hU
    rw [max_eq_right (by linarith)] at hpack
    linarith
  · -- Unsaturated: strict excess bounds the short donor below.
    have hp : B - 11 * a / 12 - D / 2 < P (s - 3 * a) := by linarith
    rcases hunsat with hsite | hfill
    · have hsub := profile_sub_le hP.toIsProfile (show a ≤ s - 3 * a by linarith)
      have hza := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
      linarith
    · exact absurd (profile_le_of_quarterFill hP ha hcap hs4 hfill hp) (not_le.mpr hm)

/-- **The pure triple at the second least window.** The pure triple bounds `z₁` by `a/3` when
`2 a ≤ s`, `3 (s - a) ≤ 1 + a` and `a ≤ 6 (1 - 4 (s - a) + 3 a)`. -/
theorem leastWindow_one_le_of_pureTriple (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) {s : ℝ} (h2a : 2 * a ≤ s)
    (hbudget : 3 * (s - a) ≤ 1 + a) (hpure : a ≤ 6 * (1 - 4 * (s - a) + 3 * a)) :
    leastWindow P s a 1 ≤ a / 3 := by
  have h := pureTriple U S P a (fun n => leastPositive (S n)) a (s - a) hP h420
    (leastPositive_actualPeriod hP ha) (by linarith) hbudget hpure
  simpa [leastWindow, leastWindowTop] using h

end Erdos361
