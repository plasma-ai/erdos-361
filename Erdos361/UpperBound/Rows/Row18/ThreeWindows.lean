module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Rows.T3.SmallTicket
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 18: three consecutive windows near the quarter

On multiples of 210
with `s ∈ [5/12, 4/9]` and a least positive member of scale `a ≤ s/4`, suppose `P(s) > s/4` and
that the three windows of length `a` through `s`, `s - a` and `s - 2a` carry `a + Δ` with
`Δ > 0`. The triple fits the budget, `3s - 4a ≤ 1`, so it saturates with index `e ≥ 8`, nested
supports `A₀ ⊇ A₁ ⊇ A₂ ∋ 0` of total size `e + 1`, holes `a/e - Δ` and purity height
`η = 1 - 3s + 5a + eΔ`. Write `p = P(s - 3a)`, `r = s/4 - a` and `G = 4s - 1 - 8a`.

- If `A₂ = {0}`, the windows carry at most `a/2` (doubled top), `3a/8` (the triple
  `(s - a, s - a, s - a)`) and `a/e ≤ a/8`, in all at most `a`.
- Otherwise `q = |A₂| ≥ 2` and `3q ≤ e + 1`. The prefix through `s - 3a` has labels in `A₂`: the
  zero label costs `4r` and each other label `(G - eΔ)₊`, in units of `n/e`. If `eΔ > G`, the
  `q - 1` nonzero short fibers each lose `eΔ - G` below the purity height, against the holes.
  Since `a + G ≤ 7r` and, for `a ≥ (15s - 4)/28`, `G ≤ r`, either way `e(p + Δ) ≤ er`, so
  `P(s) = a + Δ + p ≤ s/4`.

The exceptional orders `e ∈ {3q - 1, 3q}` arise only below `(15s - 4)/28`, which lies below
`(2 - 3s)/7` on the whole strip. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- **A repeated window carries at most three eighths.** On multiples of 210, a window of length
`a > 0` through `0 ≤ t` with `3t ≤ 1 + a` has `Z_a(t) ≤ 3a/8`. An excess over `a/3` saturates the
triple `(t, t, t)`, whose three supports agree, so `3|A| = e + 1` with index `e ≥ 8`, and the
window carries at most `|A| a/e`. -/
theorem windowMass_le_threeEighths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (ha : 0 < a)
    (ht : 0 ≤ t) (h3 : 3 * t ≤ 1 + a) : windowMass P a t ≤ 3 * a / 8 := by
  by_contra! hgt
  set δ := 3 * windowMass P a t - a with hδdef
  have hδ : 0 < δ := by linarith
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set tv : Fin 3 → ℝ := ![t, t, t] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + a := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [htv] <;> linarith
  have htvsum : ∑ i, tv i = 3 * t := by
    simp [htv, Fin.sum_univ_three]
    ring
  obtain ⟨T, -, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hy hone (by linarith) (fun i => (htv0 i).1) (by rw [htvsum]; linarith)
  obtain ⟨e, -, A, -, he0, -, -, -, ⟨-, hed, he4⟩, ⟨-, hAcard, -, hnestA⟩, ⟨-, hZA⟩, -, -⟩ :=
    T3.saturatedTriple 210 U S P a _ a δ tv T hP h210 hy hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three, hδdef]
        ring) hδ
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) htv0)
  have hA (i : Fin 3) : A i = A 0 := (hnestA i 0 (by fin_cases i <;> simp [htv])).antisymm
    (hnestA 0 i (by fin_cases i <;> simp [htv]))
  have hcard : 3 * (A 0).card = e + 1 := by
    rw [Fin.sum_univ_three, hA 1, hA 2] at hAcard
    omega
  have hcR : (3 : ℝ) * (A 0).card = e + 1 := by exact_mod_cast hcard
  have he : (0 : ℝ) < e := by linarith
  have hz := hZA 0
  rw [le_div_iff₀ he] at hz
  change windowMass P a t * e ≤ (A 0).card * a at hz
  have h₁ : 3 * ((A 0).card * a) = (e + 1) * a := by rw [← hcR]; ring
  nlinarith [mul_pos (sub_pos.mpr hgt) he, mul_le_mul_of_nonneg_right he8 ha.le]

/-- **Prefixes of a pure support.** If eventually every member up to `τ n` has its label modulo
`e` in a set `A ∋ 0`, and every member `z ≤ n` of nonzero label exceeds `H n - θ n` with
`θ n / n → 0`, then `e P(τ) ≤ max(0, τ - a) + (|A| - 1) max(0, τ - H)`: the zero label lies in
`[x, τ n]` and every other label in `[H n - θ n, τ n]`, each spaced by `e`. -/
theorem mul_profile_le_of_pure {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ H : ℝ} {e : ℕ} {A : Finset (ZMod e)} {θ : ℕ → ℝ} (hP : StandingProfile U S P a)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hA0 : (0 : ZMod e) ∈ A)
    (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊τ * n⌋₊ → (z : ZMod e) ∈ A)
    (hpure : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ n → (z : ZMod e) ≠ 0 → H * n - θ n < z) :
    e * P τ ≤ max 0 (τ - a) + ((A.card : ℝ) - 1) * max 0 (τ - H) := by
  classical
  have hl := hP.le_atTop
  have hE : Tendsto (fun n : ℕ => (⌊τ * n⌋₊ : ℝ) / n) U (𝓝 τ) :=
    ((tendsto_nat_floor_mul_div_atTop hτ).comp tendsto_natCast_atTop_atTop).mono_left hl
  have he : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hl
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have hHn : Tendsto (fun n : ℕ => (H * n - θ n) / n) U (𝓝 H) := by
    have h := (hone.const_mul H).sub hθ
    rw [mul_one, sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    show H * ((n : ℝ) / n) - θ n / n = (H * n - θ n) / n
    rw [sub_div, mul_div_assoc]
  have hrhs : Tendsto (fun n : ℕ =>
      max 0 ((⌊τ * n⌋₊ : ℝ) / n - (leastPositive (S n) : ℝ) / n + e / n) +
        ((A.card : ℝ) - 1) * max 0 ((⌊τ * n⌋₊ : ℝ) / n - (H * n - θ n) / n + e / n)) U
      (𝓝 (max 0 (τ - a) + ((A.card : ℝ) - 1) * max 0 (τ - H))) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := (0 : ℝ))).max ((hE.sub hP.scale).add he)).add
        (((tendsto_const_nhds (x := (0 : ℝ))).max ((hE.sub hHn).add he)).const_mul _)
  refine le_of_tendsto_of_tendsto ((hP.tendsto τ).const_mul (e : ℝ)) hrhs ?_
  filter_upwards [hlab, hpure, hl (eventually_gt_atTop 0)] with n hn hpn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set E := ⌊τ * n⌋₊ with hEdef
  set X := prefixMembers (S n) E with hXdef
  have hEn : (E : ℝ) ≤ n :=
    (Nat.floor_le (mul_nonneg hτ hn'.le)).trans (mul_le_of_le_one_left hn'.le hτ1)
  have hmod (α : ZMod e) : ∀ z ∈ X.filter (fun z : ℕ => (z : ZMod e) = α),
      ∀ z' ∈ X.filter (fun z : ℕ => (z : ZMod e) = α), z ≡ z' [MOD e] := fun z hz z' hz' =>
    (ZMod.natCast_eq_natCast_iff z z' e).mp (by
      rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hz').2])
  -- The members by label.
  have hXA : ∀ z ∈ X, (z : ZMod e) ∈ A := fun z hz =>
    hn z (mem_prefixMembers.mp hz).2 (mem_prefixMembers.mp hz).1.2
  have hsplit := Finset.card_eq_sum_card_fiberwise hXA
  rw [← Finset.add_sum_erase A _ hA0] at hsplit
  -- The zero label lies in `[x, E]`.
  have h0 := Shared.mul_card_le_of_modEq (F := X.filter (fun z : ℕ => (z : ZMod e) = 0))
    (A := leastPositive (S n)) (B := E)
    (fun z hz => ⟨by
      exact_mod_cast leastPositive_le_of_mem_prefixMembers (Finset.mem_filter.mp hz).1,
      by exact_mod_cast (mem_prefixMembers.mp (Finset.mem_filter.mp hz).1).1.2⟩) (hmod 0)
  have h0' : (e : ℝ) * (X.filter (fun z : ℕ => (z : ZMod e) = 0)).card ≤
      max 0 ((E : ℝ) - leastPositive (S n) + e) := by
    exact_mod_cast h0
  -- Each nonzero label lies in `[⌈H n - θ n⌉, E]`.
  have hα (α : ZMod e) (hα : α ∈ A.erase 0) : (e : ℝ) *
      (X.filter (fun z : ℕ => (z : ZMod e) = α)).card ≤
        max 0 ((E : ℝ) - (H * n - θ n) + e) := by
    have h := Shared.mul_card_le_of_modEq (F := X.filter (fun z : ℕ => (z : ZMod e) = α))
      (A := ⌈H * n - θ n⌉) (B := E) (fun z hz => by
        obtain ⟨hzX, hzα⟩ := Finset.mem_filter.mp hz
        obtain ⟨⟨-, hzE⟩, hzS⟩ := mem_prefixMembers.mp hzX
        have hzn : z ≤ n := by
          have : (z : ℝ) ≤ n := (Nat.cast_le.mpr hzE).trans hEn
          exact_mod_cast this
        have hlt := hpn z hzS hzn (by rw [hzα]; exact Finset.ne_of_mem_erase hα)
        exact ⟨Int.ceil_le.mpr (by exact_mod_cast hlt.le), by exact_mod_cast hzE⟩) (hmod α)
    have h' : (e : ℝ) * (X.filter (fun z : ℕ => (z : ZMod e) = α)).card ≤
        max 0 ((E : ℝ) - (⌈H * n - θ n⌉ : ℤ) + e) := by
      exact_mod_cast h
    exact h'.trans (max_le_max le_rfl (by linarith [Int.le_ceil (H * n - θ n)]))
  have hsum := Finset.sum_le_sum hα
  rw [Finset.sum_const, Finset.card_erase_of_mem hA0, nsmul_eq_mul,
    Nat.cast_sub (Finset.card_pos.mpr ⟨0, hA0⟩), Nat.cast_one, ← Finset.mul_sum] at hsum
  have hcard : (e : ℝ) * semigroupPrefixCard (S n) E ≤
      max 0 ((E : ℝ) - leastPositive (S n) + e) +
        ((A.card : ℝ) - 1) * max 0 ((E : ℝ) - (H * n - θ n) + e) := by
    rw [← card_prefixMembers, ← hXdef, hsplit]
    push_cast
    rw [mul_add]
    linarith
  have hm₁ : max 0 ((E : ℝ) / n - (leastPositive (S n) : ℝ) / n + e / n) =
      max 0 ((E : ℝ) - leastPositive (S n) + e) / n := by
    rw [← max_div_div_right hn'.le, zero_div, add_div, sub_div]
  have hm₂ : max 0 ((E : ℝ) / n - (H * n - θ n) / n + e / n) =
      max 0 ((E : ℝ) - (H * n - θ n) + e) / n := by
    rw [← max_div_div_right hn'.le, zero_div]
    congr 1
    ring
  rw [hm₁, hm₂, prefixDensity, ← hEdef]
  calc (e : ℝ) * ((semigroupPrefixCard (S n) E : ℝ) / n) =
        (e * semigroupPrefixCard (S n) E) / n := by ring
    _ ≤ (max 0 ((E : ℝ) - leastPositive (S n) + e) +
        ((A.card : ℝ) - 1) * max 0 ((E : ℝ) - (H * n - θ n) + e)) / n :=
        div_le_div_of_nonneg_right hcard hn'.le
    _ = _ := by ring

/-- **Holes above a floor.** If the members of label `β` in the last window `W(T)` of a period
`y`, with `e ∣ y`, all lie at or above `lo`, the label has at least
`(y - max(0, T - lo + e))/e` holes. -/
theorem le_mul_windowHoles {S : AddSubmonoid ℕ} {y e T : ℕ} {β : ZMod e} {lo : ℤ} (hey : e ∣ y)
    (hlo : ∀ z ∈ windowFiber S y e T β, lo ≤ (z : ℤ)) :
    (y : ℝ) - max 0 ((T : ℝ) - lo + e) ≤ e * (windowHoles S y e T β : ℝ) := by
  have hcard := Shared.mul_card_le_of_modEq (F := windowFiber S y e T β) (A := lo) (B := T)
    (e := e)
    (fun z hz => ⟨hlo z hz, by
      simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
      exact_mod_cast hz.1.1⟩)
    (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp (by
      simp only [windowFiber, Finset.mem_filter] at hz hz'
      rw [hz.2.1, hz'.2.1]))
  have hcard' : (e : ℝ) * (windowFiber S y e T β).card ≤ max 0 ((T : ℝ) - lo + e) := by
    exact_mod_cast hcard
  have hdiv : ((y / e : ℕ) : ℝ) * e = y := by exact_mod_cast Nat.div_mul_cancel hey
  have hholes : ((y / e : ℕ) : ℝ) - (windowFiber S y e T β).card ≤ windowHoles S y e T β := by
    unfold windowHoles
    rcases le_total (windowFiber S y e T β).card (y / e) with h | h
    · exact (Nat.cast_sub h).ge
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
      exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left hholes (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

/-- The arithmetic of the case `|A₂| ≥ 2`: from the prefix count `hF1` and the hole count
`hF2` at purity height `η = 1 - 3s + 5a + eΔ`, `p + Δ ≤ r` with `r = s/4 - a`. -/
private theorem pure_arith {a s p Δ e q : ℝ} (he8 : 8 ≤ e) (hq : 2 ≤ q) (h3q : 3 * q ≤ e + 1)
    (hΔ : 0 < Δ) (heΔ : e * Δ ≤ a) (hr : 0 ≤ s / 4 - a)
    (hG : 4 * s - 1 - 8 * a ≤ s / 4 - a) (hG7 : a + (4 * s - 1 - 8 * a) ≤ 7 * (s / 4 - a))
    (hF1 : e * p ≤ max 0 (s - 3 * a - a) +
      (q - 1) * max 0 (s - 3 * a - (1 - 3 * s + 5 * a + e * Δ)))
    (hF2 : (q - 1) * (a - max 0 (s - 2 * a - (1 - 3 * s + 5 * a + e * Δ))) ≤ a - e * Δ) :
    p + Δ ≤ s / 4 - a := by
  set r := s / 4 - a with hrdef
  set G := 4 * s - 1 - 8 * a with hGdef
  have he : 0 < e := by linarith
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ s - 3 * a - a)] at hF1
  have hu : s - 3 * a - (1 - 3 * s + 5 * a + e * Δ) = G - e * Δ := by ring
  have hu' : s - 2 * a - (1 - 3 * s + 5 * a + e * Δ) = G - e * Δ + a := by ring
  rw [hu] at hF1
  rw [hu'] at hF2
  have heΔ0 : 0 < e * Δ := mul_pos he hΔ
  suffices h : e * (p + Δ) ≤ e * r from le_of_mul_le_mul_left h he
  rcases le_total 0 (G - e * Δ) with hpos | hneg
  · -- No fiber loses its bottom: `e (p + Δ) ≤ 4r + (q - 1) G ≤ (q + 3) r ≤ e r`.
    rw [max_eq_right hpos] at hF1
    have h₁ := mul_le_mul_of_nonneg_left hG (by linarith : (0 : ℝ) ≤ q - 1)
    have h₂ := mul_nonneg (by linarith : (0 : ℝ) ≤ q - 2) heΔ0.le
    have h₃ := mul_le_mul_of_nonneg_right (by linarith : q + 3 ≤ e) hr
    nlinarith
  · -- The nonzero short fibers lose `eΔ - G` each: `q eΔ ≤ a + (q - 1) G ≤ (q + 5) r`.
    rw [max_eq_left hneg] at hF1
    rcases le_total (G - e * Δ + a) 0 with hz | hz
    · rw [max_eq_left hz] at hF2
      nlinarith
    rw [max_eq_right hz] at hF2
    have h₁ := mul_le_mul_of_nonneg_left hG (by linarith : (0 : ℝ) ≤ q - 2)
    have h₂ : q * (e * Δ) ≤ (q + 5) * r := by nlinarith
    have h₃ : 2 * (e * Δ) ≤ 7 * r := by
      have hq0 : 0 < q := by linarith
      have h₄ := mul_le_mul_of_nonneg_right (by linarith : 2 * (q + 5) ≤ 7 * q) hr
      nlinarith
    have h₅ := mul_le_mul_of_nonneg_right he8 hr
    nlinarith

/-- **Three consecutive windows near the quarter**. On multiples of 210
with `s ∈ [5/12, 4/9]`, a standing profile with `P(s) > s/4` and scale
`max(s/5, (15s - 4)/28) ≤ a ≤ s/4` has `P(s) - P(s - 3a) ≤ a`: the three windows through `s`,
`s - a` and `s - 2a` carry at most `a`. -/
theorem threeWindows_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 5 / 12 ≤ s)
    (hhi : s ≤ 4 / 9) (hR : s / 4 < P s) (hsa : s / 5 ≤ a) (hG : (15 * s - 4) / 28 ≤ a)
    (has : a ≤ s / 4) : P s - P (s - 3 * a) ≤ a := by
  classical
  by_contra! hgt
  have ha : 0 < a := by linarith
  set Δ := windowMass P a s + windowMass P a (s - a) + windowMass P a (s - 2 * a) - a with hΔdef
  have htel : windowMass P a s + windowMass P a (s - a) + windowMass P a (s - 2 * a) =
      P s - P (s - 3 * a) := by
    simp only [windowMass, show s - a - a = s - 2 * a by ring,
      show s - 2 * a - a = s - 3 * a by ring]
    ring
  have hΔ : 0 < Δ := by linarith
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set tv : Fin 3 → ℝ := ![s, s - a, s - 2 * a] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + a := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [htv] <;> linarith
  have htvsum : ∑ i, tv i = 3 * s - 3 * a := by
    simp [htv, Fin.sum_univ_three]
    ring
  obtain ⟨T, hTle, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hy hone (by linarith) (fun i => (htv0 i).1) (by rw [htvsum]; linarith)
  obtain ⟨e, b, A, θ, he0, heΔ, hθ, hev, ⟨-, hed, he4⟩, ⟨hA0, hAcard, -, hnestA⟩,
      ⟨hholes, hZA⟩, -, hpure⟩ :=
    T3.saturatedTriple 210 U S P a _ a Δ tv T hP h210 hy hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three, hΔdef]) hΔ
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) htv0)
  have he : (0 : ℝ) < e := by linarith
  have heΔ' : e * Δ ≤ a := by
    rw [le_div_iff₀ hΔ] at heΔ
    exact heΔ
  rw [htvsum] at hpure
  have h21 : A 2 ⊆ A 1 := hnestA 2 1 (by simp [htv]; linarith)
  have h10 : A 1 ⊆ A 0 := hnestA 1 0 (by simp [htv]; linarith)
  have hq1 : 1 ≤ (A 2).card := Finset.card_pos.mpr ⟨0, hA0 2⟩
  rcases hq1.eq_or_lt with hq | hq
  · -- A single short label: `a/2 + 3a/8 + a/e ≤ a`.
    have h₀ := T3.windowMass_le_half hP ha (show 2 * s ≤ 1 + a by linarith)
    have h₁ := windowMass_le_threeEighths hP h210 ha (t := s - a) (by linarith) (by linarith)
    have h₂ := hZA 2
    simp [htv, ← hq,
      ] at h₂
    have h₃ : a / e ≤ a / 8 := div_le_div_of_nonneg_left ha.le (by norm_num) he8
    linarith
  -- At least two short labels.
  have hq2 : (2 : ℝ) ≤ (A 2).card := by exact_mod_cast hq
  have h3q : 3 * ((A 2).card : ℝ) ≤ e + 1 := by
    have := Finset.card_le_card h21
    have := Finset.card_le_card h10
    rw [Fin.sum_univ_three] at hAcard
    exact_mod_cast (by omega : 3 * (A 2).card ≤ e + 1)
  have hs3 : 0 ≤ s - 3 * a := by linarith
  -- The prefix through `s - 3a` has labels in `A₂` and is pure below the height.
  have hT2 := hTlim 2
  simp [htv] at hT2
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊(s - 3 * a) * n⌋₊ → (z : ZMod e) ∈ A 2 := by
    filter_upwards [hev, hT2.eventually (lt_mem_nhds (show s - 3 * a < s - 2 * a by linarith)),
      hl (eventually_gt_atTop 0)] with n hn hTn hn0
    obtain ⟨hey, -, hrow, -⟩ := hn
    intro z hz hzτ
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hzT : z ≤ T 2 n := by
      have h₁ : (z : ℝ) ≤ (s - 3 * a) * n :=
        (Nat.cast_le.mpr hzτ).trans (Nat.floor_le (mul_nonneg hs3 hn'.le))
      have h₂ : (s - 3 * a) * n < T 2 n := by rwa [lt_div_iff₀ hn'] at hTn
      exact_mod_cast (h₁.trans h₂.le)
    rw [← hrow 2, ← ZMod.cast_natCast hey z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  have hF1 := mul_profile_le_of_pure hP hs3 (by linarith) (hA0 2) hθ hlab hpure
  -- The nonzero short fibers lie above the purity height.
  let H (n : ℕ) : ℝ := (1 - (3 * s - 3 * a) + 2 * a + e * Δ) * n - θ n
  have hrow : ∀ᶠ n in U, ((A 2).card - 1 : ℝ) * ((leastPositive (S n) : ℝ) / n -
      max 0 ((T 2 n : ℝ) / n - H n / n + (e : ℝ) / n)) ≤
        (e * ∑ i, ∑ β ∈ A i, (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ)) / n := by
    filter_upwards [hev, hpure, hl (eventually_gt_atTop 0)] with n hn hpn hn0
    obtain ⟨hex, -, -, -⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hT2n : (T 2 n : ℝ) ≤ n := (hTle 2 n).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg n) (by simp [htv]; linarith))
    have hα (β : ZMod e) (hβ : β ∈ (A 2).erase 0) :
        (leastPositive (S n) : ℝ) - max 0 ((T 2 n : ℝ) - H n + e) ≤
          e * (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ) := by
      refine (sub_le_sub_left (max_le_max le_rfl (by linarith [Int.le_ceil (H n)])) _).trans
        (le_mul_windowHoles (lo := ⌈H n⌉) hex fun z hz => ?_)
      simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
      obtain ⟨⟨hzT, -⟩, hzβ, hzS⟩ := hz
      have hzn : z ≤ n := by
        have : (z : ℝ) ≤ n := (Nat.cast_le.mpr hzT).trans hT2n
        exact_mod_cast this
      have hlt := hpn z hzS hzn (by rw [hzβ]; exact Finset.ne_of_mem_erase hβ)
      exact Int.ceil_le.mpr (by exact_mod_cast hlt.le)
    have hsum := Finset.sum_le_sum hα
    rw [Finset.sum_const, Finset.card_erase_of_mem (hA0 2), nsmul_eq_mul, Nat.cast_sub hq1,
      Nat.cast_one] at hsum
    have hsub : ∑ β ∈ (A 2).erase 0,
        (e : ℝ) * (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ) ≤
          e * ∑ β ∈ A 2, (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 (A 2))
        fun _ _ _ => by positivity
    have hslot : ∑ β ∈ A 2, (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ) ≤
        ∑ i, ∑ β ∈ A i, (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ) :=
      Finset.single_le_sum (f := fun i => ∑ β ∈ A i,
        (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ))
        (fun i _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ 2)
    have hslot' := mul_le_mul_of_nonneg_left hslot (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    have hm : max 0 ((T 2 n : ℝ) / n - H n / n + (e : ℝ) / n) =
        max 0 ((T 2 n : ℝ) - H n + e) / n := by
      rw [← max_div_div_right hn'.le, zero_div]
      congr 1
      ring
    rw [hm]
    calc ((A 2).card - 1 : ℝ) * ((leastPositive (S n) : ℝ) / n -
          max 0 ((T 2 n : ℝ) - H n + e) / n) =
          (((A 2).card - 1 : ℝ) * ((leastPositive (S n) : ℝ) -
            max 0 ((T 2 n : ℝ) - H n + e))) / n := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn'.le
  -- The limits.
  have hzero : ∀ r : ℝ, Tendsto (fun m : ℕ => r / m) U (𝓝 0) := fun r =>
    (tendsto_const_div_atTop_nhds_zero_nat r).mono_left hl
  have hH : Tendsto (fun n => H n / n) U (𝓝 (1 - (3 * s - 3 * a) + 2 * a + e * Δ)) := by
    have h := (hone.const_mul (1 - (3 * s - 3 * a) + 2 * a + e * Δ)).sub hθ
    rw [mul_one, sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    show (1 - (3 * s - 3 * a) + 2 * a + e * Δ) * ((n : ℝ) / n) - θ n / n =
      ((1 - (3 * s - 3 * a) + 2 * a + e * Δ) * n - θ n) / n
    rw [sub_div, mul_div_assoc]
  have hL := (hP.scale.sub ((tendsto_const_nhds (x := (0 : ℝ))).max
    ((hT2.sub hH).add (hzero e)))).const_mul ((A 2).card - 1 : ℝ)
  have hR : Tendsto (fun n => (e * ∑ i, ∑ β ∈ A i,
      (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ)) / n) U (𝓝 (e * (a / e - Δ))) := by
    simpa only [mul_div_assoc] using hholes.const_mul (e : ℝ)
  have hF2 := le_of_tendsto_of_tendsto hL hR hrow
  have hea : (e : ℝ) * (a / e - Δ) = a - e * Δ := by field_simp
  rw [add_zero, hea] at hF2
  rw [show 1 - (3 * s - 3 * a) + 2 * a + e * Δ = 1 - 3 * s + 5 * a + e * Δ by ring] at hF1 hF2
  have hfin := pure_arith he8 hq2 h3q hΔ heΔ' (by linarith) (by linarith) (by linarith) hF1 hF2
  linarith

end Erdos361.Row18
