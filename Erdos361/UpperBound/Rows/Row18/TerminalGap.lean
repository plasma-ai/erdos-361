module

public import Erdos361.UpperBound.Rows.Row13.LargeFinite
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A7.Lev
import Erdos361.UpperBound.Anchors.A7.Projection
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row13.LargeLimit
import Erdos361.UpperBound.Rows.Row18.LeftMiddle
import Erdos361.UpperBound.Rows.Row18.Terminal
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row 18 on `[5/12, 4/9]` between three eighths and two fifths

On multiples of 210
with `s ∈ [5/12, 4/9]` and a least positive member of scale `3s/8 ≤ a ≤ 2s/5`, write
`p = P(s - a)` and `z = P(s) - p`.

- The short prefix through `s - a` has width `W = s - 2a ≤ 2a/3` and projects injectively modulo
  `x`. Its fourfold sum misses the target, as `4(s - a) < 1 + a`, so Kneser's theorem gives a
  quotient of order `e ≥ 4` with `4j ≤ e + 2` occupied labels, and `p ≤ jW/e ≤ 3W/8 ≤ a/4`
  (`four_mul_profile_le`).
- The mixed triple `(s, s, s - a)` fits the budget `3s - a ≤ 1 + a`. An excess `δ` over `a`
  saturates it with index `e ≥ 8`. The short slot carries a nonzero label, whose fiber lies above
  the purity height `1 - 3s + 3a + eδ`, and its zero fiber lies in `[x, (s - a) n]`. Their holes
  are at most the total `a/e - δ`, so `2eδ ≤ 5s - 1 - 7a` (`mixedTriple_le`).

Then `2P(s) = (2z + p) + p ≤ 5a/4 + max(0, 5s - 1 - 7a)/16 ≤ s/2`. With `Row18.profile_le_pure`
below `3s/8` and `A7.profile_le_lev` above `2s/5` this covers every scale `a ≥ (9s - 2)/14`. -/

@[expose] public section

open Filter Topology

open scoped Pointwise

namespace Erdos361.Row18

open Shared
open OpenMathAgents (sumFinset)

/-- **Fourfold projection.** If `4E < n + y` for a positive member `y`, the stabilizer quotient
of the fourfold sum of the prefix modulo `y` has an order `e ∣ y` not dividing `n`, whose support
`C` has `4|C| ≤ e + 2`. The projected prefix has at most `|C| y / e` residues. -/
theorem fourfold_projection {S : AddSubmonoid ℕ} {n y E : ℕ} (hyS : y ∈ S) (hy : 0 < y)
    (hn : n ∉ S) (hbudget : 4 * E < n + y) :
    ∃ e : ℕ, 0 < e ∧ e ∣ y ∧ ¬ e ∣ n ∧ 4 * (Row13.largeSupport S y E e).card ≤ e + 2 ∧
      (rowResidues S y E).card * e ≤ (Row13.largeSupport S y E e).card * y := by
  classical
  have : NeZero y := ⟨hy.ne'⟩
  let T : Fin 4 → ℕ := ![E, E, E, E]
  let D (i : Fin 4) := rowResidues S y (T i)
  have hT : ∑ i, T i + 1 ≤ n + y := by
    simp only [T, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    omega
  have hmiss : (n : ZMod y) ∉ OpenMathAgents.sumFinset D :=
    Shared.wordOmission S n y 4 T hn hyS hy hT
  obtain ⟨e, hey, hep, hiff, -, -, hrank, hcap⟩ :=
    Shared.kneserZModQuotient y 4 D (by decide) fun _ => ⟨0, zero_mem_rowResidues _ _ _⟩
  let C := Row13.largeSupport S y E e
  have hfun : (fun i => (D i).image (ZMod.cast : ZMod y → ZMod e)) = ![C, C, C, C] := by
    funext i; fin_cases i <;> rfl
  have hmiss' := hmiss
  rw [hiff, ZMod.cast_natCast hey n, hfun] at hmiss'
  change (n : ZMod e) ∉ (((0 + C) + C) + C) + C at hmiss'
  rw [zero_add] at hmiss'
  have hC0 : (0 : ZMod e) ∈ C := by
    simpa using A7.mem_largeSupport (E := E) hey S.zero_mem (Nat.zero_le E)
  have hent : ¬ e ∣ n := by
    intro h
    apply hmiss'
    rw [(ZMod.natCast_eq_zero_iff n e).mpr h]
    simpa using Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add hC0 hC0) hC0) hC0
  have hr := hrank n hmiss
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hr
  change C.card + (C.card + (C.card + C.card)) + 2 ≤ e + 4 at hr
  exact ⟨e, hep, hey, hent, (by omega : 4 * C.card ≤ e + 2), hcap 0⟩

/-- **The short prefix is light**. On multiples of six, a standing profile of scale `a > 0`
and a cutoff `c` with `a ≤ c`, `3c ≤ 5a` and `4c < 1 + a` has `4 P(c) ≤ a`. The prefix through
`c` keeps its mass modulo `x`, its fourfold sum misses the target, and the Kneser quotient
leaves at most `(e + 2)/4` labels of the order `e ≥ 4`, each charged its width `c - a ≤ 2a/3`
per step `e`. An unbounded order leaves at most `x/4` residues. -/
theorem four_mul_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a) (h6 : ∀ᶠ n in U, 6 ∣ n) (ha : 0 < a) (hac : a ≤ c)
    (h35 : 3 * c ≤ 5 * a) (h4 : 4 * c < 1 + a) : 4 * P c ≤ a := by
  by_contra! hex
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊c * n⌋₊
  let N (n : ℕ) := semigroupPrefixCard (S n) (E n)
  let Q (n : ℕ) := (rowResidues (S n) (x n) (E n)).card
  have hc : 0 ≤ c := by linarith
  have hpos := hP.le_atTop (eventually_gt_atTop 0)
  have hxP := leastPositive_actualPeriod hP ha
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hc))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  have hzero : ∀ r : ℝ, Tendsto (fun m : ℕ => r / m) U (𝓝 0) := fun r =>
    (tendsto_const_div_atTop_nhds_zero_nat r).mono_left hP.le_atTop
  -- The projection modulo `x` keeps the mass, since the profile vanishes below `c - a ≤ a`.
  have hQ : Tendsto (fun n => (Q n : ℝ) / n) U (𝓝 (P c)) := by
    have h := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hxP E c hE
    have h0 := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
      (c - a) (by linarith)
    simpa only [windowMass, h0, sub_zero] using h
  have hNx : ∀ᶠ n in U, x n ≤ E n := by
    filter_upwards [hN.eventually (lt_mem_nhds (show 0 < P c by linarith))] with n hn
    have hmass : 0 < (N n : ℝ) := by
      by_contra! h
      exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
    exact (Shared.leastPositive_le_of_semigroupPrefixCard_pos (Nat.cast_pos.mp hmass)).2
  have hxpos := hx.eventually (lt_mem_nhds ha)
  have hbudget := ((hE.const_mul 4).sub hx).eventually
    (gt_mem_nhds (show 4 * c - a < 1 by linarith))
  let Good (n : ℕ) := 0 < x n ∧ x n ≤ E n ∧ 4 * E n < n + x n ∧ n ∉ S n ∧ x n ∈ S n
  have hgood : ∀ᶠ n in U, Good n := by
    filter_upwards [hNx, hxpos, hbudget, hpos, hP.omits, hxP.mem] with n hn₀ hn₁ hn₂ hn₃ hskip hxn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₃
    have hx0 : 0 < x n := by
      have : (0 : ℝ) < x n := by
        by_contra! h
        exact hn₁.not_ge (div_nonpos_of_nonpos_of_nonneg h hn'.le)
      exact_mod_cast this
    have hb : 4 * E n < n + x n := by
      rw [mul_div_assoc', ← sub_div, div_lt_iff₀ hn', one_mul] at hn₂
      exact_mod_cast (show 4 * (E n : ℝ) < n + x n by linarith)
    exact ⟨hx0, hn₀, hb, hskip, hxn⟩
  have hchoice (n : ℕ) : ∃ e : ℕ, Good n → 0 < e ∧ ¬ e ∣ n ∧
      4 * e * Q n ≤ (e + 2) * x n ∧ N n * e ≤ ((e + 2) / 4) * (E n - x n + e) := by
    by_cases hn : Good n
    · obtain ⟨hx0, -, hb, hmiss, hxn⟩ := hn
      obtain ⟨e, he, hex, hen, hC4, hcap⟩ := fourfold_projection hxn hx0 hmiss hb
      have hphys := A7.prefix_card_mul_le (S := S n) (E := E n) he hex
      refine ⟨e, fun _ => ⟨he, hen, ?_, hphys.trans (Nat.mul_le_mul_right _ (by omega))⟩⟩
      calc 4 * e * Q n = 4 * (Q n * e) := by ring
        _ ≤ 4 * ((Row13.largeSupport (S n) (x n) (E n) e).card * x n) :=
            Nat.mul_le_mul_left 4 hcap
        _ = (4 * (Row13.largeSupport (S n) (x n) (E n) e).card) * x n := by ring
        _ ≤ (e + 2) * x n := Nat.mul_le_mul_right _ hC4
    · exact ⟨0, fun h => (hn h).elim⟩
  choose e he using hchoice
  have hrows := hgood.mono he
  rcases Row13.eventually_const_or_tendsto_atTop U e with ⟨k, hk⟩ | hUnbounded
  · obtain ⟨n, hn, hconst, hsix⟩ := (hrows.and (hk.and h6)).exists
    rw [hconst] at hn
    have hk0 : 0 < k := hn.1
    have hk4 : 4 ≤ k := by
      by_contra! h
      have hnk := hn.2.1
      interval_cases k <;> omega
    have hF : 8 * ((k + 2) / 4) ≤ 3 * k := by omega
    have hF' : (8 : ℝ) * (((k + 2) / 4 : ℕ) : ℝ) ≤ 3 * k := by exact_mod_cast hF
    have hE' : Tendsto (fun n => (E n : ℝ) / n - (x n : ℝ) / n + (k : ℝ) / n) U (𝓝 (c - a)) := by
      simpa only [add_zero] using (hE.sub hx).add (hzero k)
    have hlim := le_of_tendsto_of_tendsto (hN.const_mul (k : ℝ))
      (hE'.const_mul (((k + 2) / 4 : ℕ) : ℝ)) (by
        filter_upwards [hrows, hk, hgood] with n hn hkn hgn
        rw [hkn] at hn
        have hxE := hgn.2.1
        have hv := hn.2.2.2
        rw [← sub_div, ← add_div, mul_div_assoc', mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        rw [← Nat.cast_sub hxE, ← Nat.cast_add]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hv :
          k * N n ≤ (k + 2) / 4 * (E n - x n + k)))
    have hca : 0 ≤ c - a := by linarith
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have h₁ := mul_le_mul_of_nonneg_right hF' hca
    have h₂ := mul_le_mul_of_nonneg_left (show 3 * (c - a) ≤ 2 * a by linarith) hkR.le
    have h₃ := mul_pos hkR (show 0 < 4 * P c - a by linarith)
    nlinarith
  · have hrecip : Tendsto (fun n => (1 : ℝ) / e n) U (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hUnbounded
    have hlim : Tendsto (fun n => (x n : ℝ) / n * ((1 + 2 * (1 / (e n : ℝ))) / 4)) U
        (𝓝 (a / 4)) := by
      rw [show a / 4 = a * ((1 + 2 * 0) / 4) by ring]
      exact hx.mul (((hrecip.const_mul 2).const_add 1).div_const 4)
    have hle := le_of_tendsto_of_tendsto hQ hlim (by
      filter_upwards [hrows, hpos] with n hn hn0
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have he' : (0 : ℝ) < e n := Nat.cast_pos.mpr hn.1
      have hq : 4 * (e n : ℝ) * Q n ≤ (e n + 2) * x n := by exact_mod_cast hn.2.2.1
      calc (Q n : ℝ) / n ≤ ((e n + 2) * x n / (4 * e n)) / n := by
            apply div_le_div_of_nonneg_right _ hn'.le
            apply (le_div_iff₀ (by positivity)).mpr
            nlinarith only [hq]
        _ = _ := by field_simp)
    linarith

/-- **The mixed triple `(t, t, t - k a)`**. On multiples of 210, a standing profile of scale
`a > 0` and a cutoff `t` with `(k + 1) a < t ≤ (k + 2) a` and `3t - k a ≤ 1 + a` has
`2 Z_a(t) + Z_a(t - k a) ≤ a + max(0, 5t - 1 - (3k + 4) a)/16`. An excess `δ` saturates the
triple at the period `x` with index `e ≥ 8` and purity height `H + eδ`,
`H = 1 - 3t + (k + 2) a`. The short slot carries a nonzero label: otherwise the two top slots
share a support of size `e/2` whose double misses the even target. That label's fiber lies
above the purity height and the zero fiber in `[x, (t - k a) n]`, so their holes give
`2eδ ≤ 5t - 1 - (3k + 4) a` against the total `a/e - δ`. -/
theorem mixedTriple_le_of_short {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} {k : ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (ha : 0 < a)
    (ht : k * a + a < t) (htk : t ≤ k * a + 2 * a) (hsum : 3 * t - k * a ≤ 1 + a) :
    2 * windowMass P a t + windowMass P a (t - k * a) ≤
      a + max 0 (5 * t - 1 - 3 * (k * a) - 4 * a) / 16 := by
  classical
  have hka : 0 ≤ (k : ℝ) * a := by positivity
  by_contra! hgt
  set δ := 2 * windowMass P a t + windowMass P a (t - k * a) - a with hδdef
  have hδ : 0 < δ := by
    have := le_max_left 0 (5 * t - 1 - 3 * (k * a) - 4 * a)
    linarith
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set tv : Fin 3 → ℝ := ![t, t, t - k * a] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + a := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [htv] <;> linarith
  have htvsum : ∑ i, tv i = 3 * t - k * a := by
    simp [htv, Fin.sum_univ_three]
    ring
  obtain ⟨T, hTle, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hy hone (by linarith) (fun i => (htv0 i).1) (by rw [htvsum]; linarith)
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, hed, he4⟩, ⟨hA0, hAcard, hsumA, hnestA⟩,
      ⟨hholes, -⟩, -, hpure⟩ :=
    T3.saturatedTriple 210 U S P a _ a δ tv T hP h210 hy hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three, hδdef]
        ring) hδ
  have : NeZero e := ⟨he0.ne'⟩
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) htv0)
  rw [htvsum] at hpure
  -- The short slot carries a nonzero label.
  have hA1 : A 1 = A 0 := (hnestA 1 0 le_rfl).antisymm (hnestA 0 1 le_rfl)
  obtain ⟨α, hα2, hα0⟩ : ∃ α ∈ A 2, α ≠ 0 := by
    by_contra! h
    have hA2 : A 2 = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hA0 2, h⟩
    have hcard : 2 * (A 0).card = e := by
      rw [Fin.sum_univ_three, hA1, hA2, Finset.card_singleton] at hAcard
      omega
    have hbC : b ∉ A 0 + A 0 := by
      intro hb
      obtain ⟨c₁, hc₁, c₂, hc₂, hc⟩ := Finset.mem_add.mp hb
      have : b ∈ sumFinset A := (OpenMathAgents.mem_sumFinset_iff A b).mpr
        ⟨![c₁, c₂, 0], fun i => by
          fin_cases i
          exacts [hc₁, hA1 ▸ hc₂, hA0 2], by simp [Fin.sum_univ_three, hc]⟩
      exact (hsumA b).mp this rfl
    obtain ⟨n, hn, hdn⟩ := (hev.and h210).exists
    have := (halfWordZMod e n (A 0) (by rw [hn.2.1]; exact hbC)).2 ⟨(A 0).card, by omega⟩
      (even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 210).trans hdn))
    omega
  -- The holes of the two short labels against the total.
  let H (n : ℕ) : ℝ := (1 - (3 * t - k * a) + 2 * a + e * δ) * n - θ n
  have hT2 : Tendsto (fun n => (T 2 n : ℝ) / n) U (𝓝 (t - k * a)) := hTlim 2
  have hgap := (hT2.sub hP.scale).eventually
    (lt_mem_nhds (show (0 : ℝ) < t - k * a - a by linarith))
  have hrow : ∀ᶠ n in U, 2 * ((leastPositive (S n) : ℝ) / n) -
      max 0 ((T 2 n : ℝ) / n - (leastPositive (S n) : ℝ) / n + (e : ℝ) / n) -
      max 0 ((T 2 n : ℝ) / n - H n / n + (e : ℝ) / n) ≤
        (e * ∑ i, ∑ β ∈ A i, (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ)) / n := by
    filter_upwards [hev, hpure, hgap, hl (eventually_gt_atTop 0)] with n hn hpn hgn hn0
    obtain ⟨hex, -, -, -⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hxT : leastPositive (S n) < T 2 n := by
      rw [← sub_div, div_pos_iff_of_pos_right hn', sub_pos] at hgn
      exact_mod_cast hgn
    have hT2n : (T 2 n : ℝ) ≤ n := (hTle 2 n).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg n) (by simp [htv]; linarith))
    -- Each fiber of the short window lies in an interval of its label.
    have hfiber (β : ZMod e) (lo : ℤ)
        (hlo : ∀ z ∈ windowFiber (S n) (leastPositive (S n)) e (T 2 n) β, lo ≤ (z : ℤ)) :
        (leastPositive (S n) : ℝ) - max 0 ((T 2 n : ℝ) - lo + e) ≤
          e * (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ) := by
      have hcard := Shared.mul_card_le_of_modEq
        (F := windowFiber (S n) (leastPositive (S n)) e (T 2 n) β) (A := lo) (B := T 2 n) (e := e)
        (fun z hz => ⟨hlo z hz, by
          simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
          exact_mod_cast hz.1.1⟩)
        (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp (by
          simp only [windowFiber, Finset.mem_filter] at hz hz'
          rw [hz.2.1, hz'.2.1]))
      have hcard' : (e : ℝ) * (windowFiber (S n) (leastPositive (S n)) e (T 2 n) β).card ≤
          max 0 ((T 2 n : ℝ) - lo + e) := by
        exact_mod_cast hcard
      have hdiv : ((leastPositive (S n) / e : ℕ) : ℝ) * e = leastPositive (S n) := by
        exact_mod_cast Nat.div_mul_cancel hex
      have hholes : ((leastPositive (S n) / e : ℕ) : ℝ) -
          (windowFiber (S n) (leastPositive (S n)) e (T 2 n) β).card ≤
            windowHoles (S n) (leastPositive (S n)) e (T 2 n) β := by
        unfold windowHoles
        rcases le_total (windowFiber (S n) (leastPositive (S n)) e (T 2 n) β).card
          (leastPositive (S n) / e) with h | h
        · exact (Nat.cast_sub h).ge
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left hholes (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    -- The zero fiber lies above `x`.
    have h0 := hfiber 0 (leastPositive (S n)) fun z hz => by
      simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
      obtain ⟨⟨-, hzT⟩, -, hzS⟩ := hz
      have hz0 : 0 < z := by omega
      exact Nat.cast_le.mpr (Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S n} from ⟨hz0, hzS⟩))
    rw [Int.cast_natCast] at h0
    -- The nonzero fiber lies above the purity height.
    have hα := hfiber α ⌈H n⌉ fun z hz => by
      simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
      obtain ⟨⟨hzT, -⟩, hzα, hzS⟩ := hz
      have hzn : z ≤ n := by
        have : (z : ℝ) ≤ n := (Nat.cast_le.mpr hzT).trans hT2n
        exact_mod_cast this
      have hlt := hpn z hzS hzn (by rw [hzα]; exact hα0)
      exact Int.ceil_le.mpr (by exact_mod_cast hlt.le)
    have hceil : max 0 ((T 2 n : ℝ) - (⌈H n⌉ : ℤ) + e) ≤ max 0 ((T 2 n : ℝ) - H n + e) :=
      max_le_max le_rfl (by linarith [Int.le_ceil (H n)])
    -- The two short labels are among the summands.
    have hsub : ({0, α} : Finset (ZMod e)) ⊆ A 2 := by
      intro β hβ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
      rcases hβ with rfl | rfl
      exacts [hA0 2, hα2]
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun β =>
      (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ)) fun _ _ _ => Nat.cast_nonneg _
    rw [Finset.sum_pair (Ne.symm hα0)] at hpair
    have hslot := Finset.single_le_sum (f := fun i => ∑ β ∈ A i,
      (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ))
      (fun i _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ 2)
    have hsum := mul_le_mul_of_nonneg_left (hpair.trans hslot) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    rw [mul_add] at hsum
    have hm₁ : max 0 ((T 2 n : ℝ) / n - (leastPositive (S n) : ℝ) / n + (e : ℝ) / n) =
        max 0 ((T 2 n : ℝ) - leastPositive (S n) + e) / n := by
      rw [← max_div_div_right hn'.le, zero_div, add_div, sub_div]
    have hm₂ : max 0 ((T 2 n : ℝ) / n - H n / n + (e : ℝ) / n) =
        max 0 ((T 2 n : ℝ) - H n + e) / n := by
      rw [← max_div_div_right hn'.le, zero_div]
      congr 1
      ring
    rw [hm₁, hm₂]
    calc 2 * ((leastPositive (S n) : ℝ) / n) - max 0 ((T 2 n : ℝ) - leastPositive (S n) + e) / n -
          max 0 ((T 2 n : ℝ) - H n + e) / n =
          (2 * (leastPositive (S n) : ℝ) - max 0 ((T 2 n : ℝ) - leastPositive (S n) + e) -
            max 0 ((T 2 n : ℝ) - H n + e)) / n := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn'.le
  -- The limit.
  have hzero : ∀ r : ℝ, Tendsto (fun m : ℕ => r / m) U (𝓝 0) := fun r =>
    (tendsto_const_div_atTop_nhds_zero_nat r).mono_left hl
  have hH : Tendsto (fun n => H n / n) U (𝓝 (1 - (3 * t - k * a) + 2 * a + e * δ)) := by
    have h := (hone.const_mul (1 - (3 * t - k * a) + 2 * a + e * δ)).sub hθ
    rw [mul_one, sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    show (1 - (3 * t - k * a) + 2 * a + e * δ) * ((n : ℝ) / n) - θ n / n =
      ((1 - (3 * t - k * a) + 2 * a + e * δ) * n - θ n) / n
    rw [sub_div, mul_div_assoc]
  have hL := ((hP.scale.const_mul 2).sub ((tendsto_const_nhds (x := (0 : ℝ))).max
    ((hT2.sub hP.scale).add (hzero e)))).sub
    ((tendsto_const_nhds (x := (0 : ℝ))).max ((hT2.sub hH).add (hzero e)))
  have hR : Tendsto (fun n => (e * ∑ i, ∑ β ∈ A i,
      (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ)) / n) U (𝓝 (e * (a / e - δ))) := by
    simpa only [mul_div_assoc] using hholes.const_mul (e : ℝ)
  have hlim := le_of_tendsto_of_tendsto hL hR hrow
  have hea : (e : ℝ) * (a / e) = a := by field_simp
  simp only [add_zero, mul_sub, hea] at hlim
  rw [max_eq_right (show (0 : ℝ) ≤ t - k * a - a by linarith)] at hlim
  have heδ := mul_le_mul_of_nonneg_right he8 hδ.le
  have := le_max_right 0 (5 * t - 1 - 3 * (k * a) - 4 * a)
  rcases max_cases 0 (t - k * a - (1 - (3 * t - k * a) + 2 * a + e * δ)) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h] at hlim <;> linarith

/-- **The mixed triple `(t, t, t - a)`**. On multiples of 210, a standing profile of scale
`a > 0` and a cutoff `t` with `2a < t ≤ 3a` and `3t - a ≤ 1 + a` has
`2 Z_a(t) + Z_a(t - a) ≤ a + max(0, 5t - 1 - 7a)/16` (`mixedTriple_le_of_short` with
`k = 1`). -/
theorem mixedTriple_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (ha : 0 < a) (ht : 2 * a < t)
    (ht3 : t ≤ 3 * a) (hsum : 3 * t - a ≤ 1 + a) :
    2 * windowMass P a t + windowMass P a (t - a) ≤ a + max 0 (5 * t - 1 - 7 * a) / 16 := by
  have := mixedTriple_le_of_short (k := 1) hP h210 ha (t := t) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  rwa [Nat.cast_one, one_mul, show 5 * t - 1 - 3 * a - 4 * a = 5 * t - 1 - 7 * a by ring] at this

/-- **Row 18 between three eighths and two fifths.** On multiples of 210 with `s ∈ [5/12, 4/9]`,
a standing profile of scale `3s/8 ≤ a ≤ 2s/5` has `P(s) ≤ s/4`. -/
theorem profile_le_gap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 5 / 12 ≤ s)
    (hhi : s ≤ 4 / 9) (has : 3 * s / 8 ≤ a) (has' : a ≤ 2 * s / 5) : P s ≤ s / 4 := by
  have ha : 0 < a := by linarith
  have hp := four_mul_profile_le (c := s - a) hP
    (h210.mono fun _ h => (by norm_num : 6 ∣ 210).trans h) ha (by linarith)
    (by linarith) (by linarith)
  have hmix := mixedTriple_le (t := s) hP h210 ha (by linarith) (by linarith) (by linarith)
  have h0 : P (s - a - a) = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ (by linarith)
  unfold windowMass at hmix
  rw [h0] at hmix
  rcases max_cases 0 (5 * s - 1 - 7 * a) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hmix <;> linarith

/-- **Row 18 at large minima on `[5/12, 4/9]`.** On multiples of 210 with `s ∈ [5/12, 4/9]`, a
standing profile of scale `a ≥ (9s - 2)/14` has `P(s) ≤ s/4`: by the pure triple up to `3s/8`,
the short projection and the mixed triple up to `2s/5`, and anchor A7's Lev argument above. -/
theorem profile_le_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 5 / 12 ≤ s)
    (hhi : s ≤ 4 / 9) (has : (9 * s - 2) / 14 ≤ a) : P s ≤ s / 4 := by
  rcases le_total a (3 * s / 8) with h | h
  · exact profile_le_pure hP h210 hlo hhi has h
  rcases le_total a (2 * s / 5) with h' | h'
  · exact profile_le_gap hP h210 hlo hhi h h'
  have ha : 0 < a := by linarith
  have hx := (leastPositive_actualPeriod hP ha).tendsto.eventually (lt_mem_nhds ha)
  refine A7.profile_le_lev hP ?_ (by linarith) hhi h (Or.inr ⟨hlo, h'⟩)
  filter_upwards [h210, hx, hP.le_atTop (eventually_gt_atTop 0)] with n hn hxn hn0
  refine ⟨(by norm_num : 6 ∣ 210).trans hn, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have : (0 : ℝ) < leastPositive (S n) := by
    by_contra! h
    exact hxn.not_ge (div_nonpos_of_nonpos_of_nonneg h hn'.le)
  exact_mod_cast this

end Erdos361.Row18
