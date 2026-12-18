module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Rows.Row13.LargeFinite
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A7.Projection
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row13.LargeLimit
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 18: the sixfold short donor

On multiples of 210,
let the prefix through `c` have width `c - a < a/2` above the least positive member `x`, and let
its sixfold sum miss the target, `6c < 1 + a`. Kneser's theorem for the sixfold projection modulo
`x` gives a stabilizer quotient of order `e ∤ n`, so `e ≥ 4`, with at most `(e + 4)/6` labels.

- A bounded order charges each label its width per step `e`, so `3P(c) ≤ c - a`.
- At an unbounded order, the threefold sum of the projected double is the aperiodic sixfold
  sum, so the double has at most `(e + 1) x/(3e)` residues. The physical double injects modulo
  `x`, and the limiting Freiman bound gives `min(3P(c), P(c) + w) ≤ a/3` for the span `w`.

The sixfold word and three copies of the double share a stabilizer, so one quotient serves both. -/

@[expose] public section

open Filter Topology

open scoped Pointwise

namespace Erdos361.Row18

open Shared
open OpenMathAgents (sumFinset)

/-- Two naturals in `[2x, 3x)` with the same residue modulo `x` are equal. -/
private theorem eq_of_natCast_eq {x z z' : ℕ} (hz : 2 * x ≤ z) (hz' : 2 * x ≤ z')
    (hzx : z < 3 * x) (hzx' : z' < 3 * x) (h : (z : ZMod x) = z') : z = z' := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hz'
  have hv := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  rw [show 2 * x + u = u + x * 2 by ring, show 2 * x + v = v + x * 2 by ring,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- **Sixfold projection.** If `6E < n + y` for a positive member `y`, the stabilizer quotient
of the sixfold sum of the prefix modulo `y` has an order `e ∣ y` not dividing `n`, whose support
`C` has `6|C| ≤ e + 4`. The threefold sum of `C + C` is the aperiodic sixfold sum, so
`3|C + C| ≤ e + 1`, and the doubled projection has at most `(e + 1) y/(3e)` residues. -/
theorem sixfold_projection {S : AddSubmonoid ℕ} {n y E : ℕ} (hyS : y ∈ S) (hy : 0 < y)
    (hn : n ∉ S) (hbudget : 6 * E < n + y) :
    ∃ e : ℕ, 0 < e ∧ e ∣ y ∧ ¬ e ∣ n ∧ 6 * (Row13.largeSupport S y E e).card ≤ e + 4 ∧
      3 * e * (rowResidues S y E + rowResidues S y E).card ≤ (e + 1) * y := by
  classical
  have : NeZero y := ⟨hy.ne'⟩
  let D (_ : Fin 6) := rowResidues S y E
  have hT : ∑ _i : Fin 6, E + 1 ≤ n + y := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hmiss : (n : ZMod y) ∉ sumFinset D := Shared.wordOmission S n y 6 (fun _ => E) hn hyS hy hT
  obtain ⟨e, hey, hep, hiff, hap, -, hrank, -⟩ :=
    Shared.kneserZModQuotient y 6 D (by norm_num) fun _ => ⟨0, zero_mem_rowResidues _ _ _⟩
  have : NeZero e := ⟨hep.ne'⟩
  let C := Row13.largeSupport S y E e
  have hfun : (fun i => (D i).image (ZMod.cast : ZMod y → ZMod e)) = fun _ => C := rfl
  have hmiss' := hmiss
  rw [hiff, ZMod.cast_natCast hey n, hfun] at hmiss'
  change (n : ZMod e) ∉ (((((0 + C) + C) + C) + C) + C) + C at hmiss'
  rw [zero_add] at hmiss'
  have hC0 : (0 : ZMod e) ∈ C := by
    simpa using A7.mem_largeSupport (E := E) hey S.zero_mem (Nat.zero_le E)
  have hent : ¬ e ∣ n := by
    intro h
    apply hmiss'
    rw [(ZMod.natCast_eq_zero_iff n e).mpr h]
    simpa using Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
      (Finset.add_mem_add hC0 hC0) hC0) hC0) hC0) hC0
  have hr := hrank n hmiss
  change ∑ _i : Fin 6, C.card + 2 ≤ e + 6 at hr
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hr
  -- The threefold sum of `C + C` is the sixfold sum, which misses the target's label.
  have h63 : sumFinset (fun _ : Fin 3 => C + C) = C + C + C + C + C + C := by
    change ((0 + (C + C)) + (C + C)) + (C + C) = _
    abel
  have hCC := Shared.sum_card_le_of_aperiodic (k := 3) (by norm_num) (fun _ => C + C)
    (fun _ => ⟨0, by simpa using Finset.add_mem_add hC0 hC0⟩) (by
      rw [h63]
      have hap' := hap
      rw [hfun] at hap'
      change Aperiodic ((((((0 + C) + C) + C) + C) + C) + C) at hap'
      rwa [zero_add] at hap')
  rw [h63] at hCC
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hCC
  have h6 : (C + C + C + C + C + C).card < e := by
    simpa [ZMod.card] using Finset.card_lt_univ_of_notMem hmiss'
  -- Each label of `C + C` has `y / e` residues.
  let ψ := (ZMod.castHom hey (ZMod e)).toAddMonoidHom
  have hψ : (ψ : ZMod y → ZMod e) = ZMod.cast := by
    funext z
    simp [ψ, ZMod.castHom_apply]
  have hfib := Shared.card_mul_card_le_card_image_mul ψ (ZMod.castHom_surjective hey)
    (rowResidues S y E + rowResidues S y E)
  rw [Finset.image_add, hψ, ZMod.card, ZMod.card] at hfib
  refine ⟨e, hep, hey, hent, (by omega : 6 * C.card ≤ e + 4), ?_⟩
  calc 3 * e * (rowResidues S y E + rowResidues S y E).card
      = 3 * ((rowResidues S y E + rowResidues S y E).card * e) := by ring
    _ ≤ 3 * ((C + C).card * y) := Nat.mul_le_mul_left 3 hfib
    _ = (3 * (C + C).card) * y := by ring
    _ ≤ (e + 1) * y := Nat.mul_le_mul_right _ (by omega)

/-- **The sixfold short donor**. On multiples of 210, a standing profile of scale `a > 0` and
a cutoff `c` with `a ≤ c`, `2c < 3a`, `6c < 1 + a` and `P(c) > 0`, whose prefix runs from the
least positive member to members `y n` of scale `b ≤ c` with difference step one, has
`3P(c) ≤ c - a` or `min(3P(c), P(c) + b - a) ≤ a/3`. -/
theorem sixfold_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b c : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (ha : 0 < a)
    (hac : a ≤ c) (hbc : b ≤ c) (hinj : 2 * c < 3 * a) (h6 : 6 * c < 1 + a) (hm : 0 < P c)
    (hwLim : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hblock : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
      differenceStep (prefixMembers (S n) ⌊c * n⌋₊) (leastPositive (S n)) = 1 ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
      prefixMembers (S n) ⌊c * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)) :
    3 * P c ≤ c - a ∨ min (3 * P c) (P c + (b - a)) ≤ a / 3 := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊c * n⌋₊
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let N (n : ℕ) := semigroupPrefixCard (S n) (E n)
  have hc : 0 ≤ c := by linarith
  have hpos := hP.le_atTop (eventually_gt_atTop 0)
  have hxP := leastPositive_actualPeriod hP ha
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hc))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  have hzero : ∀ r : ℝ, Tendsto (fun m : ℕ => r / m) U (𝓝 0) := fun r =>
    (tendsto_const_div_atTop_nhds_zero_nat r).mono_left hP.le_atTop
  have hxpos := hx.eventually (lt_mem_nhds ha)
  have hbudget := ((hE.const_mul 6).sub hx).eventually
    (gt_mem_nhds (show 6 * c - a < 1 by linarith))
  have hspan := ((hwLim.const_mul 2).sub hx).eventually
    (gt_mem_nhds (show 2 * (b - a) - a < 0 by linarith))
  let Good (n : ℕ) := 0 < x n ∧ 6 * E n < n + x n ∧ n ∉ S n ∧ x n ∈ S n ∧
    2 * (y n - x n) < x n ∧ x n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n)
  have hgood : ∀ᶠ n in U, Good n := by
    filter_upwards [hxpos, hbudget, hspan, hpos, hP.omits, hxP.mem, hblock] with n hn₁ hn₂ hn₃
      hn₄ hskip hxn hbl
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₄
    have hx0 : 0 < x n := by
      have : (0 : ℝ) < x n := by
        by_contra! h
        exact hn₁.not_ge (div_nonpos_of_nonpos_of_nonneg h hn'.le)
      exact_mod_cast this
    have hb : 6 * E n < n + x n := by
      rw [mul_div_assoc', ← sub_div, div_lt_iff₀ hn', one_mul] at hn₂
      exact_mod_cast (show 6 * (E n : ℝ) < n + x n by linarith)
    have hs : 2 * (y n - x n) < x n := by
      rw [mul_div_assoc', ← sub_div, div_lt_iff₀ hn', zero_mul] at hn₃
      exact_mod_cast (show 2 * ((y n - x n : ℕ) : ℝ) < x n by linarith)
    exact ⟨hx0, hb, hskip, hxn, hs, hbl.2.2.1, hbl.2.2.2⟩
  have hchoice (n : ℕ) : ∃ e : ℕ, Good n → 0 < e ∧ ¬ e ∣ n ∧
      6 * N n * e ≤ (e + 4) * (E n - x n + e) ∧ 3 * e * (X n + X n).card ≤ (e + 1) * x n := by
    by_cases hn : Good n
    · obtain ⟨hx0, hb, hmiss, hxn, hs, hxX, hXI⟩ := hn
      obtain ⟨e, he, hex, hen, hC6, hRR⟩ := sixfold_projection hxn hx0 hmiss hb
      have hphys := A7.prefix_card_mul_le (S := S n) (E := E n) he hex
      -- The physical double injects modulo `x`.
      have hXX : (X n + X n).card ≤
          (rowResidues (S n) (x n) (E n) + rowResidues (S n) (x n) (E n)).card := by
        have hwin (z : ℕ) (hz : z ∈ X n + X n) : 2 * x n ≤ z ∧ z < 3 * x n := by
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
          have hu' := Finset.mem_Icc.mp (hXI hu)
          have hv' := Finset.mem_Icc.mp (hXI hv)
          omega
        refine Finset.card_le_card_of_injOn (fun z : ℕ => (z : ZMod (x n))) ?_ ?_
        · intro z hz
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
          have hu' := mem_prefixMembers.mp hu
          have hv' := mem_prefixMembers.mp hv
          change ((u + v : ℕ) : ZMod (x n)) ∈ _
          rw [Nat.cast_add]
          exact Finset.add_mem_add (natCast_mem_rowResidues hu'.2 hu'.1.2)
            (natCast_mem_rowResidues hv'.2 hv'.1.2)
        · intro z hz z' hz' hzz
          have h₁ := hwin z (Finset.mem_coe.mp hz)
          have h₂ := hwin z' (Finset.mem_coe.mp hz')
          exact eq_of_natCast_eq h₁.1 h₂.1 h₁.2 h₂.2 hzz
      refine ⟨e, fun _ => ⟨he, hen, ?_, ?_⟩⟩
      · calc 6 * N n * e = 6 * (semigroupPrefixCard (S n) (E n) * e) := by ring
          _ ≤ 6 * ((Row13.largeSupport (S n) (x n) (E n) e).card * (E n - x n + e)) :=
              Nat.mul_le_mul_left 6 hphys
          _ = (6 * (Row13.largeSupport (S n) (x n) (E n) e).card) * (E n - x n + e) := by ring
          _ ≤ (e + 4) * (E n - x n + e) := Nat.mul_le_mul_right _ hC6
      · exact (Nat.mul_le_mul_left _ hXX).trans hRR
    · exact ⟨0, fun h => (hn h).elim⟩
  choose e he using hchoice
  have hrows := hgood.mono he
  rcases Row13.eventually_const_or_tendsto_atTop U e with ⟨k, hk⟩ | hUnbounded
  · -- A bounded order: at most `(k + 4)/6` labels, each charged its width per step `k ≥ 4`.
    left
    obtain ⟨n, hn, hconst, h210n⟩ := (hrows.and (hk.and h210)).exists
    rw [hconst] at hn
    have hk0 : 0 < k := hn.1
    have hk4 : 4 ≤ k := by
      by_contra! h
      have hnk := hn.2.1
      interval_cases k <;> omega
    have hE' : Tendsto (fun n => (E n : ℝ) / n - (x n : ℝ) / n + (k : ℝ) / n) U (𝓝 (c - a)) := by
      simpa only [add_zero] using (hE.sub hx).add (hzero k)
    have hlim := le_of_tendsto_of_tendsto (hN.const_mul (6 * (k : ℝ)))
      (hE'.const_mul ((k : ℝ) + 4)) (by
        filter_upwards [hrows, hk, hgood] with n hn hkn hgn
        rw [hkn] at hn
        have hxE : x n ≤ E n := (mem_prefixMembers.mp hgn.2.2.2.2.2.1).1.2
        have hv := hn.2.2.1
        rw [← sub_div, ← add_div, mul_div_assoc', mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        rw [← Nat.cast_sub hxE, ← Nat.cast_add]
        exact_mod_cast (by simpa only [Nat.mul_comm, Nat.mul_left_comm] using hv :
          6 * k * N n ≤ (k + 4) * (E n - x n + k)))
    have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have h₁ := mul_le_mul_of_nonneg_right hkR (show (0 : ℝ) ≤ c - a by linarith)
    by_contra! hlt
    have h₂ := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < k by linarith)
    linarith
  · -- An unbounded order: the double has at most `x/3` residues, and Freiman bounds it below.
    right
    have hXXle (n : ℕ) : ∀ z ∈ X n + X n, z ≤ 2 * E n := fun z hz => by
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
      have := (mem_prefixMembers.mp hu).1.2
      have := (mem_prefixMembers.mp hv).1.2
      omega
    obtain ⟨q, -, -, hq⟩ := Shared.boundedTendsto U (fun n => ((X n + X n).card : ℝ) / n) 0
      (2 * c + 1) (by
        filter_upwards [hpos] with n hn
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hcard : ((X n + X n).card : ℝ) ≤ 2 * E n + 1 := by
          have h := Finset.card_le_card (fun z hz => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (hXXle n z hz)) : X n + X n ⊆ Finset.range (2 * E n + 1))
          rw [Finset.card_range] at h
          exact_mod_cast h
        have hEn : (E n : ℝ) ≤ c * n := Nat.floor_le (by positivity)
        refine ⟨by positivity, (div_le_iff₀ (by linarith)).mpr ?_⟩
        nlinarith)
    have hfr := Shared.limitingFreiman U X 1 (P c) (b - a) q x y (by
      filter_upwards [hblock] with n hn
      exact ⟨hn.2.2.1, hn.1, hn.2.2.2, hn.2.1⟩) le_rfl hP.le_atTop hN hm hwLim hq
    have hrecip : Tendsto (fun n => (1 : ℝ) / e n) U (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hUnbounded
    have hlim : Tendsto (fun n => (x n : ℝ) / n * ((1 + 1 / (e n : ℝ)) / 3)) U (𝓝 (a / 3)) := by
      rw [show a / 3 = a * ((1 + 0) / 3) by ring]
      exact hx.mul ((hrecip.const_add 1).div_const 3)
    have hle := le_of_tendsto_of_tendsto hq hlim (by
      filter_upwards [hrows, hpos] with n hn hn0
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have he' : (0 : ℝ) < e n := Nat.cast_pos.mpr hn.1
      have hq' : 3 * (e n : ℝ) * (X n + X n).card ≤ (e n + 1) * x n := by
        exact_mod_cast hn.2.2.2
      calc ((X n + X n).card : ℝ) / n ≤ ((e n + 1) * x n / (3 * e n)) / n := by
            apply div_le_div_of_nonneg_right _ hn'.le
            apply (le_div_iff₀ (by positivity)).mpr
            nlinarith only [hq']
        _ = _ := by field_simp)
    simp only [Nat.cast_one, div_one] at hfr
    linarith

end Erdos361.Row18
