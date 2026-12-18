module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Windows
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Rows.T3.Reflect
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Anchor A5 from `a ≥ 1/7`

The whole prefix `X_n = S_n ∩ [1, s n]` has mass `m > B` and span `β - a ≤ s - a < 3m`, so its
Lev type is `(1,1)`, `(2,1)` or `(1,2)`. The fourfold block excludes `(2,1)`. For `(1,1)` the
triple and fourfold blocks force `β ≥ 4m`, and Freiman's doubling with the reflection of
`X ∪ 2X` in `n` bounds `m ≤ B`. For `(1,2)` the doubling gives the overlap `X ∩ 2X` mass above
`Q = 1/21`, against its reflection in `n - x_n` (from `19/105`), its width (from `11/56`), or
two reflections, in `n - x_n` and in `n` minus the short donor's top (from `11/63`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A5

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Sets of naturals up to `T` have at most `T + 1` members. -/
private theorem card_le_of_le {X : Finset ℕ} {T : ℕ} (hX : ∀ z ∈ X, z ≤ T) : X.card ≤ T + 1 := by
  have h := Finset.card_le_card (show X ⊆ Finset.range (T + 1) from fun z hz =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hX z hz)))
  rwa [Finset.card_range] at h

/-- **The whole prefix.** On multiples of 420 with `11/63 < a < 1/3`, the prefix through `37/84`
has mass at most `3/28`, given for `a ≤ 19/105` a member sequence of scale `b` with
`4/7 - 7a/4 < b ≤ 37/84 - a` (`shortDonor`). -/
theorem wholePrefix (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 11 / 63 < a) (ha₂ : a < 1 / 3)
    (hdonor : a ≤ 19 / 105 → ∃ (y : ℕ → ℕ) (b : ℝ), b ≤ 37 / 84 - a ∧ 4 / 7 - 7 * a / 4 < b ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧ ∀ᶠ n in U, y n ∈ S n) :
    P (37 / 84) ≤ 3 / 28 := by
  classical
  by_contra! hex
  set m := P (37 / 84) with hmdef
  have hs : (0 : ℝ) ≤ 37 / 84 := by norm_num
  have hm : 0 < m := by linarith
  obtain ⟨y, β, hab, hbs, -, hbLim, hwLim, hblock⟩ := exists_prefixTop hP hs hm
  let E (n : ℕ) := ⌊(37 / 84 : ℝ) * n⌋₊
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let x (n : ℕ) := leastPositive (S n)
  have hXcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 m) := hP.tendsto _
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hxn (n : ℕ) : x n = leastPositive (S n) := rfl
  have hEn (n : ℕ) : (E n : ℝ) ≤ 37 / 84 * n := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))
  obtain ⟨d, j, ρ, hd, hj, -, -, hstep, hwLo, hwHi, hnsmul, hends⟩ :=
    Shared.levLimitingBlock U X x y m a (β - a) hP.le_atTop hblock hXcard hm hP.scale hwLim
  have hjd : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hm.le]
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj2 : j ≤ 2 := (Nat.le_mul_of_pos_left j hd).trans hjd
  have hhit (k : ℕ) (hk : 2 * j ≤ k) (hρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hlo : (k : ℝ) * a + 2 * j * (β - a) - j * (j + 1) * d * m < 1)
      (hhi : 1 < (k : ℝ) * a + (k - 2 * j) * (β - a) + j * (j + 1) * d * m) :
      False := by
    let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hLo := (hends k).1.eventually (gt_mem_nhds hlo)
    have hHi := (hends k).2.eventually (lt_mem_nhds hhi)
    have hEv := ((((hpos.and hP.omits).and hρ).and (hnsmul k hk)).and hLo).and hHi
    obtain ⟨n, ⟨⟨⟨⟨⟨hn, hnS⟩, hnr⟩, hnb⟩, hnlower⟩, hnupper⟩⟩ := hEv.exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((k * x n + Γ n : ℕ) : ℝ) / n < 1 := hnlower
    have hZ : 1 < ((k * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n := hnupper
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [← sub_div, lt_div_iff₀ hn', one_mul] at hZ
    have hL' : k * x n + Γ n ≤ n := by exact_mod_cast hL.le
    have hZ' : n + Γ n ≤ k * y n := by
      exact_mod_cast (show (n : ℝ) + Γ n ≤ ((k * y n : ℕ) : ℝ) by linarith)
    exact hnS (mem_of_mem_nsmul (fun w hw => (mem_prefixMembers.mp hw).2) (hnb n hnr hL' hZ'))
  -- The double, the union and the overlap of the prefix.
  have hXX (n : ℕ) : ∀ z ∈ X n + X n, z ≤ 2 * E n := fun z hz => by
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
    have := (mem_prefixMembers.mp hp).1.2
    have := (mem_prefixMembers.mp hq).1.2
    omega
  have hbound (F : ℕ → Finset ℕ) (hF : ∀ n, ∀ z ∈ F n, z ≤ 2 * E n) :
      ∀ᶠ n in U, 0 ≤ ((F n).card : ℝ) / n ∧ ((F n).card : ℝ) / n ≤ 2 * (37 / 84) + 1 := by
    filter_upwards [hpos] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hc : ((F n).card : ℝ) ≤ 2 * E n + 1 := by exact_mod_cast card_le_of_le (hF n)
    refine ⟨by positivity, (div_le_iff₀ (by linarith)).mpr ?_⟩
    nlinarith [hEn n]
  obtain ⟨c, -, -, hc⟩ := Shared.boundedTendsto U (fun n => ((X n + X n).card : ℝ) / n) 0
    (2 * (37 / 84) + 1) (hbound _ hXX)
  obtain ⟨μ, -, -, hμ⟩ := Shared.boundedTendsto U (fun n => ((X n ∪ (X n + X n)).card : ℝ) / n)
    0 (2 * (37 / 84) + 1) (hbound _ fun n z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · have := (mem_prefixMembers.mp hz).1.2
        omega
      · exact hXX n z hz)
  obtain ⟨o, -, -, ho⟩ := Shared.boundedTendsto U (fun n => ((X n ∩ (X n + X n)).card : ℝ) / n)
    0 (2 * (37 / 84) + 1) (hbound _ fun n z hz => hXX n z (Finset.mem_inter.mp hz).2)
  have hfr := Shared.limitingFreiman U X d m (β - a) c x y (by
    filter_upwards [hblock, hstep] with n hn hn'
    exact ⟨hn.1, hn.2.1, hn.2.2, hn'.1⟩) hd hP.le_atTop hXcard hm hwLim hc
  have hsum : μ + o = m + c := by
    refine tendsto_nhds_unique (hμ.add ho) ((hXcard.add hc).congr fun n => ?_)
    rw [← add_div, ← add_div]
    exact_mod_cast congrArg (fun t : ℕ => (t : ℝ) / n)
      (Finset.card_union_add_card_inter (X n) (X n + X n)).symm
  -- The union lies in `[x, 2y]` and omits reflections in `n`.
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hpos] with n hn
      rw [div_self (by exact_mod_cast hn.ne')])
  have h2y : Tendsto (fun n => ((2 * y n : ℕ) : ℝ) / n) U (𝓝 (2 * β)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hbLim.const_mul 2
  have h2x : Tendsto (fun n => ((2 * x n : ℕ) : ℝ) / n) U (𝓝 (2 * a)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hx.const_mul 2
  have hyn := h2y.eventually (gt_mem_nhds (show 2 * β < 1 by linarith))
  have hunion := mass_le_of_reflect (e := 1) (S := S) (N := fun n => n) (u := x)
    (v := fun n => 2 * y n) hP.le_atTop one_pos hμ hone hx h2y (by
      filter_upwards [hP.omits, hblock, hyn, hpos] with n hnS hn hyn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [div_lt_iff₀ hn', one_mul] at hyn
      have hy2 : 2 * y n ≤ n := by exact_mod_cast hyn.le
      have hxy := (Finset.mem_Icc.mp (hn.2.2 hn.2.1)).1
      refine ⟨hnS, by have := hxn n; omega, hy2, 0, Subsingleton.elim _ _, fun z hz => ?_⟩
      refine ⟨?_, ?_, ?_, Subsingleton.elim _ _⟩
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact (mem_prefixMembers.mp hz).2
        · obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
          exact (S n).add_mem (mem_prefixMembers.mp hp).2 (mem_prefixMembers.mp hq).2
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact (Finset.mem_Icc.mp (hn.2.2 hz)).1
        · obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
          have := (Finset.mem_Icc.mp (hn.2.2 hp)).1
          have := hxn n
          omega
      · rcases Finset.mem_union.mp hz with hz | hz
        · have := (Finset.mem_Icc.mp (hn.2.2 hz)).2
          omega
        · obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
          have := (Finset.mem_Icc.mp (hn.2.2 hp)).2
          have := (Finset.mem_Icc.mp (hn.2.2 hq)).2
          omega)
  simp only [Nat.cast_one, one_mul] at hunion
  -- The overlap lies in `[2x, y]`.
  have hzero1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
  have hwidth : o ≤ max (β - 2 * a) 0 := by
    have hlim : Tendsto (fun n => max ((y n : ℝ) / n + 1 / n - 2 * ((x n : ℝ) / n)) 0) U
        (𝓝 (max (β - 2 * a) 0)) := by
      simpa only [add_zero] using ((hbLim.add hzero1).sub (hx.const_mul 2)).max
        (tendsto_const_nhds (x := (0 : ℝ)))
    refine le_of_tendsto_of_tendsto ho hlim ?_
    filter_upwards [hblock, hpos] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hsub : X n ∩ (X n + X n) ⊆ Finset.Icc (2 * x n) (y n) := fun z hz => by
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz₂
      have := (Finset.mem_Icc.mp (hn.2.2 hp)).1
      have := (Finset.mem_Icc.mp (hn.2.2 hq)).1
      exact Finset.mem_Icc.mpr ⟨by have := hxn n; omega, (Finset.mem_Icc.mp (hn.2.2 hz₁)).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcast : ((X n ∩ (X n + X n)).card : ℝ) ≤ max ((y n : ℝ) + 1 - 2 * x n) 0 := by
      have h : ((X n ∩ (X n + X n)).card : ℝ) ≤ ((y n + 1 - 2 * x n : ℕ) : ℝ) := by
        exact_mod_cast hcard
      rw [Shared.natCast_sub_eq_max] at h
      push_cast at h
      exact h
    calc ((X n ∩ (X n + X n)).card : ℝ) / n ≤ max ((y n : ℝ) + 1 - 2 * x n) 0 / n :=
          div_le_div_of_nonneg_right hcast hn'.le
      _ = max ((y n : ℝ) / n + 1 / n - 2 * ((x n : ℝ) / n)) 0 := by
          rw [← max_div_div_right hn'.le, zero_div, sub_div, add_div, mul_div_assoc]
  interval_cases d <;> interval_cases j
  · -- Type `(1,1)`: the triple and fourfold blocks force `β ≥ 4m`, and the doubling bounds `m`.
    have hρ (k : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    norm_num at hwLo hwHi hfr
    have h₃ : 2 * a + β + 2 * m ≤ 1 := by
      by_contra! h
      exact hhit 3 (by decide) (hρ 3) (by norm_num; linarith) (by norm_num; linarith)
    have h₄ : 1 ≤ 2 * a + 2 * β - 2 * m := by
      by_contra! h
      exact hhit 4 (by decide) (hρ 4) (by norm_num; linarith) (by norm_num; linarith)
    have hdouble : m + (β - a) ≤ c := by
      rcases hfr with h | h <;> linarith
    rcases min_cases a (1 - 2 * β) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases max_cases (2 * β) (1 - a) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      rcases max_cases (β - 2 * a) 0 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
  · -- Type `(1,2)`: the overlap has mass above `1/21`.
    norm_num at hwLo hfr
    have hdouble : 3 * m ≤ c := by
      rcases hfr with h | h <;> linarith
    rcases le_or_gt (11 / 56) a with ha56 | ha56
    · -- From `11/56` on the width of `[2a, s]` suffices.
      rcases min_cases a (1 - 2 * β) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases max_cases (2 * β) (1 - a) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
        rcases max_cases (β - 2 * a) 0 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
    have h2xy := h2x.eventually_lt hbLim (by linarith)
    have hyx := (hbLim.add hx).eventually (gt_mem_nhds (show β + a < 1 by linarith))
    have hN1 : Tendsto (fun n => ((n - x n : ℕ) : ℝ) / n) U (𝓝 (1 - a)) := by
      refine (hone.sub hx).congr' ?_
      filter_upwards [hyx, hpos] with n hyx hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [← add_div, div_lt_iff₀ hn', one_mul] at hyx
      have h1 : x n ≤ n := by
        have : (x n : ℝ) ≤ n := by
          have := Nat.cast_nonneg (α := ℝ) (y n)
          linarith
        exact_mod_cast this
      rw [Nat.cast_sub h1, sub_div]
    have hxS : ∀ᶠ n in U, x n ∈ S n := hblock.mono fun n hn => (mem_prefixMembers.mp hn.1).2
    rcases le_or_gt a (19 / 105) with ha105 | ha105
    · -- Up to `19/105`: reflect the upper part in `n - x` and the lower part in `n - y_D`.
      obtain ⟨yD, bD, hbD, hbD', hyDLim, hyDS⟩ := hdonor ha105
      set c' : ℝ := 1 - a - 37 / 84 with hc'
      let C (n : ℕ) := ⌊c' * n⌋₊
      have hC : Tendsto (fun n => (C n : ℝ) / n) U (𝓝 c') :=
        tendsto_div_of_abs_sub_le hP.le_atTop
          (Eventually.of_forall (abs_floor_sub_le (by linarith)))
      have hC1 : Tendsto (fun n => ((C n + 1 : ℕ) : ℝ) / n) U (𝓝 c') := by
        simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hC.add hzero1
      let O₁ (n : ℕ) := (X n ∩ (X n + X n)).filter (· ≤ C n)
      let O₂ (n : ℕ) := (X n ∩ (X n + X n)).filter (fun z => ¬ z ≤ C n)
      obtain ⟨o₁, -, -, ho₁⟩ := Shared.boundedTendsto U (fun n => ((O₁ n).card : ℝ) / n) 0
        (2 * (37 / 84) + 1) (hbound _ fun n z hz =>
          hXX n z (Finset.mem_inter.mp (Finset.mem_filter.mp hz).1).2)
      obtain ⟨o₂, -, -, ho₂⟩ := Shared.boundedTendsto U (fun n => ((O₂ n).card : ℝ) / n) 0
        (2 * (37 / 84) + 1) (hbound _ fun n z hz =>
          hXX n z (Finset.mem_inter.mp (Finset.mem_filter.mp hz).1).2)
      have hosum : o = o₁ + o₂ := by
        refine tendsto_nhds_unique ho ((ho₁.add ho₂).congr fun n => ?_)
        rw [← add_div]
        exact_mod_cast congrArg (fun t : ℕ => (t : ℝ) / n)
          (Finset.card_filter_add_card_filter_not (s := X n ∩ (X n + X n)) (fun z => z ≤ C n))
      -- The upper part `(c' n, y]` against `n - x`.
      have hCy := hC1.eventually_lt hbLim (by linarith)
      have hupper := mass_le_of_reflect (e := 1) (S := S) (N := fun n => n - x n)
        (u := fun n => C n + 1) (v := y) hP.le_atTop one_pos ho₂ hN1 hC1 hbLim (by
          filter_upwards [hP.omits, hblock, hCy, hyx, hxS, hpos] with n hnS hn hCy hyx hxS hn0
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
          rw [div_lt_div_iff_of_pos_right hn'] at hCy
          rw [← add_div, div_lt_iff₀ hn', one_mul] at hyx
          have hCy' : C n + 1 < y n := by exact_mod_cast hCy
          have hyx' : y n + x n < n := by exact_mod_cast hyx
          refine ⟨fun h => hnS ?_, hCy'.le, by omega, 0, Subsingleton.elim _ _, fun z hz => ?_⟩
          · have h' := (S n).add_mem h hxS
            rwa [show n - x n + x n = n by omega] at h'
          obtain ⟨hzO, hzC⟩ := Finset.mem_filter.mp hz
          obtain ⟨hz₁, -⟩ := Finset.mem_inter.mp hzO
          exact ⟨(mem_prefixMembers.mp hz₁).2, by omega, (Finset.mem_Icc.mp (hn.2.2 hz₁)).2,
            Subsingleton.elim _ _⟩)
      -- The lower part `[2x, c' n]` against `n - y_D`.
      have hyDn := hyDLim.eventually (gt_mem_nhds (show bD < 1 by linarith))
      have hN2 : Tendsto (fun n => ((n - yD n : ℕ) : ℝ) / n) U (𝓝 (1 - bD)) := by
        refine (hone.sub hyDLim).congr' ?_
        filter_upwards [hyDn, hpos] with n hyDn hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        rw [div_lt_iff₀ hn', one_mul] at hyDn
        have h1 : yD n ≤ n := by exact_mod_cast hyDn.le
        rw [Nat.cast_sub h1, sub_div]
      have h2xC := h2x.eventually_lt hC (by linarith)
      have hCyD := (hC.add hyDLim).eventually (gt_mem_nhds (show c' + bD < 1 by linarith))
      have hlower := mass_le_of_reflect (e := 1) (S := S) (N := fun n => n - yD n)
        (u := fun n => 2 * x n) (v := C) hP.le_atTop one_pos ho₁ hN2 h2x hC (by
          filter_upwards [hP.omits, hblock, h2xC, hCyD, hyDS, hpos] with n hnS hn h2xC hCyD hyDS
            hn0
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
          rw [div_lt_div_iff_of_pos_right hn'] at h2xC
          rw [← add_div, div_lt_iff₀ hn', one_mul] at hCyD
          have h2xC' : 2 * x n < C n := by exact_mod_cast h2xC
          have hCyD' : C n + yD n < n := by exact_mod_cast hCyD
          refine ⟨fun h => hnS ?_, h2xC'.le, by omega, 0, Subsingleton.elim _ _, fun z hz => ?_⟩
          · have h' := (S n).add_mem h hyDS
            rwa [show n - yD n + yD n = n by omega] at h'
          obtain ⟨hzO, hzC⟩ := Finset.mem_filter.mp hz
          obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hzO
          obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz₂
          have := (Finset.mem_Icc.mp (hn.2.2 hp)).1
          have := (Finset.mem_Icc.mp (hn.2.2 hq)).1
          exact ⟨(mem_prefixMembers.mp hz₁).2, by have := hxn n; omega, hzC,
            Subsingleton.elim _ _⟩)
      simp only [Nat.cast_one, one_mul] at hupper hlower
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hupper
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hlower
      rcases min_cases a (1 - 2 * β) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases max_cases (2 * β) (1 - a) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> linarith
    · -- From `19/105` to `11/56`: reflect the overlap in `n - x`.
      have hov := mass_le_of_reflect (e := 1) (S := S) (N := fun n => n - x n)
        (u := fun n => 2 * x n) (v := y) hP.le_atTop one_pos ho hN1 h2x hbLim (by
          filter_upwards [hP.omits, hblock, h2xy, hyx, hxS, hpos] with n hnS hn hxy hyx hxS hn0
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
          rw [div_lt_div_iff_of_pos_right hn'] at hxy
          rw [← add_div, div_lt_iff₀ hn', one_mul] at hyx
          have hxy' : 2 * x n < y n := by exact_mod_cast hxy
          have hyx' : y n + x n < n := by exact_mod_cast hyx
          refine ⟨fun h => hnS ?_, hxy'.le, by omega, 0, Subsingleton.elim _ _, fun z hz => ?_⟩
          · have h' := (S n).add_mem h hxS
            rwa [show n - x n + x n = n by omega] at h'
          obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
          obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz₂
          have := (Finset.mem_Icc.mp (hn.2.2 hp)).1
          have := (Finset.mem_Icc.mp (hn.2.2 hq)).1
          exact ⟨(S n).add_mem (mem_prefixMembers.mp hp).2 (mem_prefixMembers.mp hq).2,
            by have := hxn n; omega,
            (Finset.mem_Icc.mp (hn.2.2 hz₁)).2, Subsingleton.elim _ _⟩)
      simp only [Nat.cast_one, one_mul] at hov
      rcases min_cases a (1 - 2 * β) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases max_cases (2 * β) (1 - a) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
        rcases min_cases (2 * a) (1 - a - β) with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
        rcases max_cases β (1 - a - 2 * a) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> linarith
  · -- Type `(2,1)`: the fourfold interval on the even lattice contains `n`.
    have hρ : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 4 * ρ := by
      filter_upwards [h420] with n hn
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 420).trans hn)]
      have h4 : (4 : ZMod 2) = 0 := by decide
      rw [h4, zero_mul]
    norm_num at hwLo hwHi
    exact hhit 4 (by decide) hρ (by norm_num; linarith) (by norm_num; linarith)
  · omega

/-- **Anchor A5 from `1/7`.** On multiples of 420 with `a ≥ 1/7`, `P(37/84) ≤ 3/28`. -/
theorem profile_le_upper (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 7 ≤ a) : P (37 / 84) ≤ 3 / 28 := by
  rcases le_or_gt a (9 / 56) with ha₁ | ha₁
  · exact profile_le_of_emptyDonor hP h420 ha ha₁
  rcases le_or_gt a (17 / 100) with ha₂ | ha₂
  · exact profile_le_of_twoWindows hP h420 ha₁.le ha₂
  rcases le_or_gt (1 / 3) a with ha₃ | ha₃
  · -- From `1/3` the site bound suffices.
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
    rcases le_total a (37 / 84) with ha₄ | ha₄
    · have := profile_sub_le hP.toIsProfile ha₄
      linarith
    · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ha₄]
      norm_num
  by_contra! hex
  rcases le_or_gt a (19 / 105) with ha₄ | ha₄
  · obtain ⟨ha₅, hdonor⟩ := shortDonor hP h420 ha₂.le ha₄ hex
    exact hex.not_ge (wholePrefix hP h420 ha₅ ha₃ fun _ => hdonor)
  · exact hex.not_ge (wholePrefix hP h420 (by linarith) ha₃ fun h => absurd h (by linarith))

end Erdos361.A5
