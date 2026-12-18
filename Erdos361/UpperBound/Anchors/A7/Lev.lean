module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Rows.T3.Reflect
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Anchor A7 from three eighths of the cutoff onward

The prefix has difference step `d` and translated Lev parameter `k` with
`d k m ≤ b - a ≤ d (k + 1) m`. Since `b - a ≤ 5s/8 < 3m`, only the types `(2,1)`, `(1,1)` and
`(1,2)` occur. The first two represent the target by a Lev interval. For `(1,2)` the doubling
bound gives `|P| + |2P| ≥ 4m n`, and the union `P ∪ 2P` and the overlap `P ∩ 2P` are bounded by
reflection in `n` and in `n - 2x`, or in `n - x` from `a ≥ 2s/5`. Up to `s = 4/9` the same
argument holds from `a ≥ 2s/5`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A7

/-- Repeated sums of members of a submonoid remain in the submonoid. -/
private theorem mem_of_mem_nsmul {S : AddSubmonoid ℕ} {X : Finset ℕ} (hX : ∀ w ∈ X, w ∈ S)
    {k w : ℕ} (hw : w ∈ k • X) : w ∈ S := by
  induction k generalizing w with
  | zero =>
    have hw0 : w = 0 := by simpa using hw
    simp [hw0]
  | succ k ih =>
    rw [succ_nsmul] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hw
    exact S.add_mem (ih hx) (hX y hy)

/-- A finite set of naturals at most `T` has at most `T + 1` members. -/
private theorem card_le_of_le {X : Finset ℕ} {T : ℕ} (hX : ∀ z ∈ X, z ≤ T) : X.card ≤ T + 1 := by
  have h := Finset.card_le_card (show X ⊆ Finset.range (T + 1) from fun z hz =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hX z hz)))
  rwa [Finset.card_range] at h

/-- **Anchor A7 for `a ≥ 3s/8`.** On multiples of six with `2/5 ≤ s ≤ 4/9`, a standing profile
whose scale is at least three eighths of the cutoff has `P(s) ≤ s/4` when `s ≤ 5/12`, or when
`s ≥ 5/12` and the scale is at least `2s/5`. -/
theorem profile_le_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 2 / 5 ≤ s) (hs1 : s ≤ 4 / 9) (ha : 3 * s / 8 ≤ a)
    (hgate : s ≤ 5 / 12 ∨ 5 / 12 ≤ s ∧ 2 * s / 5 ≤ a) : P s ≤ s / 4 := by
  classical
  by_contra! hex
  have hs : 0 ≤ s := by linarith
  have hm : 0 < P s := by linarith
  obtain ⟨y, b, hab, hbs, -, hbLim, hwLim, hblock⟩ := exists_prefixTop hP hs hm
  let E (n : ℕ) := ⌊s * n⌋₊
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let x (n : ℕ) := leastPositive (S n)
  have hXcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hxn (n : ℕ) : x n = leastPositive (S n) := rfl
  have hEn (n : ℕ) : (E n : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))
  obtain ⟨d, j, ρ, hd, hj, -, -, hstep, hwLo, hwHi, hnsmul, hends⟩ :=
    Shared.levLimitingBlock U X x y (P s) a (b - a) hP.le_atTop hblock hXcard hm hP.scale hwLim
  have hjd : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hm.le]
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj2 : j ≤ 2 := (Nat.le_mul_of_pos_left j hd).trans hjd
  have hhit (k : ℕ) (hk : 2 * j ≤ k) (hρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hlo : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s < 1)
      (hhi : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P s) :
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
  interval_cases d <;> interval_cases j
  · -- Type `(1,1)`: the triple and fourfold intervals force `b ≥ 4m > s`.
    have hρ (k : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    norm_num at hwLo
    have h₃ : 2 * a + b + 2 * P s ≤ 1 := by
      by_contra! h
      exact hhit 3 (by decide) (hρ 3) (by norm_num; linarith) (by norm_num; linarith)
    have h₄ : 1 ≤ 2 * a + 2 * b - 2 * P s := by
      by_contra! h
      exact hhit 4 (by decide) (hρ 4) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  · -- Type `(1,2)`: doubling, then reflection of the union and of the overlap.
    norm_num at hwLo
    have hXX (n : ℕ) : ∀ z ∈ X n + X n, z ≤ 2 * E n := fun z hz => by
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
      have := (mem_prefixMembers.mp hp).1.2
      have := (mem_prefixMembers.mp hq).1.2
      omega
    have hbound (F : ℕ → Finset ℕ) (hF : ∀ n, ∀ z ∈ F n, z ≤ 2 * E n) :
        ∀ᶠ n in U, 0 ≤ ((F n).card : ℝ) / n ∧ ((F n).card : ℝ) / n ≤ 2 * s + 1 := by
      filter_upwards [hpos] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hc : ((F n).card : ℝ) ≤ 2 * E n + 1 := by exact_mod_cast card_le_of_le (hF n)
      refine ⟨by positivity, (div_le_iff₀ (by linarith)).mpr ?_⟩
      nlinarith [hEn n]
    obtain ⟨c, -, -, hc⟩ := Shared.boundedTendsto U (fun n => ((X n + X n).card : ℝ) / n) 0
      (2 * s + 1) (hbound _ hXX)
    obtain ⟨μ, -, -, hμ⟩ := Shared.boundedTendsto U (fun n => ((X n ∪ (X n + X n)).card : ℝ) / n)
      0 (2 * s + 1) (hbound _ fun n z hz => by
        rcases Finset.mem_union.mp hz with hz | hz
        · have := (mem_prefixMembers.mp hz).1.2
          omega
        · exact hXX n z hz)
    obtain ⟨o, -, -, ho⟩ := Shared.boundedTendsto U (fun n => ((X n ∩ (X n + X n)).card : ℝ) / n)
      0 (2 * s + 1) (hbound _ fun n z hz => hXX n z (Finset.mem_inter.mp hz).2)
    have hfr := Shared.limitingFreiman U X 1 (P s) (b - a) c x y (by
      filter_upwards [hblock, hstep] with n hn hn'
      exact ⟨hn.1, hn.2.1, hn.2.2, hn'.1⟩) le_rfl hP.le_atTop hXcard hm hwLim hc
    have hsum : μ + o = P s + c := by
      refine tendsto_nhds_unique (hμ.add ho) ((hXcard.add hc).congr fun n => ?_)
      rw [← add_div, ← add_div]
      exact_mod_cast congrArg (fun t : ℕ => (t : ℝ) / n)
        (Finset.card_union_add_card_inter (X n) (X n + X n)).symm
    have hdouble : 3 * P s ≤ c := by
      have hfr' := hfr
      simp only [Nat.cast_one, div_one] at hfr'
      rcases min_le_iff.mp hfr' with h | h <;> linarith
    -- The union of the prefix and its double lies in `[x, 2y]` and omits reflections in `n`.
    have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hpos] with n hn
        rw [div_self (by exact_mod_cast hn.ne')])
    have h2y : Tendsto (fun n => ((2 * y n : ℕ) : ℝ) / n) U (𝓝 (2 * b)) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hbLim.const_mul 2
    have h2x : Tendsto (fun n => ((2 * x n : ℕ) : ℝ) / n) U (𝓝 (2 * a)) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hx.const_mul 2
    have hyn := h2y.eventually (gt_mem_nhds (show 2 * b < 1 by linarith))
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
    -- The overlap lies in `[2x, y]`.
    have hzero1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
    have hwidth : o ≤ max (b - 2 * a) 0 := by
      have hlim : Tendsto (fun n => max ((y n : ℝ) / n + 1 / n - 2 * ((x n : ℝ) / n)) 0) U
          (𝓝 (max (b - 2 * a) 0)) := by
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
    rcases le_or_gt b (2 * a) with hb2 | hb2
    · -- The overlap has zero mass and the union bound suffices.
      have ho0 : o ≤ 0 := hwidth.trans (by rw [max_eq_right (by linarith)])
      simp only [Nat.cast_one, one_mul] at hunion
      rcases min_cases a (1 - 2 * b) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases max_cases (2 * b) (1 - a) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> linarith
    -- The overlap is bounded by its width `b - 2a` and omits reflections in `n - x`.
    have ho1 : o ≤ b - 2 * a := hwidth.trans (by rw [max_eq_left (by linarith)])
    have h2xy := h2x.eventually_lt hbLim hb2
    have hyx := (hbLim.add h2x).eventually (gt_mem_nhds (show b + 2 * a < 1 by linarith))
    have hN1 : Tendsto (fun n => ((n - x n : ℕ) : ℝ) / n) U (𝓝 (1 - a)) := by
      refine (hone.sub hx).congr' ?_
      filter_upwards [h2xy, hyx, hpos] with n hxy hyx hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [← add_div, div_lt_iff₀ hn', one_mul] at hyx
      have h1 : x n ≤ n := by
        have : ((2 * x n : ℕ) : ℝ) ≤ n := by
          have := Nat.cast_nonneg (α := ℝ) (y n)
          linarith
        have : 2 * x n ≤ n := by exact_mod_cast this
        omega
      rw [Nat.cast_sub h1, sub_div]
    have hov := mass_le_of_reflect (e := 1) (S := S) (N := fun n => n - x n)
      (u := fun n => 2 * x n) (v := y) hP.le_atTop one_pos ho hN1 h2x hbLim (by
        filter_upwards [hP.omits, hblock, h2xy, hyx, hpos] with n hnS hn hxy hyx hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        rw [div_lt_div_iff_of_pos_right hn'] at hxy
        rw [← add_div, div_lt_iff₀ hn', one_mul] at hyx
        have hxy' : 2 * x n < y n := by exact_mod_cast hxy
        have hyx' : y n + 2 * x n < n := by exact_mod_cast hyx
        have hxS := (mem_prefixMembers.mp hn.1).2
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
    have hN2 : Tendsto (fun n => ((n - 2 * x n : ℕ) : ℝ) / n) U (𝓝 (1 - 2 * a)) := by
      refine (hone.sub h2x).congr' ?_
      filter_upwards [h2xy, hyx, hpos] with n hxy hyx hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [← add_div, div_lt_iff₀ hn', one_mul] at hyx
      have h2 : 2 * x n ≤ n := by
        have : ((2 * x n : ℕ) : ℝ) ≤ n := by
          have := Nat.cast_nonneg (α := ℝ) (y n)
          linarith
        exact_mod_cast this
      rw [Nat.cast_sub h2, sub_div]
    have hov₂ := mass_le_of_reflect (e := 1) (S := S) (N := fun n => n - 2 * x n)
      (u := fun n => 2 * x n) (v := y) hP.le_atTop one_pos ho hN2 h2x hbLim (by
        filter_upwards [hP.omits, hblock, h2xy, hyx, hpos] with n hnS hn hxy hyx hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        rw [div_lt_div_iff_of_pos_right hn'] at hxy
        rw [← add_div, div_lt_iff₀ hn', one_mul] at hyx
        have hxy' : 2 * x n < y n := by exact_mod_cast hxy
        have hyx' : y n + 2 * x n < n := by exact_mod_cast hyx
        have hxS := (mem_prefixMembers.mp hn.1).2
        refine ⟨fun h => hnS ?_, hxy'.le, by omega, 0, Subsingleton.elim _ _, fun z hz => ?_⟩
        · have h' := (S n).add_mem h ((S n).add_mem hxS hxS)
          rwa [show n - 2 * x n + (x n + x n) = n by omega] at h'
        obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
        obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz₂
        have := (Finset.mem_Icc.mp (hn.2.2 hp)).1
        have := (Finset.mem_Icc.mp (hn.2.2 hq)).1
        exact ⟨(S n).add_mem (mem_prefixMembers.mp hp).2 (mem_prefixMembers.mp hq).2,
          by have := hxn n; omega,
          (Finset.mem_Icc.mp (hn.2.2 hz₁)).2, Subsingleton.elim _ _⟩)
    simp only [Nat.cast_one, one_mul] at hunion hov hov₂
    rcases hgate with hg | ⟨hg, hg'⟩
    · rcases le_or_gt (1 / 6 : ℝ) a with ha6 | ha6
      · -- From a sixth onward the width bound suffices.
        rcases min_cases a (1 - 2 * b) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          rcases max_cases (2 * b) (1 - a) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> linarith
      · -- Below a sixth use the reflection in `n - 2x`.
        rcases min_cases a (1 - 2 * b) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          rcases max_cases (2 * b) (1 - a) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
          rcases min_cases (2 * a) (1 - 2 * a - b) with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
          rcases max_cases b (1 - 2 * a - 2 * a) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> linarith
    · -- From `2s/5` on use the reflection in `n - x`.
      rcases min_cases a (1 - 2 * b) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases max_cases (2 * b) (1 - a) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
        rcases min_cases (2 * a) (1 - a - b) with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
        rcases max_cases b (1 - a - 2 * a) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> linarith
  · -- Type `(2,1)`: the fourfold interval on the even lattice contains `n`.
    have hρ : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 4 * ρ := by
      filter_upwards [hS] with n hn
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 6).trans hn.1)]
      have h4 : (4 : ZMod 2) = 0 := by decide
      rw [h4, zero_mul]
    norm_num at hwLo hwHi
    exact hhit 4 (by decide) hρ (by norm_num; linarith) (by norm_num; linarith)
  · omega

end Erdos361.A7
