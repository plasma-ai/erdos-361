module

public import Erdos361.Exact.FourthProfileZeroData
import Erdos361.UpperBound.Rows.Row0.TwoLines
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two-line case at equality with large doubling on the zero line -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row0

set_option maxHeartbeats 1400000 in
/-- If the line through zero has large doubling, the other line supplies a ray
covering the target. Step seven is excluded by using seven copies. -/
theorem fourth_two_lines {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D₀ : FourthZeroData U S P a) {B A V : ℕ → Finset ℕ} {x : ℕ → ℕ} {K : ℕ} {m D : ℝ}
    (hB : ∀ᶠ n in U, ∀ y, y ∈ B n ↔ y ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧ y ∈ S n)
    (hm : Tendsto (fun n => ((B n).card : ℝ) / n) U (𝓝 m)) (hexcess : 1 / 30 ≤ m)
    (hD : Tendsto (fun n => ((B n + B n).card : ℝ) / n) U (𝓝 D)) (hcap : D ≤ 56 / 459)
    (hK : 5 ≤ K)
    (hlines : ∀ᶠ n in U, Disjoint (A n) (V n) ∧ A n ∪ V n = B n ∧
      (A n + A n).card + (A n + V n).card + (V n + V n).card ≤ (B n + B n).card ∧
      0 < x n ∧ x n ∈ S n ∧ (∀ j ≤ K, j * x n ∈ A n) ∧ (V n).Nonempty ∧
      ∀ y ∈ V n, ⌊(7 / 30 : ℝ) * n⌋₊ < 2 * y ∧ (y + x n ≤ ⌊(7 / 30 : ℝ) * n⌋₊ → y + x n ∈ V n))
    (hlarge : ∀ᶠ n in U, 3 * (A n).card ≤ (A n + A n).card + 3) : False := by
  classical
  have hP := D₀.hP
  have hdiv := D₀.hd
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → ℕ, E = fun n : ℕ => ⌊(7 / 30 : ℝ) * n⌋₊ := ⟨_, rfl⟩
  have hEle (n : ℕ) : (E n : ℝ) ≤ 7 / 30 * n := by
    rw [hEdef]
    exact Nat.floor_le (by positivity)
  have hE30 (n : ℕ) : 30 * E n ≤ 7 * n := by
    have : ((30 * E n : ℕ) : ℝ) ≤ ((7 * n : ℕ) : ℝ) := by push_cast; linarith [hEle n]
    exact_mod_cast this
  replace hB : ∀ᶠ n in U, ∀ y, y ∈ B n ↔ y ≤ E n ∧ y ∈ S n := by rw [hEdef]; exact hB
  replace hlines : ∀ᶠ n in U, Disjoint (A n) (V n) ∧ A n ∪ V n = B n ∧
      (A n + A n).card + (A n + V n).card + (V n + V n).card ≤ (B n + B n).card ∧
      0 < x n ∧ x n ∈ S n ∧ (∀ j ≤ K, j * x n ∈ A n) ∧ (V n).Nonempty ∧
      ∀ y ∈ V n, E n < 2 * y ∧ (y + x n ≤ E n → y + x n ∈ V n) := by
    rw [hEdef]
    exact hlines
  -- Members of the lines lie in the prefix.
  have hmem : ∀ᶠ n in U, (∀ y ∈ A n, y ≤ E n ∧ y ∈ S n) ∧ ∀ y ∈ V n, y ≤ E n ∧ y ∈ S n := by
    filter_upwards [hB, hlines] with n hBn ⟨_, hAV, _⟩
    refine ⟨fun y hy => (hBn y).mp ?_, fun y hy => (hBn y).mp ?_⟩
    · rw [← hAV]; exact Finset.mem_union_left _ hy
    · rw [← hAV]; exact Finset.mem_union_right _ hy
  -- A comparison of eventual counts passes to their limits.
  have hle_lim {f g : ℕ → ℝ} {F G c : ℝ} (hF : Tendsto (fun n => f n / n) U (𝓝 F))
      (hG : Tendsto (fun n => g n / n) U (𝓝 G)) (h : ∀ᶠ n in U, f n ≤ g n + c) : F ≤ G := by
    have hG' : Tendsto (fun n : ℕ => g n / n + c * (1 / n)) U (𝓝 (G + c * 0)) :=
      hG.add (hinv.const_mul c)
    rw [mul_zero, add_zero] at hG'
    refine le_of_tendsto_of_tendsto hF hG' ?_
    filter_upwards [h, hpos] with n hn hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    rw [← mul_div_assoc, mul_one, ← add_div]
    exact div_le_div_of_nonneg_right hn hn'.le
  have hlim (f : ℕ → ℕ) (hf : ∀ᶠ n in U, f n ≤ (B n + B n).card) :
      ∃ c, 0 ≤ c ∧ Tendsto (fun n => (f n : ℝ) / n) U (𝓝 c) := by
    obtain ⟨c, hc, -, h⟩ := Shared.boundedTendsto U (fun n => (f n : ℝ) / n) 0 2 (by
      filter_upwards [hf, hB, hpos] with n hfn hBn hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hsub : B n + B n ⊆ Finset.range (2 * E n + 1) := by
        intro s hs
        obtain ⟨y, hy, y', hy', rfl⟩ := Finset.mem_add.mp hs
        have := ((hBn y).mp hy).1
        have := ((hBn y').mp hy').1
        exact Finset.mem_range.mpr (by omega)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      have h2 : f n ≤ 2 * n := by have := hE30 n; omega
      exact ⟨by positivity, (div_le_iff₀ hn').mpr (by exact_mod_cast h2)⟩)
    exact ⟨c, hc, h⟩
  have hsumsle : ∀ᶠ n in U, (A n + A n).card ≤ (B n + B n).card ∧
      (A n + V n).card ≤ (B n + B n).card ∧ (V n + V n).card ≤ (B n + B n).card ∧
      (A n).card ≤ (B n + B n).card ∧ (V n).card ≤ (B n + B n).card := by
    filter_upwards [hlines] with n ⟨_, _, hsums, _, _, hZ, _⟩
    have h0 : 0 ∈ A n := by simpa using hZ 0 (Nat.zero_le _)
    have hA : (A n).card ≤ (A n + A n).card :=
      Finset.card_le_card fun y hy => Finset.mem_add.mpr ⟨0, h0, y, hy, zero_add y⟩
    have hV : (V n).card ≤ (A n + V n).card :=
      Finset.card_le_card fun y hy => Finset.mem_add.mpr ⟨0, h0, y, hy, zero_add y⟩
    omega
  obtain ⟨u, hu₀, hu⟩ := hlim (fun n => (A n).card) (hsumsle.mono fun _ h => h.2.2.2.1)
  obtain ⟨w, hw₀, hw⟩ := hlim (fun n => (V n).card) (hsumsle.mono fun _ h => h.2.2.2.2)
  obtain ⟨α, -, hα⟩ := hlim (fun n => (A n + A n).card) (hsumsle.mono fun _ h => h.1)
  obtain ⟨β, -, hβ⟩ := hlim (fun n => (A n + V n).card) (hsumsle.mono fun _ h => h.2.1)
  obtain ⟨γ, -, hγ⟩ := hlim (fun n => (V n + V n).card) (hsumsle.mono fun _ h => h.2.2.1)
  have hmuw : m = u + w := by
    refine tendsto_nhds_unique hm ((hu.add hw).congr' ?_)
    filter_upwards [hlines] with n ⟨hdisj, hAV, _⟩
    rw [← hAV, Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  have hsumD : α + β + γ ≤ D := by
    refine hle_lim (f := fun n => ((A n + A n).card : ℝ) + (A n + V n).card + (V n + V n).card)
      (c := 0) (((hα.add hβ).add hγ).congr fun n => by simp only [add_div]) hD ?_
    filter_upwards [hlines] with n ⟨_, _, hsums, _⟩
    rw [add_zero]
    exact_mod_cast hsums
  have hα3 : 3 * u ≤ α := by
    refine hle_lim (f := fun n => 3 * ((A n).card : ℝ)) (c := 3)
      ((hu.const_mul 3).congr fun n => by simp only [mul_div_assoc]) hα ?_
    filter_upwards [hlarge] with n h
    exact_mod_cast h
  have hβ1 : u + w ≤ β := by
    refine hle_lim (f := fun n => ((A n).card : ℝ) + (V n).card) (c := 1)
      ((hu.add hw).congr fun n => by simp only [add_div]) hβ ?_
    filter_upwards [hlines] with n ⟨_, _, _, _, _, hZ, hVne, _⟩
    have h0 : (A n).Nonempty := ⟨0, by simpa using hZ 0 (Nat.zero_le _)⟩
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd h0 hVne
    exact_mod_cast (by omega : (A n).card + (V n).card ≤ (A n + V n).card + 1)
  have hγ2 : 2 * w ≤ γ := by
    refine hle_lim (f := fun n => 2 * ((V n).card : ℝ)) (c := 1)
      ((hw.const_mul 2).congr fun n => by simp only [mul_div_assoc]) hγ ?_
    filter_upwards [hlines] with n ⟨_, _, _, _, _, _, hVne, _⟩
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hVne hVne
    exact_mod_cast (by omega : 2 * (V n).card ≤ (V n + V n).card + 1)
  -- Large doubling of the other line exceeds the cap.
  by_cases hV₁ : ∀ᶠ n in U, 3 * (V n).card ≤ (V n + V n).card + 3
  · have hγ3 : 3 * w ≤ γ := by
      refine hle_lim (f := fun n => 3 * ((V n).card : ℝ)) (c := 3)
        ((hw.const_mul 3).congr fun n => by simp only [mul_div_assoc]) hγ ?_
      filter_upwards [hV₁] with n h
      exact_mod_cast h
    linarith
  have hVsmall : ∀ᶠ n in U, (V n + V n).card + 4 ≤ 3 * (V n).card :=
    (Ultrafilter.eventually_not.mpr hV₁).mono fun _ h => by omega
  -- Distinct classes modulo the minimum on the other line exceed the cap.
  by_cases hV₂ : ∀ᶠ n in U, ∀ y ∈ V n, y + x n ∉ V n
  · have hβ6 : 6 * w ≤ β := by
      refine hle_lim (f := fun n => 6 * ((V n).card : ℝ)) (c := 0)
        ((hw.const_mul 6).congr fun n => by simp only [mul_div_assoc]) hβ ?_
      filter_upwards [hV₂, hlines, hmem] with n hV ⟨_, _, _, hx, _, hZ, _, hVcl⟩ ⟨_, hVE⟩
      have hinj : ((V n).image (· % x n)).card = (V n).card := by
        apply Finset.card_image_of_injOn
        intro y hy y' hy' hyy
        simp only at hyy
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have hd : x n ∣ y' - y := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hyy.symm)
          have := Nat.le_of_dvd (by omega) hd
          exact hV y hy ((hVcl y hy).2 (by have := (hVE y' hy').1; omega))
        · have hd : x n ∣ y - y' := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hyy)
          have := Nat.le_of_dvd (by omega) hd
          exact hV y' hy' ((hVcl y' hy').2 (by have := (hVE y hy).1; omega))
      have hcls := card_add_ge_classes (A := V n) (Z := A n) hx hZ
      rw [hinj] at hcls
      have : 6 * (V n).card ≤ (A n + V n).card := by nlinarith
      rw [add_zero]
      exact_mod_cast this
    linarith
  have hrep : ∀ᶠ n in U, ∃ y ∈ V n, y + x n ∈ V n := by
    filter_upwards [Ultrafilter.eventually_not.mpr hV₂] with n h
    push Not at h
    exact h
  have hwlo : 26 / 2295 ≤ w := by linarith
  -- The step of the other line.
  obtain ⟨v₀, hv₀def⟩ : ∃ v₀ : ℕ → ℕ, v₀ = fun n =>
      if h : (V n).Nonempty then (V n).min' h else 0 := ⟨_, rfl⟩
  obtain ⟨dd, hdddef⟩ : ∃ dd : ℕ → ℕ, dd = fun n => ((V n).image (· - v₀ n)).gcd id :=
    ⟨_, rfl⟩
  have hline : ∀ᶠ n in U, v₀ n ∈ V n ∧ (∀ v ∈ V n, v₀ n ≤ v) ∧ E n < 2 * v₀ n ∧ 0 < dd n ∧
      (∀ v ∈ V n, dd n ∣ v - v₀ n) ∧ dd n * ((V n).card - 1) + v₀ n ≤ E n ∧
      ∀ h t : ℕ, 3 ≤ h → t % dd n = h * v₀ n % dd n →
        h * E n ≤ t + h * dd n * ((V n).card - 1) → t ∈ S n := by
    filter_upwards [hlines, hmem, hrep, hVsmall] with n ⟨_, _, _, hx, hxS, _, hVne, hVcl⟩
      ⟨_, hVE⟩ ⟨y, hy, hyx⟩ hsmall
    have hv₀ : v₀ n = (V n).min' hVne := by rw [hv₀def]; simp only [hVne, ↓reduceDIte]
    have hv₀mem : v₀ n ∈ V n := hv₀ ▸ Finset.min'_mem _ _
    have hmin : ∀ v ∈ V n, v₀ n ≤ v := fun v hv => hv₀ ▸ Finset.min'_le _ _ hv
    obtain ⟨hd, -, hdv, hdE, hray⟩ := line_ray hv₀mem hmin (fun v hv => (hVE v hv).1) hy hyx hx
      hsmall
    rw [hdddef]
    exact ⟨hv₀mem, hmin, (hVcl _ hv₀mem).1, hd, hdv, hdE,
      hray (S n) (fun v hv => (hVE v hv).2) hxS⟩
  -- The step is at most ten.
  have hVgrow : ∀ᶠ n in U, 7 * n < 660 * ((V n).card - 1) := by
    have hlimV : Tendsto (fun n : ℕ => ((V n).card : ℝ) / n - 1 / n) U (𝓝 (w - 0)) :=
      hw.sub hinv
    rw [sub_zero] at hlimV
    filter_upwards [hlimV.eventually (lt_mem_nhds (show (7 / 660 : ℝ) < w by linarith)),
      hpos, hlines] with n h hn ⟨_, _, _, _, _, _, hVne, _⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := Finset.card_pos.mpr hVne
    rw [← sub_div, lt_div_iff₀ hn'] at h
    have : ((7 * n : ℕ) : ℝ) < ((660 * ((V n).card - 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub h1]
      linarith
    exact_mod_cast this
  obtain ⟨d₀, hd₀10, hd₀⟩ := Shared.boundedEventuallyConst U dd 10 (by
    filter_upwards [hline, hVgrow] with n ⟨_, _, hEv, _, _, hdE, _⟩ hgrow
    by_contra h
    have h11 : 11 * ((V n).card - 1) ≤ dd n * ((V n).card - 1) := Nat.mul_le_mul_right _ (by omega)
    have := hE30 n
    omega)
  have hline' : ∀ᶠ n in U, v₀ n ∈ V n ∧ (∀ v ∈ V n, v₀ n ≤ v) ∧ E n < 2 * v₀ n ∧ 0 < d₀ ∧
      (∀ v ∈ V n, d₀ ∣ v - v₀ n) ∧ d₀ * ((V n).card - 1) + v₀ n ≤ E n ∧
      ∀ h t : ℕ, 3 ≤ h → t % d₀ = h * v₀ n % d₀ →
        h * E n ≤ t + h * d₀ * ((V n).card - 1) → t ∈ S n := by
    filter_upwards [hline, hd₀] with n h hn
    rw [← hn]
    exact h
  obtain ⟨n₀, -, -, -, hd₀pos, -⟩ := hline'.exists
  have hwd : 2 * d₀ * w ≤ 7 / 30 := by
    refine hle_lim (f := fun n => 2 * d₀ * ((V n).card : ℝ)) (g := fun n => 7 / 30 * n)
      (c := 2 * d₀) ((hw.const_mul (2 * (d₀ : ℝ))).congr fun n =>
        by simp only [mul_div_assoc]) ?_ ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    · filter_upwards [hline'] with n ⟨hv₀, _, hEv, _, _, hdE, _⟩
      have h1 : 1 ≤ (V n).card := Finset.card_pos.mpr ⟨_, hv₀⟩
      have e : d₀ * ((V n).card - 1) + d₀ = d₀ * (V n).card := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      have h2 : 2 * d₀ * (V n).card ≤ E n + 2 * d₀ := by
        rw [Nat.mul_assoc, ← e]
        omega
      have h3 : ((2 * d₀ * (V n).card : ℕ) : ℝ) ≤ ((E n + 2 * d₀ : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith [hEle n]
  -- The target on the ray.
  have hray (h : ℕ) (hh : 3 ≤ h) (hlimh : (h : ℝ) * (7 / 30) - h * d₀ * w < 1)
      (hcong : ∀ᶠ n in U, n % d₀ = h * v₀ n % d₀) : False := by
    have hlimV : Tendsto (fun n : ℕ => (h : ℝ) * (7 / 30) - h * d₀ * (((V n).card : ℝ) / n - 1 / n))
        U (𝓝 ((h : ℝ) * (7 / 30) - h * d₀ * (w - 0))) :=
      tendsto_const_nhds.sub ((hw.sub hinv).const_mul _)
    rw [sub_zero] at hlimV
    have hev : ∀ᶠ n : ℕ in U, False := by
      filter_upwards [hlimV.eventually (gt_mem_nhds hlimh), hpos, hline', hcong, hP.omits]
        with n hlt hn ⟨hv₀, _, _, _, _, _, hS⟩ hc hnS
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : 1 ≤ (V n).card := Finset.card_pos.mpr ⟨_, hv₀⟩
      apply hnS
      apply hS h n hh hc
      have key : (h : ℝ) * (7 / 30) * n - h * d₀ * ((V n).card - 1) =
          n * ((h : ℝ) * (7 / 30) - h * d₀ * (((V n).card : ℝ) / n - 1 / n)) := by
        field_simp
      have hlt' := mul_lt_of_lt_one_right hn' hlt
      rw [← key] at hlt'
      have hE' := mul_le_mul_of_nonneg_left (hEle n) (Nat.cast_nonneg (α := ℝ) h)
      have : ((h * E n : ℕ) : ℝ) < ((n + h * d₀ * ((V n).card - 1) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub h1]
        linarith
      exact_mod_cast this.le
    exact (hev.exists).elim fun _ h => h
  have hdn60 (k : ℕ) (hk : k ∣ 60060) : ∀ᶠ n in U, k ∣ n := hdiv.mono fun _ hn => hk.trans hn
  -- Small steps put the target on the ray.
  by_cases h6 : d₀ ≤ 6
  · obtain ⟨h, hh, hdh, hlimh⟩ : ∃ h : ℕ, 3 ≤ h ∧ d₀ ∣ h ∧ (h : ℝ) * (7 / 30) - h * d₀ * w < 1 := by
      interval_cases d₀
      · exact ⟨4, by norm_num, by norm_num, by push_cast; linarith⟩
      · exact ⟨4, by norm_num, by norm_num, by push_cast; linarith⟩
      · exact ⟨3, by norm_num, by norm_num, by push_cast; linarith⟩
      · exact ⟨4, by norm_num, by norm_num, by push_cast; linarith⟩
      · exact ⟨5, by norm_num, by norm_num, by push_cast; linarith⟩
      · exact ⟨6, by norm_num, by norm_num, by push_cast; linarith⟩
    have hd60 : d₀ ∣ 60060 := by interval_cases d₀ <;> decide
    apply hray h hh hlimh
    filter_upwards [hdn60 d₀ hd60] with n hn
    rw [Nat.mod_eq_zero_of_dvd hn, Nat.mod_eq_zero_of_dvd (hdh.mul_right _)]
  push Not at h6
  -- From step seven on the zero line lies in the multiples of the step.
  by_cases hA₁ : ∀ᶠ n in U, ∃ y ∈ A n, ¬ d₀ ∣ y
  · have hβ2 : u + 2 * w ≤ β := by
      refine hle_lim (f := fun n => ((A n).card : ℝ) + 2 * (V n).card) (c := 2)
        ((hu.add (hw.const_mul 2)).congr fun n => by simp only [add_div, mul_div_assoc]) hβ ?_
      filter_upwards [hA₁, hlines, hline'] with n ⟨y, hy, hyd⟩ ⟨_, _, _, _, _, hZ, hVne, _⟩
        ⟨_, hmin, _, _, hdv, _⟩
      have h0 : 0 ∈ A n := by simpa using hZ 0 (Nat.zero_le _)
      have hcls := card_add_ge_two_classes (c := v₀ n % d₀) h0 hy hyd hVne fun v hv =>
        ((Nat.modEq_iff_dvd' (hmin v hv)).mpr (hdv v hv)).symm
      exact_mod_cast hcls
    linarith
  have hAd : ∀ᶠ n in U, ∀ y ∈ A n, d₀ ∣ y := by
    filter_upwards [Ultrafilter.eventually_not.mpr hA₁] with n h
    push Not at h
    exact h
  -- Steps dividing the target: the halved inverse bound caps both lines.
  by_cases hdn : ∀ᶠ n in U, d₀ ∣ n
  · let η : ℚ := 1 / 1000
    have hη : (η : ℝ) = 1 / 1000 := by norm_num [η]
    obtain ⟨N, hN⟩ := divided_half_bound hd₀pos (η := η) (by norm_num [η])
    have hud : (d₀ : ℝ) * u ≤ 7 / 60 + d₀ * η := by
      refine hle_lim (f := fun n => (d₀ : ℝ) * (A n).card) (g := fun n => (7 / 60 + d₀ * η) * n)
        (c := d₀) ((hu.const_mul _).congr fun n => by simp only [mul_div_assoc]) ?_ ?_
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hpos] with n hn
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
      · filter_upwards [hdn, hP.omits, hmem, hAd, hP.le_atTop (eventually_ge_atTop N)]
          with n hn hnS ⟨hAE, _⟩ hAd hnN
        have hEn : E n ≤ n := by have := hE30 n; omega
        have hcap := hN n hnN hn (S n) hnS (A n) (E n) hEn fun z hz =>
          ⟨(hAE z hz).2, (hAE z hz).1, hAd z hz⟩
        have hcapR := (Rat.cast_le (K := ℝ)).mpr hcap
        push_cast at hcapR
        have hdiv' : ((E n / d₀ : ℕ) : ℝ) * d₀ ≤ E n := by
          exact_mod_cast Nat.div_mul_le_self (E n) d₀
        nlinarith [hEle n, mul_le_mul_of_nonneg_left hcapR (Nat.cast_nonneg (α := ℝ) d₀)]
    rw [hη] at hud
    have heq : d₀ = 7 := by
      have hd7 : 7 ≤ d₀ := by omega
      interval_cases d₀
      · rfl
      all_goals
        norm_num at hud hwd
        linarith only [hwd, hud, hmuw, hexcess]
    subst d₀
    apply hray 7 (by norm_num) (by
      norm_num at hud ⊢
      linarith only [hud, hmuw, hexcess])
    filter_upwards [hdn] with n hn
    rw [Nat.mod_eq_zero_of_dvd hn, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)]
  -- Steps eight and nine off the target: the minimum of the line is a unit.
  have hdn' : ∀ᶠ n in U, ¬ d₀ ∣ n := Ultrafilter.eventually_not.mpr hdn
  have hcop : ∀ᶠ n in U, Nat.Coprime (v₀ n) d₀ := by
    filter_upwards [D₀.hgcd, hB, hlines, hline', hAd]
      with n hgcd hBn ⟨_, hAV, _⟩ ⟨_, hmin, _, _, hdv, _⟩ hAd
    have hgcd' : (fullPrefix (S n) (E n)).gcd id = 1 := by rw [hEdef]; exact hgcd
    rw [Nat.Coprime, ← Nat.dvd_one, ← hgcd']
    apply Finset.dvd_gcd
    intro y hy
    rw [fullPrefix, Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact dvd_zero _
    · obtain ⟨-, hyE, hyS⟩ := mem_positivePrefix.mp hy
      have hyB : y ∈ B n := (hBn y).mpr ⟨hyE, hyS⟩
      rw [← hAV] at hyB
      rcases Finset.mem_union.mp hyB with hyA | hyV
      · exact (Nat.gcd_dvd_right _ _).trans (hAd y hyA)
      · have h1 := (Nat.gcd_dvd_right (v₀ n) d₀).trans (hdv y hyV)
        have h2 := Nat.dvd_add h1 (Nat.gcd_dvd_left (v₀ n) d₀)
        rwa [Nat.sub_add_cancel (hmin y hyV)] at h2
  have h89 : d₀ = 8 ∨ d₀ = 9 := by
    obtain ⟨n, hn60, hnd⟩ := (hdiv.and hdn').exists
    have h7 : d₀ ≠ 7 := by
      rintro rfl
      exact hnd ((by norm_num : 7 ∣ 60060).trans hn60)
    have h10 : d₀ ≠ 10 := by
      rintro rfl
      exact hnd ((by norm_num : 10 ∣ 60060).trans hn60)
    omega
  rcases h89 with rfl | rfl
  · apply hray 4 (by norm_num) (by push_cast; linarith)
    filter_upwards [hcop, hdiv, hdn'] with n hc hn60 hn8
    have h2 : ¬ 2 ∣ v₀ n := fun h => by
      have := Nat.dvd_gcd h (by norm_num : 2 ∣ 8)
      rw [Nat.Coprime.gcd_eq_one hc] at this
      omega
    have h4 : 4 ∣ n := (by norm_num : (4 : ℕ) ∣ 60060).trans hn60
    clear hc hn60
    omega
  · obtain ⟨r₀, hr₀8, hr₀⟩ := Shared.boundedEventuallyConst U (fun n => v₀ n % 9) 8
      (Eventually.of_forall fun n => by omega)
    obtain ⟨s₀, -, hs₀⟩ := Shared.boundedEventuallyConst U (fun n => n % 9) 8
      (Eventually.of_forall fun n => by omega)
    obtain ⟨n, hc, hn60, hn9, hr, hs⟩ := (hcop.and (hdiv.and (hdn'.and (hr₀.and hs₀)))).exists
    have h3 : ¬ 3 ∣ v₀ n := fun h => by
      have := Nat.dvd_gcd h (by norm_num : 3 ∣ 9)
      rw [Nat.Coprime.gcd_eq_one hc] at this
      omega
    have key : 3 * r₀ % 9 = s₀ ∨ 6 * r₀ % 9 = s₀ := by interval_cases r₀ <;> omega
    rcases key with hk | hk
    · apply hray 3 le_rfl (by push_cast; linarith)
      filter_upwards [hr₀, hs₀] with n hr hs
      omega
    · apply hray 6 (by norm_num) (by push_cast; linarith)
      filter_upwards [hr₀, hs₀] with n hr hs
      omega

end Erdos361.Reciprocal
