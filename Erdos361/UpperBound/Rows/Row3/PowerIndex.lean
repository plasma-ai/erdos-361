module

public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Scaled
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The index of a projected power

At a violation `Z_Y(t) > β Y` with `h t ≤ 1 + Y` and `h β ≥ 1`, the `h`-fold word of
`R = R(T)` misses `n` modulo the step `y_n`. Kneser's theorem in the stabilizer quotient
`ZMod e` of the word (`T2.exists_powerQuotient`) gives `e ∤ D` on multiples of `D`,
`|kB| ≥ k(|B| - 1) + 1` for `k ≤ h` and `h(|B| - 1) + 2 ≤ e` for the projection `B` of `R`; at
even `h` the half word `(h/2)B` raises the `2` to `3` at odd `e` and to `4` at even `e`. The
violation gives `|B|/e ≥ |R|/y_n > β`, which bounds `e`, so along the ultrafilter the order
`e`, the projection `B`, the target label `b` and a label `w` of `B` with the most holes in
the last window are constant. This is `A1.exists_sixfoldIndex` at any arity and any actual
step. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared

/-- At one target with the `h`-fold budget, some quotient order `e ∣ y` carries the omission of
`n`, the growth of the multiples of the projection `Q` of `R(T)`, the rank bound, the half-word
bound at even `h` and the fiber bound `|R| e ≤ |Q| y`. -/
private theorem power_quotient (S : AddSubmonoid ℕ) (n y T h D : ℕ) (hD₂ : 2 ∣ D) :
    ∃ e : ℕ, n ∉ S → D ∣ n → y ∈ S → 0 < y → 1 ≤ h → h * T + 1 ≤ n + y →
      0 < e ∧ e ∣ y ∧ ¬ e ∣ D ∧
      (n : ZMod e) ∉ h • (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e) ∧
      (∀ k ≤ h, 1 ≤ k → k * ((rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)).card ≤
        (k • (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)).card + (k - 1)) ∧
      h * ((rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)).card + 2 ≤ e + h ∧
      (Even h → e % 2 = 1 →
        h * ((rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)).card + 3 ≤ e + h) ∧
      (Even h → e % 2 = 0 →
        h * ((rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)).card + 4 ≤ e + h) ∧
      (rowResidues S y T).card * e ≤
        ((rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)).card * y := by
  classical
  by_cases hyp : n ∉ S ∧ D ∣ n ∧ y ∈ S ∧ 0 < y ∧ 1 ≤ h ∧ h * T + 1 ≤ n + y
  swap
  · exact ⟨0, fun h₁ h₂ h₃ h₄ h₅ h₆ => absurd ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ hyp⟩
  obtain ⟨hn, hclass, hy, hy₀, hh, hbudget⟩ := hyp
  obtain ⟨e, Q, hq⟩ := T2.exists_powerQuotient hy hy₀ hn hh hbudget
  refine ⟨e, fun _ _ _ _ _ _ => ?_⟩
  have : NeZero e := ⟨hq.order_pos.ne'⟩
  rw [hq.projection]
  have hD : ¬ e ∣ D := fun hd => hq.omits_order (hd.trans hclass)
  have hnEven : Even n := even_iff_two_dvd.mpr (hD₂.trans hclass)
  -- At even `h` the half word `(h/2) Q` misses the target.
  have hhalf (hev : Even h) : (Odd e → 2 * ((h / 2) • Q).card + 1 ≤ e) ∧
      (Even e → 2 * ((h / 2) • Q).card + 2 ≤ e) := by
    obtain ⟨m, rfl⟩ := hev
    have hm : (m + m) / 2 = m := by omega
    rw [hm]
    have := halfWordZMod e n (m • Q) (by rw [← add_nsmul]; exact hq.omits)
    exact ⟨this.1, fun he => this.2 he hnEven⟩
  have hgrow_half (hev : Even h) : h / 2 * Q.card ≤ ((h / 2) • Q).card + (h / 2 - 1) := by
    obtain ⟨m, rfl⟩ := hev
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    exact hq.partial_rank _ (by omega) (by omega)
  refine ⟨hq.order_pos, hq.order_dvd, hD, hq.omits, hq.partial_rank, hq.rank, fun hev he => ?_,
    fun hev he => ?_, hq.capacity⟩
  · have h₁ := (hhalf hev).1 (Nat.odd_iff.mpr he)
    have h₂ := hgrow_half hev
    obtain ⟨m, rfl⟩ := hev
    have hm : (m + m) / 2 = m := by omega
    rw [hm] at h₁ h₂
    have h₂' : m * Q.card + 1 ≤ (m • Q).card + m := by omega
    rw [add_mul]
    omega
  · have h₁ := (hhalf hev).2 (Nat.even_iff.mpr he)
    have h₂ := hgrow_half hev
    obtain ⟨m, rfl⟩ := hev
    have hm : (m + m) / 2 = m := by omega
    rw [hm] at h₁ h₂
    have h₂' : m * Q.card + 1 ≤ (m • Q).card + m := by omega
    rw [add_mul]
    omega

/-- **The index of a projected power**. Let the window mass at `t` modulo an actual step `y`
of scale `Y` exceed `β Y`, with `h t ≤ 1 + Y` and `h β ≥ 1`, on multiples of an even `D`.
Inward trimming at `h` equal slots and the quotient of the `h`-fold word fix, along the
ultrafilter, an order `e ∤ D`, the projection `B ∋ 0` of `R(T)` with `e β < |B|` and
`h(|B| - 1) + 2 ≤ e` (`+ 3` at odd `e` and `+ 4` at even `e` when `h` is even), the label
`b ∉ hB` of the targets, and a label `w ∈ B` with the most holes in the last window. -/
theorem exists_powerIndexOn {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t β : ℝ} {h D : ℕ} (hP : StandingProfile U S P a)
    (hy : IsActualPeriod U S y Y) (hclass : ∀ᶠ n in U, D ∣ n) (hD₂ : 2 ∣ D) (hh : 1 ≤ h)
    (hβ : 1 ≤ h * β) (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y)
    (hviol : β * Y < windowMass P Y t) :
    ∃ (e : ℕ) (T : ℕ → ℕ) (b w : ZMod e) (B : Finset (ZMod e)), 0 < e ∧ ¬ e ∣ D ∧
      (e : ℝ) * β < B.card ∧ h * B.card + 2 ≤ e + h ∧
      (Even h → e % 2 = 1 → h * B.card + 3 ≤ e + h) ∧
      (Even h → e % 2 = 0 → h * B.card + 4 ≤ e + h) ∧
      (0 : ZMod e) ∈ B ∧ w ∈ B ∧ b ∉ h • B ∧
      (∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1)) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
        (𝓝 (windowMass P Y t)) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
        (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B ∧
        ∀ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ windowHoles (S n) (y n) e (T n) w := by
  classical
  have hl := hP.le_atTop
  have hY := hy.pos
  set z := windowMass P Y t
  have hβ0 : 0 < β := by
    by_contra! hb
    have : (h : ℝ) * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg h) hb
    linarith
  -- A rate `(N + 1) β/N` strictly between `β` and `z/Y`.
  obtain ⟨N, hN⟩ := exists_nat_gt (β * Y / (z - β * Y))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by positivity) (by linarith)) hN
  have hrate : ((N : ℝ) + 1) * β * Y < N * z := by
    rw [div_lt_iff₀ (by linarith)] at hN
    linarith
  -- `h` equal slots at `t`.
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  obtain ⟨W, -, hlim, hbud, horder, hmass⟩ := inwardTrim U S P y Y (fun n => n) 1 h
    (fun _ => t) hP.toIsProfile hy hone (by linarith) (fun _ => ht)
    (by simpa [Finset.sum_const, mul_comm] using hbudget)
  have hh0 : 0 < h := hh
  set T := W ⟨0, hh0⟩
  have hsame (i : Fin h) (n : ℕ) : W i n = T n :=
    le_antisymm (horder i _ le_rfl n) (horder _ i le_rfl n)
  have hbud' : ∀ᶠ n in U, h * T n + 1 ≤ n + y n := by
    filter_upwards [hbud] with n hb
    simpa only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      using hb
  have hz : Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U (𝓝 z) :=
    hmass _
  have hstrict : ∀ᶠ n in U,
      ((N : ℝ) + 1) * β * y n < N * (rowResidues (S n) (y n) (T n)).card := by
    have hdiff := (hz.const_mul (N : ℝ)).sub (hy.tendsto.const_mul (((N : ℝ) + 1) * β))
    filter_upwards [hdiff.eventually (lt_mem_nhds (sub_pos.mpr hrate)),
      hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h' : ((N : ℝ) + 1) * β * ((y n : ℝ) / n) <
        N * (((rowResidues (S n) (y n) (T n)).card : ℝ) / n) := sub_pos.mp hn
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at h'
    exact h'
  -- At a fixed order the rate gives `(N + 1) β e < N |Q|`.
  have hrateQ {n e : ℕ} (he : 0 < e) {k : ℕ}
      (hcard : (rowResidues (S n) (y n) (T n)).card * e ≤ k * y n)
      (hs : ((N : ℝ) + 1) * β * y n < N * (rowResidues (S n) (y n) (T n)).card)
      (hy0 : 0 < y n) : ((N : ℝ) + 1) * β * e < N * k := by
    have hc : ((rowResidues (S n) (y n) (T n)).card : ℝ) * e ≤ k * y n := by exact_mod_cast hcard
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hy' : (0 : ℝ) < y n := by exact_mod_cast hy0
    have h₁ := mul_lt_mul_of_pos_right hs he'
    have h₂ : ((N : ℝ) + 1) * β * e * y n < N * k * y n := by nlinarith
    exact lt_of_mul_lt_mul_right h₂ hy'.le
  -- The quotient at each target, with order below `N h`.
  choose E hE using fun n => power_quotient (S n) n (y n) (T n) h D hD₂
  have hgood : ∀ᶠ n in U, 0 < y n ∧ y n ∈ S n ∧ D ∣ n ∧ n ∉ S n ∧
      h * T n + 1 ≤ n + y n ∧
      ((N : ℝ) + 1) * β * y n < N * (rowResidues (S n) (y n) (T n)).card := by
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds hY), hy.mem, hclass, hP.omits, hbud',
      hstrict] with n hyn hyS hD hnS hb hs
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hyS, hD, hnS, hb, hs⟩
    rw [h0, Nat.cast_zero, zero_div] at hyn
    exact lt_irrefl 0 hyn
  have hEbound : ∀ᶠ n in U, E n ≤ N * h := by
    filter_upwards [hgood] with n hn
    obtain ⟨hy0, hyS, hD, hnS, hb, hs⟩ := hn
    obtain ⟨he0, -, -, -, -, hrank, -, -, hcard⟩ := hE n hnS hD hyS hy0 hh hb
    have h₁ := hrateQ he0 hcard hs hy0
    set k := ((rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod (E n))).card
    have hr : (h : ℝ) * k + 2 ≤ E n + h := by exact_mod_cast hrank
    have he' : (0 : ℝ) < E n := by exact_mod_cast he0
    have h₂ := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1) * E n)
    have : (E n : ℝ) ≤ N * h := by nlinarith
    exact_mod_cast this
  obtain ⟨e, -, hEc⟩ := boundedEventuallyConst U E _ hEbound
  have hfixed : ∀ᶠ n in U, 0 < y n ∧ y n ∈ S n ∧ D ∣ n ∧ n ∉ S n ∧
      h * T n + 1 ≤ n + y n ∧ E n = e := (hgood.and hEc).mono fun n hn => by
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, -⟩, h₆⟩ := hn
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  have he0 : 0 < e := by
    obtain ⟨n, hy0, hyS, hD, hnS, hb, hEn⟩ := hfixed.exists
    exact hEn ▸ (hE n hnS hD hyS hy0 hh hb).1
  have : NeZero e := ⟨he0.ne'⟩
  -- The target label and the projection are eventually constant.
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨B, hB⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e))
  obtain ⟨n₀, ⟨hy0, hyS, hDn, hnS, hbud₀, hEn⟩, hbn, hBn⟩ := (hfixed.and (hb.and hB)).exists
  obtain ⟨-, -, hD, hmiss, hgrow, hrank, hodd, heven, -⟩ := hE n₀ hnS hDn hyS hy0 hh hbud₀
  rw [hEn] at hD hmiss hgrow hrank hodd heven
  simp only [hBn, hbn] at hmiss hgrow hrank hodd heven
  have h0B : (0 : ZMod e) ∈ B := hBn ▸
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  -- The label with the most holes.
  choose! wₙ hwₙ using fun n =>
    B.exists_max_image (fun r => windowHoles (S n) (y n) e (T n) r) ⟨0, h0B⟩
  obtain ⟨w, hw⟩ := exists_eventually_eq_of_finite U wₙ
  have hwB : w ∈ B := by
    obtain ⟨n, hn⟩ := hw.exists
    exact hn ▸ (hwₙ n).1
  -- The strict rate at the fixed order gives `e β < |B|`.
  have hlow : (e : ℝ) * β < B.card := by
    obtain ⟨n, ⟨hy0, hyS, hDn, hnS, hb', hEn⟩, hBn, hs⟩ := (hfixed.and (hB.and hstrict)).exists
    obtain ⟨-, -, -, -, -, -, -, -, hcard⟩ := hE n hnS hDn hyS hy0 hh hb'
    rw [hEn] at hcard
    simp only [hBn] at hcard
    have h₁ := hrateQ he0 hcard hs hy0
    have he' : (0 : ℝ) < e := by exact_mod_cast he0
    have : (N : ℝ) * (e * β) < N * B.card := by nlinarith
    exact lt_of_mul_lt_mul_left this hN0.le
  refine ⟨e, T, b, w, B, he0, hD, hlow, hrank, hodd, heven, h0B, hwB, hmiss, hgrow, hlim _, hz,
    ?_⟩
  filter_upwards [hfixed, hb, hB, hw] with n hn hbn hBn hwn
  obtain ⟨hy0, hyS, hDn, hnS, hb', hEn⟩ := hn
  have hdvd := (hE n hnS hDn hyS hy0 hh hb').2.1
  rw [hEn] at hdvd
  refine ⟨hbn, hy0, hyS, hdvd, hBn, fun r hr => ?_⟩
  rw [← hwn]
  exact (hwₙ n).2 r hr

/-- The projected-power index on the target class used for Row 3. -/
theorem exists_powerIndex {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t β : ℝ} {h : ℕ} (hP : StandingProfile U S P a)
    (hy : IsActualPeriod U S y Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (hh : 1 ≤ h)
    (hβ : 1 ≤ h * β) (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y)
    (hviol : β * Y < windowMass P Y t) :
    ∃ (e : ℕ) (T : ℕ → ℕ) (b w : ZMod e) (B : Finset (ZMod e)), 0 < e ∧ ¬ e ∣ 60060 ∧
      (e : ℝ) * β < B.card ∧ h * B.card + 2 ≤ e + h ∧
      (Even h → e % 2 = 1 → h * B.card + 3 ≤ e + h) ∧
      (Even h → e % 2 = 0 → h * B.card + 4 ≤ e + h) ∧
      (0 : ZMod e) ∈ B ∧ w ∈ B ∧ b ∉ h • B ∧
      (∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1)) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
        (𝓝 (windowMass P Y t)) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
        (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B ∧
        ∀ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ windowHoles (S n) (y n) e (T n) w :=
  exists_powerIndexOn hP hy h60060 (by decide) hh hβ ht hbudget hviol

end Erdos361.Row3
