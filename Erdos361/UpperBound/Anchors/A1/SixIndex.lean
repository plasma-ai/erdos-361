module

public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Scaled
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The sixfold index of anchor A1

At a violation `Z(t) > a/6` of the sixfold bound, with `6 t ≤ 1 + a`, the sixfold word of
`R = R(T)` misses `n` modulo `x_n`. Kneser's theorem in the stabilizer quotient `ZMod e` of the
word, and the half-word bound on `3B` for the projection `B` of `R`, give `e ∤ 420`,
`|hB| ≥ h(|B| - 1) + 1` for `h ≤ 6` and `6|B| ≤ e + 3`, or `e + 2` at even `e`. The violation
gives `|B|/e ≥ |R|/x_n > 1/6 + η`, which bounds `e`, so along the ultrafilter the order `e`, the
projection `B`, the target label `b` and a label `w` of `B` with the most holes in the last
window are constant. -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A1

open Shared

/-- The `k`-fold sumset of one set is its `k`-th pointwise multiple. -/
theorem sumFinset_const {e : ℕ} (Q : Finset (ZMod e)) (k : ℕ) :
    sumFinset (fun _ : Fin k => Q) = k • Q := by
  induction k with
  | zero => rfl
  | succ k hk =>
    change sumFinset (fun _ : Fin k => Q) + Q = (k + 1) • Q
    rw [hk, succ_nsmul]

/-- At one target with the sixfold budget, some quotient order `e ∣ x` carries the omission of
`n`, the growth of the multiples of the projection `Q` of `R(T)`, the half-word bound and the
fiber bound `|R| e ≤ |Q| x`. -/
private theorem sixfold_quotient (S : AddSubmonoid ℕ) (n x T : ℕ) :
    ∃ e : ℕ, n ∉ S → 420 ∣ n → x ∈ S → 0 < x → 6 * T + 1 ≤ n + x →
      0 < e ∧ e ∣ x ∧ ¬ e ∣ 420 ∧
      (n : ZMod e) ∉ 6 • (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) ∧
      (∀ h ≤ 6, 1 ≤ h → h * ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card ≤
        (h • (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card + (h - 1)) ∧
      6 * ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card ≤ e + 3 ∧
      (e % 2 = 0 → 6 * ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card ≤ e + 2) ∧
      (rowResidues S x T).card * e ≤
        ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card * x := by
  classical
  by_cases hyp : n ∉ S ∧ 420 ∣ n ∧ x ∈ S ∧ 0 < x ∧ 6 * T + 1 ≤ n + x
  swap
  · exact ⟨0, fun h₁ h₂ h₃ h₄ h₅ => absurd ⟨h₁, h₂, h₃, h₄, h₅⟩ hyp⟩
  obtain ⟨hn, hclass, hx, hx₀, hbudget⟩ := hyp
  have : NeZero x := ⟨hx₀.ne'⟩
  set R := rowResidues S x T
  have hR : (0 : ZMod x) ∈ R := zero_mem_rowResidues S x T
  have hmiss : (n : ZMod x) ∉ sumFinset (fun _ : Fin 6 => R) := by
    apply wordOmission S n x 6 (fun _ => T) hn hx hx₀
    simpa [Finset.sum_const, mul_comm] using hbudget
  obtain ⟨e, he, he₀, hpre, -, hpartial, -, hcard⟩ :=
    kneserZModQuotient x 6 (fun _ => R) (by decide) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  set Q := R.image (ZMod.cast : ZMod x → ZMod e)
  have hzero : (0 : ZMod e) ∈ Q := Finset.mem_image.mpr ⟨0, hR, ZMod.cast_zero⟩
  have hQmiss : (n : ZMod e) ∉ 6 • Q := by
    have h := mt (hpre (n : ZMod x)).mpr hmiss
    rwa [ZMod.cast_natCast he n, sumFinset_const] at h
  have hD : ¬ e ∣ 420 := by
    intro hd
    apply hQmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)]
    simpa using Finset.nsmul_mem_nsmul (n := 6) hzero
  have hgrow (h : ℕ) (hh : h ≤ 6) (h₁ : 1 ≤ h) : h * Q.card ≤ (h • Q).card + (h - 1) := by
    have := (hpartial h hh h₁).2
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sumFinset_const] using this
  have hhalf := halfWordZMod e n (3 • Q) (by rwa [← add_nsmul])
  have h3 := hgrow 3 (by norm_num) (by norm_num)
  have hnEven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hclass)
  refine ⟨e, fun _ _ _ _ _ => ⟨he₀, he, hD, hQmiss, hgrow, ?_, fun he2 => ?_, hcard 0⟩⟩
  · change 6 * Q.card ≤ e + 3
    rcases Nat.even_or_odd e with he' | he'
    · have := hhalf.2 he' hnEven
      omega
    · have := hhalf.1 he'
      omega
  · change 6 * Q.card ≤ e + 2
    have := hhalf.2 (Nat.even_iff.mpr he2) hnEven
    omega

/-- **The sixfold index.** Let the window mass at `t` exceed `a/6`, with `6 t ≤ 1 + a`, on
multiples of `420`. Inward trimming at six equal slots and the sixfold quotient fix, along the
ultrafilter, an order `e ∤ 420`, the projection `B` of `R(T)` with `e < 6|B| ≤ e + 3`, or
`e + 2` at even `e`, the label `b ∉ 6B` of the targets, and a label `w ∈ B` with the most holes
in the last window. -/
theorem exists_sixfoldIndex {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x : ℕ → ℕ} {a t : ℝ} (hP : StandingProfile U S P a) (hx : IsActualPeriod U S x a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ht : 0 ≤ t) (hbudget : 6 * t ≤ 1 + a)
    (hviol : a / 6 < windowMass P a t) :
    ∃ (e : ℕ) (T : ℕ → ℕ) (b w : ZMod e) (B : Finset (ZMod e)), 0 < e ∧ ¬ e ∣ 420 ∧
      e < 6 * B.card ∧ 6 * B.card ≤ e + 3 ∧ (e % 2 = 0 → 6 * B.card ≤ e + 2) ∧
      (0 : ZMod e) ∈ B ∧ w ∈ B ∧ b ∉ 6 • B ∧
      (∀ h ≤ 6, 1 ≤ h → h * B.card ≤ (h • B).card + (h - 1)) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U
        (𝓝 (windowMass P a t)) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B ∧
        ∀ r ∈ B, windowHoles (S n) (x n) e (T n) r ≤ windowHoles (S n) (x n) e (T n) w := by
  classical
  have hl := hP.le_atTop
  have ha := hx.pos
  set z := windowMass P a t
  -- A rate `(N + 1)/(6 N)` strictly between `1/6` and `z/a`.
  obtain ⟨N, hN⟩ := exists_nat_gt (a / (6 * z - a))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg ha.le (by linarith)) hN
  have hrate : ((N : ℝ) + 1) * a < 6 * N * z := by
    rw [div_lt_iff₀ (by linarith)] at hN
    linarith
  -- Six equal slots at `t`.
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  obtain ⟨W, -, hlim, hbud, horder, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 6
    (fun _ => t) hP.toIsProfile hx hone (by linarith) (fun _ => ht)
    (by simpa [Finset.sum_const, mul_comm] using hbudget)
  set T := W 0
  have hsame (i : Fin 6) (n : ℕ) : W i n = T n :=
    le_antisymm (horder i 0 le_rfl n) (horder 0 i le_rfl n)
  have hbud' : ∀ᶠ n in U, 6 * T n + 1 ≤ n + x n := by
    filter_upwards [hbud] with n hb
    simpa only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      using hb
  have hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z) :=
    hmass 0
  have hstrict : ∀ᶠ n in U, (N + 1) * x n < 6 * N * (rowResidues (S n) (x n) (T n)).card := by
    have hdiff := (hz.const_mul (6 * N : ℝ)).sub (hx.tendsto.const_mul ((N : ℝ) + 1))
    filter_upwards [hdiff.eventually (lt_mem_nhds (sub_pos.mpr hrate)),
      hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h : ((N : ℝ) + 1) * ((x n : ℝ) / n) <
        6 * N * (((rowResidues (S n) (x n) (T n)).card : ℝ) / n) := sub_pos.mp hn
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at h
    exact_mod_cast h
  -- The quotient at each target, with order below `3 N`.
  choose E hE using fun n => sixfold_quotient (S n) n (x n) (T n)
  have hgood : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ 420 ∣ n ∧ n ∉ S n ∧
      6 * T n + 1 ≤ n + x n ∧ (N + 1) * x n < 6 * N * (rowResidues (S n) (x n) (T n)).card := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha), hx.mem, h420, hP.omits, hbud',
      hstrict] with n hxn hxS h4 hnS hb hs
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hxS, h4, hnS, hb, hs⟩
    rw [h0, Nat.cast_zero, zero_div] at hxn
    exact lt_irrefl 0 hxn
  have hEbound : ∀ᶠ n in U, E n ≤ 3 * N := by
    filter_upwards [hgood] with n hn
    obtain ⟨hx0, hxS, h4, hnS, hb, hs⟩ := hn
    obtain ⟨he0, -, -, -, -, hodd, -, hcard⟩ := hE n hnS h4 hxS hx0 hb
    set k := ((rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod (E n))).card
    have h₁ := Nat.mul_lt_mul_of_pos_right hs he0
    have h₂ : (N + 1) * E n * x n < 6 * N * k * x n := by
      calc (N + 1) * E n * x n = (N + 1) * x n * E n := by ring
        _ < 6 * N * (rowResidues (S n) (x n) (T n)).card * E n := h₁
        _ = 6 * N * ((rowResidues (S n) (x n) (T n)).card * E n) := by ring
        _ ≤ 6 * N * (k * x n) := Nat.mul_le_mul_left _ hcard
        _ = 6 * N * k * x n := by ring
    have h₃ := Nat.lt_of_mul_lt_mul_right h₂
    have h₄ := Nat.mul_le_mul_left N hodd
    nlinarith
  obtain ⟨e, -, hEc⟩ := boundedEventuallyConst U E _ hEbound
  have hfixed : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ 420 ∣ n ∧ n ∉ S n ∧
      6 * T n + 1 ≤ n + x n ∧ E n = e := (hgood.and hEc).mono fun n hn => by
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, -⟩, h₆⟩ := hn
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  have he0 : 0 < e := by
    obtain ⟨n, hx0, hxS, h4, hnS, hb, hEn⟩ := hfixed.exists
    exact hEn ▸ (hE n hnS h4 hxS hx0 hb).1
  have : NeZero e := ⟨he0.ne'⟩
  -- The target label and the projection are eventually constant.
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨B, hB⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨n₀, ⟨hx0, hxS, h4, hnS, hbud₀, hEn⟩, hbn, hBn⟩ := (hfixed.and (hb.and hB)).exists
  obtain ⟨-, -, hD, hmiss, hgrow, hodd, heven, -⟩ := hE n₀ hnS h4 hxS hx0 hbud₀
  rw [hEn] at hD hmiss hgrow hodd heven
  simp only [hBn, hbn] at hmiss hgrow hodd heven
  have h0B : (0 : ZMod e) ∈ B := hBn ▸
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  -- The label with the most holes.
  choose! wₙ hwₙ using fun n =>
    B.exists_max_image (fun r => windowHoles (S n) (x n) e (T n) r) ⟨0, h0B⟩
  obtain ⟨w, hw⟩ := exists_eventually_eq_of_finite U wₙ
  have hwB : w ∈ B := by
    obtain ⟨n, hn⟩ := hw.exists
    exact hn ▸ (hwₙ n).1
  -- The strict rate at the fixed order gives `e < 6 |B|`.
  have hlow : e < 6 * B.card := by
    obtain ⟨n, ⟨hx0, hxS, h4, hnS, hb', hEn⟩, hBn, hs⟩ := (hfixed.and (hB.and hstrict)).exists
    obtain ⟨-, -, -, -, -, -, -, hcard⟩ := hE n hnS h4 hxS hx0 hb'
    rw [hEn] at hcard
    simp only [hBn] at hcard
    have h₁ := Nat.mul_lt_mul_of_pos_right hs he0
    have h₂ : (N + 1) * e * x n < 6 * N * B.card * x n := by
      calc (N + 1) * e * x n = (N + 1) * x n * e := by ring
        _ < 6 * N * (rowResidues (S n) (x n) (T n)).card * e := h₁
        _ = 6 * N * ((rowResidues (S n) (x n) (T n)).card * e) := by ring
        _ ≤ 6 * N * (B.card * x n) := Nat.mul_le_mul_left _ hcard
        _ = 6 * N * B.card * x n := by ring
    have h₃ := Nat.lt_of_mul_lt_mul_right h₂
    nlinarith
  refine ⟨e, T, b, w, B, he0, hD, hlow, hodd, heven, h0B, hwB, hmiss, hgrow, hlim 0, hz, ?_⟩
  filter_upwards [hfixed, hb, hB, hw] with n hn hbn hBn hwn
  obtain ⟨hx0, hxS, h4, hnS, hb', hEn⟩ := hn
  have hdvd := (hE n hnS h4 hxS hx0 hb').2.1
  rw [hEn] at hdvd
  refine ⟨hbn, hx0, hxS, hdvd, hBn, fun r hr => ?_⟩
  rw [← hwn]
  exact (hwₙ n).2 r hr

end Erdos361.A1
