module

public import Erdos361.UpperBound.Outer.Rows
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row3.Doubled
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Row 3: the ninefold test

On `24/385 ≤ a ≤ 108/1705` the projected mass `z₃ = Z(t₃)` at `t₃ = c - 3a`, `c = 67/220`, is at
most `a/9` on multiples of `60060`. Then the doubled pair gives `P(c) ≤ μ`, since
`z₁ ≤ a/4`, `z₀ + z₂ ≤ a/2` and the prefix through `t₄ < a` is empty.

The word `9R(t₃)` misses the target, so a violation has a stabilizer quotient of order
`e ∤ 60060` with `9|B| ≤ e + 7` for the projection `B ∋ 0` of `R(t₃)` (`exists_ninefoldIndex`).
The members of `S` through `T = t₃ n` are zero and the members of `[x, T]`. In the window
`(T - y, T]` of length `y = e ⌊(T - x)/e⌋` the labels of `B` have `D` holes with
`e D ≤ |B| (T - x) - e |R(T)| + O(1)`, so `s = lim e D / n ≤ |B| W - e z₃ < σ = |B| W - e a/9`
for `W = c - 4a` (`card_add_holes_le`). Thus `σ > 0` leaves five pairs `(e, |B|)`. In each, `g`
pairs of window labels and `h - 2g` single labels fill every label of `hB` from `h(a + σ) < 1`
(`fiber_tail`), and the Kneser rank bound in every quotient of `ZMod e` puts the target in `hB`
(`late_ninefold`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row3

open Shared A1

/-- At one target with the ninefold budget, some quotient order `e ∣ x` carries the omission
of `n`, the rank bound `9|Q| ≤ e + 7` for the projection `Q` of `R(T)`, and the fiber bound
`|R| e ≤ |Q| x`. -/
private theorem ninefold_quotient (S : AddSubmonoid ℕ) (n x T : ℕ) :
    ∃ e : ℕ, n ∉ S → 60060 ∣ n → x ∈ S → 0 < x → 9 * T + 1 ≤ n + x →
      0 < e ∧ e ∣ x ∧ ¬ e ∣ 60060 ∧
      (n : ZMod e) ∉ 9 • (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) ∧
      9 * ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card ≤ e + 7 ∧
      (rowResidues S x T).card * e ≤
        ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card * x := by
  classical
  by_cases hyp : n ∉ S ∧ 60060 ∣ n ∧ x ∈ S ∧ 0 < x ∧ 9 * T + 1 ≤ n + x
  swap
  · exact ⟨0, fun h₁ h₂ h₃ h₄ h₅ => absurd ⟨h₁, h₂, h₃, h₄, h₅⟩ hyp⟩
  obtain ⟨hn, hclass, hx, hx₀, hbudget⟩ := hyp
  have : NeZero x := ⟨hx₀.ne'⟩
  set R := rowResidues S x T
  have hR : (0 : ZMod x) ∈ R := zero_mem_rowResidues S x T
  have hmiss : (n : ZMod x) ∉ sumFinset (fun _ : Fin 9 => R) := by
    apply wordOmission S n x 9 (fun _ => T) hn hx hx₀
    simpa [Finset.sum_const, mul_comm] using hbudget
  obtain ⟨e, he, he₀, hpre, -, -, hrank, hcard⟩ :=
    kneserZModQuotient x 9 (fun _ => R) (by decide) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  set Q := R.image (ZMod.cast : ZMod x → ZMod e)
  have hzero : (0 : ZMod e) ∈ Q := Finset.mem_image.mpr ⟨0, hR, ZMod.cast_zero⟩
  have hQmiss : (n : ZMod e) ∉ 9 • Q := by
    have h := mt (hpre (n : ZMod x)).mpr hmiss
    rwa [ZMod.cast_natCast he n, sumFinset_const] at h
  have hD : ¬ e ∣ 60060 := by
    intro hd
    apply hQmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)]
    simpa using Finset.nsmul_mem_nsmul (n := 9) hzero
  have h9 : 9 * Q.card + 2 ≤ e + 9 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      hrank (n : ZMod x) hmiss
  exact ⟨e, fun _ _ _ _ _ =>
    ⟨he₀, he, hD, hQmiss, by change 9 * Q.card ≤ e + 7; omega, hcard 0⟩⟩

/-- **The ninefold index**. Let the window mass at `t` exceed `a/9`, with
`9 t ≤ 1 + a`, on multiples of `60060`. Inward trimming at nine equal slots and the ninefold
quotient fix, along the ultrafilter, an order `e ∤ 60060`, the projection `B ∋ 0` of `R(T)` with
`9|B| ≤ e + 7` and the label `b ∉ 9B` of the targets. -/
theorem exists_ninefoldIndex {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x : ℕ → ℕ} {a t : ℝ} (hP : StandingProfile U S P a) (hx : IsActualPeriod U S x a)
    (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ht : 0 ≤ t) (hbudget : 9 * t ≤ 1 + a)
    (hviol : a / 9 < windowMass P a t) :
    ∃ (e : ℕ) (T : ℕ → ℕ) (b : ZMod e) (B : Finset (ZMod e)), 0 < e ∧ ¬ e ∣ 60060 ∧
      9 * B.card ≤ e + 7 ∧ (0 : ZMod e) ∈ B ∧ b ∉ 9 • B ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U
        (𝓝 (windowMass P a t)) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B := by
  classical
  have hl := hP.le_atTop
  have ha := hx.pos
  set z := windowMass P a t
  -- A rate `(N + 1)/(9 N)` strictly between `1/9` and `z/a`.
  obtain ⟨N, hN⟩ := exists_nat_gt (a / (9 * z - a))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg ha.le (by linarith)) hN
  have hrate : ((N : ℝ) + 1) * a < 9 * N * z := by
    rw [div_lt_iff₀ (by linarith)] at hN
    linarith
  -- Nine equal slots at `t`.
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  obtain ⟨W, -, hlim, hbud, horder, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 9
    (fun _ => t) hP.toIsProfile hx hone (by linarith) (fun _ => ht)
    (by simpa [Finset.sum_const, mul_comm] using hbudget)
  set T := W 0
  have hsame (i : Fin 9) (n : ℕ) : W i n = T n :=
    le_antisymm (horder i 0 le_rfl n) (horder 0 i le_rfl n)
  have hbud' : ∀ᶠ n in U, 9 * T n + 1 ≤ n + x n := by
    filter_upwards [hbud] with n hb
    simpa only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      using hb
  have hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z) :=
    hmass 0
  have hstrict : ∀ᶠ n in U, (N + 1) * x n < 9 * N * (rowResidues (S n) (x n) (T n)).card := by
    have hdiff := (hz.const_mul (9 * N : ℝ)).sub (hx.tendsto.const_mul ((N : ℝ) + 1))
    filter_upwards [hdiff.eventually (lt_mem_nhds (sub_pos.mpr hrate)),
      hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h : ((N : ℝ) + 1) * ((x n : ℝ) / n) <
        9 * N * (((rowResidues (S n) (x n) (T n)).card : ℝ) / n) := sub_pos.mp hn
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at h
    exact_mod_cast h
  -- The quotient at each target, with order at most `7 N`.
  choose E hE using fun n => ninefold_quotient (S n) n (x n) (T n)
  have hgood : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ 60060 ∣ n ∧ n ∉ S n ∧
      9 * T n + 1 ≤ n + x n ∧
      (N + 1) * x n < 9 * N * (rowResidues (S n) (x n) (T n)).card := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha), hx.mem, h60060, hP.omits, hbud',
      hstrict] with n hxn hxS h6 hnS hb hs
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hxS, h6, hnS, hb, hs⟩
    rw [h0, Nat.cast_zero, zero_div] at hxn
    exact lt_irrefl 0 hxn
  have hEbound : ∀ᶠ n in U, E n ≤ 7 * N := by
    filter_upwards [hgood] with n hn
    obtain ⟨hx0, hxS, h6, hnS, hb, hs⟩ := hn
    obtain ⟨he0, -, -, -, hnine, hcard⟩ := hE n hnS h6 hxS hx0 hb
    set k := ((rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod (E n))).card
    have h₁ := Nat.mul_lt_mul_of_pos_right hs he0
    have h₂ : (N + 1) * E n * x n < 9 * N * k * x n := by
      calc (N + 1) * E n * x n = (N + 1) * x n * E n := by ring
        _ < 9 * N * (rowResidues (S n) (x n) (T n)).card * E n := h₁
        _ = 9 * N * ((rowResidues (S n) (x n) (T n)).card * E n) := by ring
        _ ≤ 9 * N * (k * x n) := Nat.mul_le_mul_left _ hcard
        _ = 9 * N * k * x n := by ring
    have h₃ := Nat.lt_of_mul_lt_mul_right h₂
    have h₄ := Nat.mul_le_mul_left N hnine
    nlinarith
  obtain ⟨e, -, hEc⟩ := boundedEventuallyConst U E _ hEbound
  have hfixed : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ 60060 ∣ n ∧ n ∉ S n ∧
      9 * T n + 1 ≤ n + x n ∧ E n = e := (hgood.and hEc).mono fun n hn => by
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, -⟩, h₆⟩ := hn
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  have he0 : 0 < e := by
    obtain ⟨n, hx0, hxS, h6, hnS, hb, hEn⟩ := hfixed.exists
    exact hEn ▸ (hE n hnS h6 hxS hx0 hb).1
  have : NeZero e := ⟨he0.ne'⟩
  -- The target label and the projection are eventually constant.
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨B, hB⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨n₀, ⟨hx0, hxS, h6, hnS, hbud₀, hEn⟩, hbn, hBn⟩ := (hfixed.and (hb.and hB)).exists
  obtain ⟨-, -, hD, hmiss, hnine, -⟩ := hE n₀ hnS h6 hxS hx0 hbud₀
  rw [hEn] at hD hmiss hnine
  simp only [hBn, hbn] at hmiss hnine
  have h0B : (0 : ZMod e) ∈ B := hBn ▸
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  refine ⟨e, T, b, B, he0, hD, hnine, h0B, hmiss, hlim 0, hz, ?_⟩
  filter_upwards [hfixed, hb, hB] with n hn hbn hBn
  obtain ⟨hx0, hxS, h6, hnS, hb', hEn⟩ := hn
  have hdvd := (hE n hnS h6 hxS hx0 hb').2.1
  rw [hEn] at hdvd
  exact ⟨hbn, hx0, hxS, hdvd, hBn⟩

/-- **The physical count**. If no member of `S` lies in `(0, x)`, then the
residues of `R(T)` and the holes of the labels of `B` in the window `(T - y, T]` of length
`y = e ⌊(T - x)/e⌋` number at most `|B| ⌊(T - x)/e⌋ + e + 1`: the members through `T` are zero, at
most `e` members of `[x, T - y]`, and the members of the window, whose labels lie in `B`. -/
theorem card_add_holes_le {S : AddSubmonoid ℕ} {x e T : ℕ} {B : Finset (ZMod e)} (he : 0 < e)
    (hex : e ∣ x) (hmin : ∀ z ∈ S, 0 < z → x ≤ z)
    (hB : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) = B) :
    (rowResidues S x T).card + ∑ r ∈ B, windowHoles S (e * ((T - x) / e)) e T r ≤
      B.card * ((T - x) / e) + e + 1 := by
  classical
  set φ := (T - x) / e
  set y := e * φ
  have hyφ : y / e = φ := Nat.mul_div_cancel_left φ he
  -- Each fiber and its holes fill the `φ` places of its label.
  have hfill (r : ZMod e) : (windowFiber S y e T r).card + windowHoles S y e T r = φ := by
    have h : (windowFiber S y e T r).card ≤ y / e :=
      card_windowFiber_le_div he (dvd_mul_right e φ) T r
    unfold windowHoles
    rw [hyφ] at h ⊢
    omega
  have hsum : ∑ r ∈ B, (windowFiber S y e T r).card + ∑ r ∈ B, windowHoles S y e T r =
      B.card * φ := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun r _ => hfill r, Finset.sum_const,
      smul_eq_mul]
  -- The members of the window are the fibers of the labels of `B`.
  have hW : ((lastWindow y T).filter (· ∈ S)).card = ∑ r ∈ B, (windowFiber S y e T r).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ => (z : ZMod e)) (t := B) ?_]
    · refine Finset.sum_congr rfl fun r _ => ?_
      unfold windowFiber
      congr 1
      ext z
      simp only [Finset.mem_filter]
      tauto
    · intro z hz
      obtain ⟨hzW, hzS⟩ := Finset.mem_filter.mp hz
      rw [← hB]
      refine Finset.mem_image.mpr ⟨(z : ZMod x), ?_, ZMod.cast_natCast hex z⟩
      unfold rowResidues
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_lastWindow.mp hzW).1), hzS⟩, rfl⟩
  -- The members through `T` are zero, members of `[x, T - y]`, and the window.
  have hsplit : (T - x) % e + y = T - x := Nat.mod_add_div (T - x) e
  have hmod := Nat.mod_lt (T - x) he
  have hsub : (Finset.range (T + 1)).filter (· ∈ S) ⊆
      {0} ∪ Finset.Icc x (T - y) ∪ (lastWindow y T).filter (· ∈ S) := by
    intro z hz
    obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
    have hzT' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hzT)
    rcases Nat.eq_zero_or_pos z with rfl | hz0
    · simp
    have hxz := hmin z hzS hz0
    by_cases hw : T < z + y
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_lastWindow.mpr ⟨hzT', hw⟩, hzS⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hxz, by omega⟩))
  have hIcc : (Finset.Icc x (T - y)).card ≤ e := by
    rw [Nat.card_Icc]
    omega
  have hR : (rowResidues S x T).card ≤ ((Finset.range (T + 1)).filter (· ∈ S)).card := by
    unfold rowResidues
    exact Finset.card_image_le
  have hM := Finset.card_le_card hsub
  have hU := Finset.card_union_le ({0} ∪ Finset.Icc x (T - y)) ((lastWindow y T).filter (· ∈ S))
  have hU' := Finset.card_union_le ({0} : Finset ℕ) (Finset.Icc x (T - y))
  rw [Finset.card_singleton] at hU'
  omega

/-- **Tails of window fibers**. Let the labels of `B` have eventually at
most `D` holes in a window `(T - y, T]` of length `y`, with `T/n → a + W`, `y/n → W` and
`e D / n → σ`. If `a < 2g(W - 2σ)`, then `g` pairs of window labels and `q` single window labels
fill every label of `(2g + q)B` from each `H₀ > (2g + q)(a + σ)`. -/
theorem fiber_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x T y D : ℕ → ℕ} {a W σ : ℝ}
    {e : ℕ} {B : Finset (ZMod e)} (he : 0 < e) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (a + W)))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 W))
    (hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 σ))
    (hfix : ∀ᶠ n : ℕ in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧ e ∣ y n ∧
      ∑ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ D n)
    {g q : ℕ} (hg : a < 2 * g * (W - 2 * σ)) {H₀ : ℝ}
    (hH : (2 * g + q : ℕ) * (a + σ) < H₀) :
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ (2 * g + q) • B → H₀ * n ≤ z → z ∈ S n := by
  -- Eventually the `g` pairs, each with at most `2D` holes, cover a period.
  have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have hf : Tendsto (fun n => ((x n : ℝ) + 4 * g * (e * D n) + 2 * g * e) / n) U
      (𝓝 (a + 4 * g * σ)) := by
    have := (hx.add (hD.const_mul (4 * g : ℝ))).add (he0.const_mul (2 * g : ℝ))
    rw [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    ring
  have hcov := eventually_lt_of_tendsto hl hf (hy.const_mul (2 * g : ℝ) |>.congr
      fun n => (mul_div_assoc _ _ _).symm) (by linarith)
  have hstart := tendsto_runStart hl hT hy hD (2 * g + q : ℕ) (2 * g + q : ℕ) (2 * g + q : ℕ)
  refine tail_of_runs (x := x) he
    (V := fun n => (g : ℤ) * (2 * ((T n : ℤ) - y n) + e * (2 * D n + 2)) +
      q * ((T n : ℤ) - y n + e * (D n + 1)))
    (L := fun n => g * (2 * (y n / e - 2 * D n - 1)) + q * 0) ?_ (hstart.congr fun n => ?_)
    (by rw [add_sub_cancel_right, ← mul_add]; exact hH) hl
  · filter_upwards [hfix, hcov] with n hn hc
    obtain ⟨hx0, hxS, hdvd, hydvd, hDn⟩ := hn
    obtain ⟨φ, hφ⟩ : ∃ φ, y n = e * φ := ⟨y n / e, (Nat.mul_div_cancel' hydvd).symm⟩
    obtain ⟨ψ, hψ⟩ : ∃ ψ, x n = e * ψ := ⟨x n / e, (Nat.mul_div_cancel' hdvd).symm⟩
    have hφe : y n / e = φ := by rw [hφ, Nat.mul_div_cancel_left _ he]
    have hψe : x n / e = ψ := by rw [hψ, Nat.mul_div_cancel_left _ he]
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hc' : (e : ℝ) * (ψ + 4 * g * D n + 2 * g) < e * (2 * g * φ) := by
      rw [hφ, hψ] at hc
      push_cast at hc
      linarith
    have hc'' : ψ + 4 * g * D n + 2 * g < 2 * g * φ := by
      exact_mod_cast lt_of_mul_lt_mul_left hc' he'.le
    have hg1 : 1 ≤ g := by
      by_contra! h0
      simp only [Nat.lt_one_iff.mp h0] at hc''
      omega
    have h2D : 2 * D n + 1 ≤ φ := by nlinarith
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h2D
    refine ⟨hx0, hxS, hdvd, ?_, fun ℓ hℓ => ?_⟩
    · rw [hψe, hφe, show φ - 2 * D n - 1 = u by omega]
      subst hu
      nlinarith
    · rw [add_nsmul, two_mul_nsmul] at hℓ
      have hpair : ∀ ℓ ∈ B + B, LabelRun (S n) e ℓ
          (2 * ((T n : ℤ) - y n) + e * (2 * D n + 2)) (2 * (y n / e - 2 * D n - 1)) := by
        intro ℓ hℓ
        obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp hℓ
        exact_mod_cast labelRun_pair (D := 2 * D n) he hydvd (by omega)
          (by have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα (f := fun r =>
                windowHoles (S n) (y n) e (T n) r)
              have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hβ (f := fun r =>
                windowHoles (S n) (y n) e (T n) r)
              omega)
      have hsingle : ∀ r ∈ B, LabelRun (S n) e r ((T n : ℤ) - y n + e * (D n + 1)) 0 :=
        fun r hr => labelRun_single he hydvd (by omega)
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr).trans hDn)
      exact labelRun_add_mem (labelRun_nsmul_mem hpair g) (labelRun_nsmul_mem hsingle q) ℓ hℓ
  · push_cast
    ring

/-- The orders and label counts with `9|B| ≤ e + 7` and `|B| W > e a/9` at `a = 24/385`. -/
theorem ninefold_orders {e j : ℕ} (he : ¬e ∣ 60060) (hj : 9 * j ≤ e + 7)
    (hej : 352 * e < 2805 * j) :
    (e = 23 ∧ j = 3) ∨ (e = 29 ∧ j = 4) ∨ (e = 31 ∧ j = 4) ∨ (e = 38 ∧ j = 5) ∨
      (e = 47 ∧ j = 6) := by
  have he55 : e < 55 := by omega
  interval_cases e <;> omega

/-- Negative fixture for `ninefold_orders`: the pair `(47, 6)` is admissible. -/
theorem ninefold_orders_sharp : ¬47 ∣ 60060 ∧ 9 * 6 ≤ 47 + 7 ∧ 352 * 47 < 2805 * 6 := by
  decide +kernel

/-- Negative fixture for the Kneser rank checks of `late_ninefold`: one arity fewer fails in each
of the five cases. -/
theorem ninefold_rank_sharp :
    decide (∀ d < 23 + 1, d ∣ 23 → ¬d ∣ 60060 → ∀ k < d + 1, 3 * d ≤ k * 23 →
      d + 10 < 10 * k + 2) = false ∧
    decide (∀ d < 29 + 1, d ∣ 29 → ¬d ∣ 60060 → ∀ k < d + 1, 4 * d ≤ k * 29 →
      d + 9 < 9 * k + 2) = false ∧
    decide (∀ d < 31 + 1, d ∣ 31 → ¬d ∣ 60060 → ∀ k < d + 1, 4 * d ≤ k * 31 →
      d + 9 < 9 * k + 2) = false ∧
    decide (∀ d < 38 + 1, d ∣ 38 → ¬d ∣ 60060 → ∀ k < d + 1, 5 * d ≤ k * 38 →
      d + 9 < 9 * k + 2) = false ∧
    decide (∀ d < 47 + 1, d ∣ 47 → ¬d ∣ 60060 → ∀ k < d + 1, 6 * d ≤ k * 47 →
      d + 9 < 9 * k + 2) = false := by
  decide +kernel

/-- **The ninefold test**. On `24/385 ≤ a ≤ 108/1705` the projected
mass through `t₃ = c - 3a` is at most `a/9`. -/
theorem late_ninefold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 24 / 385 ≤ a)
    (ha' : a ≤ 108 / 1705) : windowMass P a (67 / 220 - 3 * a) ≤ a / 9 := by
  by_contra! hviol
  have hl := hP.le_atTop
  have ha0 : 0 < a := by linarith
  obtain ⟨e, T, b, B, he, he60060, h9B, h0B, hbB, hT, hz, hfix⟩ :=
    exists_ninefoldIndex hP (leastPositive_actualPeriod hP ha0) h60060 (by linarith)
      (by linarith) hviol
  set z := windowMass P a (67 / 220 - 3 * a)
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  -- The window `(T - y, T]` of length `y = e ⌊(T - x)/e⌋`, with `y / n → W = c - 4a`.
  obtain ⟨y, hydef⟩ : ∃ y : ℕ → ℕ, ∀ n, y n = e * ((T n - leastPositive (S n)) / e) :=
    ⟨_, fun _ => rfl⟩
  have hxT : ∀ᶠ n : ℕ in U, leastPositive (S n) < T n := by
    filter_upwards [eventually_lt_of_tendsto (f := fun n => (leastPositive (S n) : ℝ))
      (g := fun n => (T n : ℝ)) hl hP.scale hT (by linarith)] with n hn
    exact_mod_cast hn
  have hmod : Tendsto (fun n => (((T n - leastPositive (S n)) % e : ℕ) : ℝ) / n) U (𝓝 0) :=
    tendsto_div_of_abs_sub_le (K := e) hl (Eventually.of_forall fun n => by
      rw [zero_mul, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.mod_lt _ he).le)
  have hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 (67 / 220 - 4 * a)) := by
    have h := (hT.sub hP.scale).sub hmod
    rw [sub_zero, show 67 / 220 - 3 * a - a = 67 / 220 - 4 * a by ring] at h
    refine h.congr' ?_
    filter_upwards [hxT] with n hn
    have hsplit : (T n - leastPositive (S n)) % e + y n = T n - leastPositive (S n) := by
      rw [hydef n]
      exact Nat.mod_add_div _ _
    have hsplit' : (((T n - leastPositive (S n)) % e : ℕ) : ℝ) + y n =
        T n - leastPositive (S n) := by
      rw [← Nat.cast_sub hn.le]
      exact_mod_cast hsplit
    rw [div_sub_div_same, div_sub_div_same]
    congr 1
    linarith
  -- The holes of `B` in the window: `e D < σ n` with `σ = |B| W - e a/9`.
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = B.card * (67 / 220 - 4 * a) - e * a / 9 := ⟨_, rfl⟩
  have hgap : B.card * (67 / 220 - 4 * a) - e * z < σ := by
    have := mul_lt_mul_of_pos_left hviol hepos
    rw [hσ]
    linarith
  have hcount : ∀ᶠ n : ℕ in U, (rowResidues (S n) (leastPositive (S n)) (T n)).card +
      ∑ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤
        B.card * ((T n - leastPositive (S n)) / e) + e + 1 := by
    filter_upwards [hfix] with n hn
    obtain ⟨-, -, -, hdvd, hBn⟩ := hn
    have h := card_add_holes_le he hdvd (fun z hz hz0 => Nat.sInf_le ⟨hz0, hz⟩) hBn
    rwa [← hydef n] at h
  have hbound : ∀ᶠ n : ℕ in U,
      (e : ℝ) * ((∑ r ∈ B, windowHoles (S n) (y n) e (T n) r : ℕ) : ℝ) < σ * n := by
    have hf : Tendsto (fun n => ((B.card : ℝ) * y n + e * (e + 1) -
        e * (rowResidues (S n) (leastPositive (S n)) (T n)).card) / n) U
        (𝓝 (B.card * (67 / 220 - 4 * a) - e * z)) := by
      have := ((hy.const_mul (B.card : ℝ)).add (he0.const_mul ((e : ℝ) + 1))).sub
        (hz.const_mul (e : ℝ))
      rw [mul_zero, add_zero] at this
      refine this.congr fun n => ?_
      ring
    have hg : Tendsto (fun n : ℕ => σ * n / n) U (𝓝 σ) :=
      tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
    filter_upwards [hcount, eventually_lt_of_tendsto hl hf hg hgap] with n hc hlt
    have hc' : ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) +
        ((∑ r ∈ B, windowHoles (S n) (y n) e (T n) r : ℕ) : ℝ) ≤
          B.card * ((T n - leastPositive (S n)) / e : ℕ) + e + 1 := by
      exact_mod_cast hc
    have hy' : (y n : ℝ) = e * ((T n - leastPositive (S n)) / e : ℕ) := by
      rw [hydef n]
      push_cast
      ring
    rw [hy'] at hlt
    have := mul_le_mul_of_nonneg_left hc' hepos.le
    linarith
  have hσ0 : 0 < σ := by
    obtain ⟨n, hn, hn0⟩ := (hbound.and (hl (eventually_gt_atTop 0))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h0 : (0 : ℝ) ≤ e * ((∑ r ∈ B, windowHoles (S n) (y n) e (T n) r : ℕ) : ℝ) := by
      positivity
    nlinarith
  -- The hole bound `D = ⌊σ n / e⌋`.
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℕ, ∀ n, D n = ⌊σ * n / e⌋₊ := ⟨_, fun _ => rfl⟩
  have hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 σ) :=
    tendsto_div_of_abs_sub_le (K := e) hl (Eventually.of_forall fun n => by
      rw [hDdef n]
      have h0 : 0 ≤ σ * n / e := div_nonneg (mul_nonneg hσ0.le (Nat.cast_nonneg _)) hepos.le
      have h1 := mul_le_mul_of_nonneg_left (Nat.floor_le h0) hepos.le
      have h2 := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (σ * n / e)) hepos
      have h3 : (e : ℝ) * (σ * n / e) = σ * n := by field_simp
      rw [abs_le]
      constructor <;> nlinarith)
  have hfix' : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧
      e ∣ leastPositive (S n) ∧ e ∣ y n ∧ ∑ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ D n := by
    filter_upwards [hfix, hbound] with n hn hbn
    obtain ⟨-, hx0, hxS, hdvd, -⟩ := hn
    refine ⟨hx0, hxS, hdvd, ⟨_, hydef n⟩, ?_⟩
    rw [hDdef n]
    apply Nat.le_floor
    rw [le_div_iff₀ hepos]
    linarith
  -- With `g` pairs and `h - 2g` singles, `hB` is filled from `h(a + σ) < 1`, and the Kneser
  -- rank bound puts the target in `hB`.
  have key : ∀ g h : ℕ, 1 ≤ h → 2 * g ≤ h → a < 2 * g * ((67 / 220 - 4 * a) - 2 * σ) →
      h * (a + σ) < 1 → (∀ d < e + 1, d ∣ e → ¬d ∣ 60060 → ∀ k < d + 1,
        B.card * d ≤ k * e → d + h < h * k + 2) → False := by
    intro g h h1 hgh hg hh hK
    have : NeZero e := ⟨he.ne'⟩
    have hbh : b ∈ h • B := by
      by_contra hbh
      obtain ⟨d, hd, hd0, hpre, -, -, hrank, hcard⟩ :=
        kneserZModQuotient e h (fun _ => B) h1 (fun _ => ⟨0, h0B⟩)
      have : NeZero d := ⟨hd0.ne'⟩
      have hr := hrank b (by rwa [sumFinset_const])
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hr
      have hc : B.card * d ≤ (B.image (ZMod.cast : ZMod e → ZMod d)).card * e := hcard ⟨0, h1⟩
      have hd60060 : ¬d ∣ 60060 := by
        intro hd6
        apply hbh
        obtain ⟨n, hn, hn6⟩ := (hfix.and h60060).exists
        rw [← hn.1, ← sumFinset_const]
        refine (hpre _).mpr ?_
        change ((n : ZMod e).cast : ZMod d) ∈
          sumFinset (fun _ : Fin h => B.image (ZMod.cast : ZMod e → ZMod d))
        rw [ZMod.cast_natCast hd n, (ZMod.natCast_eq_zero_iff n d).mpr (hd6.trans hn6),
          sumFinset_const]
        have h0 : (0 : ZMod d) ∈ B.image (ZMod.cast : ZMod e → ZMod d) :=
          Finset.mem_image.mpr ⟨0, h0B, ZMod.cast_zero⟩
        have h0h := Finset.nsmul_mem_nsmul (n := h) h0
        rwa [nsmul_zero] at h0h
      have hk : (B.image (ZMod.cast : ZMod e → ZMod d)).card ≤ d := by
        simpa [ZMod.card] using Finset.card_le_univ (B.image (ZMod.cast : ZMod e → ZMod d))
      have hde := Nat.le_of_dvd he hd
      have := hK d (by omega) hd hd60060 _ (by omega) hc
      omega
    have hT' : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (a + (67 / 220 - 4 * a))) := by
      convert hT using 2
      ring
    have htail := fiber_tail he hl hT' hP.scale hy hD hfix' (q := h - 2 * g) hg (H₀ := 1)
      (by rw [Nat.add_sub_cancel' hgh]; exact hh)
    obtain ⟨n, hn, hbn, hnS⟩ := (htail.and (hfix.and hP.omits)).exists
    exact hnS (hn n (by rw [hbn.1, Nat.add_sub_cancel' hgh]; exact hbh) (by simp))
  -- The orders left by `σ > 0`.
  have hej : 352 * e < 2805 * B.card := by
    have hmul := mul_le_mul_of_nonneg_right ha
      (by positivity : (0 : ℝ) ≤ e + 36 * B.card)
    have : (352 * e : ℝ) < 2805 * B.card := by
      rw [hσ] at hσ0
      linarith
    exact_mod_cast this
  rcases ninefold_orders he60060 h9B hej with ⟨he', hj⟩ | ⟨he', hj⟩ | ⟨he', hj⟩ | ⟨he', hj⟩ |
      ⟨he', hj⟩ <;> rw [hj] at hσ key <;> rw [he'] at hσ key <;> norm_num at hσ
  · exact key 1 11 (by norm_num) (by norm_num) (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      (by decide)
  · exact key 3 10 (by norm_num) (by norm_num) (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      (by decide)
  · exact key 1 10 (by norm_num) (by norm_num) (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      (by decide)
  · exact key 2 10 (by norm_num) (by norm_num) (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      (by decide)
  · exact key 1 10 (by norm_num) (by norm_num) (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      (by decide)

/-- **The ninefold interval**. On `24/385 ≤ a ≤ 108/1705`, excess at
`c = 67/220` on multiples of `60060` is impossible: `P(c) ≤ a/2 + a/4 + a/9 ≤ μ`. -/
theorem late_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 24 / 385 ≤ a)
    (ha' : a ≤ 108 / 1705) : P (67 / 220) ≤ 3 / 55 := by
  by_contra! hH
  have hpair := doubledPair U S P a hP h60060 (by linarith) hH
  -- The prefix is the four windows.
  have htel : P (67 / 220) = windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) +
      windowMass P a (67 / 220 - 2 * a) + windowMass P a (67 / 220 - 3 * a) := by
    rw [windowTelescoping hP (67 / 220) 4 (by norm_num; linarith)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hz1 := hpair (67 / 220 - a) (67 / 220 - a) (by linarith) (by linarith) (by linarith)
  have hz02 := hpair (67 / 220) (67 / 220 - 2 * a) (by norm_num) (by linarith) (by linarith)
  have hz3 := late_ninefold hP h60060 ha ha'
  linarith

end Erdos361.Row3
