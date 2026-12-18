module

public import Erdos361.UpperBound.Shared.Scaled
public import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Row 3: the sixfold test of the final interval

On `108/1705 ≤ a ≤ 327/5000`, excess `P(c) > μ` at `c = 67/220` on multiples of `60060` leaves
at most `a/6` of projected mass modulo `x_n` through any `t ≤ c - 2a` with `6 t ≤ 1 + a` and
`t ≥ 2389/13750 = c - 2·327/5000` (in particular at `t = min(c - 2a, (1 + a)/6)`).

A violation gives the sixfold index of `A1.exists_sixfoldIndex`: an order `e ∤ 60060`, a
projection `B ∋ 0` with `e < 6|B| ≤ e + 3` and the deficit `s = |B| a - e Z(t)`. As in
`A1.sixfold`, the tails of `A1.pair_tail` and `A1.worst_tail` confine the prefix through `c` to
the labels whose complement misses the filled set, and the count fractions decrease with `e`,
so the least order of each class bounds the class:

* `6|B| = e + 1`, `e ≥ 23`: the window cap through `2389/13750`, then `6B` and `5B`;
  total `0.0487`.
* `6|B| = e + 2`, `e ≥ 28`: the window cap, then `6B`, `6B` without `6w`, and `5B`;
  total `0.0492`.
* `6|B| = e + 3`, `e ≥ 27`: `6B`, `5B` and `4B`, each without the worst label; total `0.0486`.

The orders `16` and `17` take one more step each. At `e = 17` (`|B| = 3`), `A1.pair_tail`
fills `8B` from `8t - 20a/3 < 1`, and Cauchy–Davenport gives `8B = ZMod 17`. At `e = 16`
(`|B| = 3`), `7B` is filled from `7t - 14a/3 < 1`, so the target `b ∈ {4, 8, 12}` misses `7B`;
then `b = 4(α + β)` for two labels `α, β` of `B` with at most the total holes between them
(`sixteen`), and four copies of that pair fill `b` from `8(t - a) + 4s < 1` (`pairs_tail`).
The order `9` is `A1.nine`, and `11 ∣ 60060`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A1

/-- **Tails of a repeated pair**. Let two labels `α, β` have eventually at most the total
holes `D` of `B` between them. With `s = |B| a - e z` and `a < 2m(a - s)`, `m` copies of the
pair fill the label `m(α + β)` from each `H₀ > m(2(t - a) + s)`. -/
theorem pairs_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x T : ℕ → ℕ} {a t z : ℝ}
    {e : ℕ} {B : Finset (ZMod e)} (he : 0 < e) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n : ℕ in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    {α β : ZMod e} (hαβ : ∀ᶠ n : ℕ in U,
      windowHoles (S n) (x n) e (T n) α + windowHoles (S n) (x n) e (T n) β ≤
        ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r)
    {m : ℕ} (hm : a < 2 * m * (a - (B.card * a - e * z))) {H₀ : ℝ}
    (hH : m * (2 * (t - a) + (B.card * a - e * z)) < H₀) :
    ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) = m * (α + β) → H₀ * n ≤ y → y ∈ S n := by
  set s := (B.card : ℝ) * a - e * z
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℕ, D = fun n => ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r :=
    ⟨_, rfl⟩
  have hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 s) :=
    hDdef ▸ tendsto_holes he hx hz hfix
  -- Eventually the `m` pairs, each with at most `D` holes, cover a period.
  have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have hf : Tendsto (fun n => ((x n : ℝ) + 2 * m * (e * D n) + 2 * m * e) / n) U
      (𝓝 (a + 2 * m * s)) := by
    have := (hx.add (hD.const_mul (2 * m : ℝ))).add (he0.const_mul (2 * m : ℝ))
    rw [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    ring
  have hcov := eventually_lt_of_tendsto hl hf (hx.const_mul (2 * m : ℝ) |>.congr
      fun n => (mul_div_assoc _ _ _).symm) (by linarith)
  have hstart := tendsto_runStart hl hT hx hD (2 * m) m (2 * m)
  have htail := tail_of_runs (S := S) (x := x) (A := {(m : ZMod e) * (α + β)}) he
    (V := fun n => (m : ℤ) * (2 * ((T n : ℤ) - x n) + e * (D n + 2)))
    (L := fun n => m * (2 * (x n / e - D n - 1))) ?_ (hstart.congr fun n => ?_)
    ((by ring : 2 * m * (t - a) + m * s = m * (2 * (t - a) + s)).trans_lt hH) hl
  · filter_upwards [htail] with n hn y hy hyH
    exact hn y (Finset.mem_singleton.mpr hy) hyH
  · filter_upwards [hfix, hcov, hαβ] with n hn hc hpair
    obtain ⟨hx0, hxS, hdvd, -⟩ := hn
    have hDn : D n = ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r := by rw [hDdef]
    obtain ⟨φ, hφ⟩ : ∃ φ, x n = e * φ := ⟨x n / e, (Nat.mul_div_cancel' hdvd).symm⟩
    have hφe : x n / e = φ := by rw [hφ, Nat.mul_div_cancel_left _ he]
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hc' : (e : ℝ) * (φ + 2 * m * D n + 2 * m) < e * (2 * m * φ) := by
      rw [hφ] at hc
      push_cast at hc
      linarith
    have hc'' : φ + 2 * m * D n + 2 * m < 2 * m * φ := by
      exact_mod_cast lt_of_mul_lt_mul_left hc' he'.le
    have hm1 : 1 ≤ m := by
      by_contra! h0
      simp only [Nat.lt_one_iff.mp h0] at hc''
      omega
    have h2D : D n + 1 ≤ φ := by nlinarith
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h2D
    refine ⟨hx0, hxS, hdvd, ?_, fun ℓ hℓ => ?_⟩
    · rw [hφe, show φ - D n - 1 = u by omega]
      subst hu
      nlinarith
    · have hpair : ∀ ℓ ∈ ({α + β} : Finset (ZMod e)), LabelRun (S n) e ℓ
          (2 * ((T n : ℤ) - x n) + e * (D n + 2)) (2 * (x n / e - D n - 1)) := by
        intro ℓ hℓ
        rw [Finset.mem_singleton.mp hℓ]
        exact_mod_cast labelRun_pair (D := D n) he hdvd (by omega) (hDn ▸ hpair)
      rw [Finset.mem_singleton.mp hℓ, ← nsmul_eq_mul]
      exact labelRun_nsmul_mem hpair m _
        (Finset.nsmul_mem_nsmul (Finset.mem_singleton_self _))
  · push_cast
    ring

/-- A set `B ∋ 0` of three labels is `{0, r₁, r₂}` with distinct nonzero `r₁, r₂`. -/
theorem exists_triple_zero {e : ℕ} {B : Finset (ZMod e)} (h0 : (0 : ZMod e) ∈ B)
    (hB : B.card = 3) : ∃ r₁ r₂, r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₁ ≠ r₂ ∧ B = {0, r₁, r₂} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hB
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0
  rcases h0 with rfl | rfl | rfl
  · exact ⟨y, z, Ne.symm hxy, Ne.symm hxz, hyz, rfl⟩
  · exact ⟨x, z, hxy, Ne.symm hyz, hxz, Finset.insert_comm _ _ _⟩
  · refine ⟨x, y, hxz, hyz, hxy, ?_⟩
    ext r
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- The orders left by the sixfold index on multiples of `60060`. -/
theorem late_orders {e k : ℕ} (he : ¬e ∣ 60060) (hlo : e < 6 * k) (hhi : 6 * k ≤ e + 3)
    (heven : e % 2 = 0 → 6 * k ≤ e + 2) :
    (e = 9 ∧ k = 2) ∨ (e = 16 ∧ k = 3) ∨ (e = 17 ∧ k = 3) ∨ (6 * k = e + 1 ∧ 23 ≤ e) ∨
      (6 * k = e + 2 ∧ 28 ≤ e) ∨ (6 * k = e + 3 ∧ 27 ≤ e) := by
  rcases lt_or_ge e 28 with h | h
  · interval_cases e <;> omega
  · omega

/-- The sums `i r₁ + j r₂` with `i + j ≤ h` lie in `h{0, r₁, r₂}`. -/
theorem natCast_mul_add_mem_nsmul_triple {e : ℕ} (r₁ r₂ : ZMod e) {h i j : ℕ} (hij : i + j ≤ h) :
    (i : ZMod e) * r₁ + (j : ZMod e) * r₂ ∈ h • ({0, r₁, r₂} : Finset (ZMod e)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h₀ : (0 : ZMod e) ∈ ({0, r₁, r₂} : Finset (ZMod e)) := by simp
  have h₁ : r₁ ∈ ({0, r₁, r₂} : Finset (ZMod e)) := by simp
  have h₂ : r₂ ∈ ({0, r₁, r₂} : Finset (ZMod e)) := by simp
  have h := Finset.add_mem_add (Finset.add_mem_add (Finset.nsmul_mem_nsmul (n := i) h₁)
    (Finset.nsmul_mem_nsmul (n := j) h₂)) (Finset.nsmul_mem_nsmul (n := d) h₀)
  rwa [← add_nsmul, ← add_nsmul, nsmul_zero, add_zero, nsmul_eq_mul, nsmul_eq_mul] at h

/-- The nonzero multiples of `4` modulo `16`. -/
theorem four_mul_mem : ∀ k : ZMod 16, 4 * k ≠ 0 → 4 * k ∈ ({4, 8, 12} : Finset (ZMod 16)) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- **Order sixteen.** A target `b ∈ {4, 8, 12}` outside `7B` for `B = {0, r₁, r₂}` is `4(α + β)`
for two different labels of `B`, or `4(r₁ + r₁) = 4(r₂ + r₂)`. -/
theorem sixteen : ∀ r₁ r₂ : ZMod 16, r₁ ≠ 0 → r₂ ≠ 0 → r₁ ≠ r₂ →
    ∀ b ∈ ({4, 8, 12} : Finset (ZMod 16)),
      (∀ i j : Fin 8, i.val + j.val ≤ 7 → b ≠ (i.val : ZMod 16) * r₁ + (j.val : ZMod 16) * r₂) →
      b ∈ ({4 * (r₁ + r₂), 4 * (0 + r₁), 4 * (0 + r₂)} : Finset (ZMod 16)) ∨
        (b = 4 * (r₁ + r₁) ∧ b = 4 * (r₂ + r₂)) := by
  decide +kernel

/-- Negative fixture for `sixteen`: its second case occurs, at `B = {0, 1, 15}` and `b = 8`. -/
theorem sixteen_sharp :
    (∀ i j : Fin 8, i.val + j.val ≤ 7 → (8 : ZMod 16) ≠ (i.val : ZMod 16) * 1 +
      (j.val : ZMod 16) * 15) ∧
    (8 : ZMod 16) ∉ ({4 * (1 + 15), 4 * (0 + 1), 4 * (0 + 15)} : Finset (ZMod 16)) := by
  decide +kernel

/-- **The sixfold test of the final interval**. -/
theorem late_sixfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 108 / 1705 ≤ a)
    (ha' : a ≤ 327 / 5000) (hH : 3 / 55 < P (67 / 220)) (ht : 2389 / 13750 ≤ t)
    (htc : t ≤ 67 / 220 - 2 * a) (ht6 : 6 * t ≤ 1 + a) : windowMass P a t ≤ a / 6 := by
  by_contra! hviol
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  have h420 : ∀ᶠ n in U, 420 ∣ n := h60060.mono fun _ h => (by norm_num : 420 ∣ 60060).trans h
  obtain ⟨e, T, b, w, B, he, -, hlo6, hhi6, heven, h0B, hwB, hbB, hgrow, hT, hz, hfix⟩ :=
    exists_sixfoldIndex hP (leastPositive_actualPeriod hP ha0) h420 (by linarith) ht6 hviol
  have : NeZero e := ⟨he.ne'⟩
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hfix.mono fun _ h => h.1
  have hfix4 : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧
      e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = B :=
    hfix.mono fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hfix5 := hfix.mono fun _ h => h.2
  have hlab : ∀ᶠ n : ℕ in U, ∀ y ∈ S n, y ≤ T n → (y : ZMod e) ∈ B := by
    filter_upwards [hfix4] with n hn y hy hyT
    obtain ⟨-, -, hdvd, hBn⟩ := hn
    rw [← hBn]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hy hyT, ZMod.cast_natCast hdvd y⟩
  -- The target label is not zero, so `e ∤ 60060`.
  have h06 : (0 : ZMod e) ∈ 6 • B := by
    have := Finset.nsmul_mem_nsmul (n := 6) h0B
    rwa [nsmul_zero] at this
  have he60060 : ¬e ∣ 60060 := by
    intro hdvd
    obtain ⟨n, hbn, hn⟩ := (hb.and h60060).exists
    have h0 : (n : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff _ e).mpr (hdvd.trans hn)
    exact hbB (by rw [← hbn, h0]; exact h06)
  -- The deficit `s = |B| a - e Z(t)` is below `(6|B| - e) a / 6`.
  have hs6 : 6 * ((B.card : ℝ) * a - e * windowMass P a t) < (6 * (B.card : ℝ) - e) * a := by
    have := mul_lt_mul_of_pos_left hviol (show (0 : ℝ) < e by exact_mod_cast he)
    linarith
  have hd (d : ℕ) (hk : 6 * B.card = e + d) : 6 * (B.card : ℝ) - e = d := by
    have : ((6 * B.card : ℕ) : ℝ) = (e + d : ℕ) := by rw [hk]
    push_cast at this
    linarith
  rcases late_orders he60060 hlo6 hhi6 heven with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨hk, he23⟩ | ⟨hk, he28⟩ | ⟨hk, he27⟩
  · -- `e = 9`.
    obtain ⟨r, hr, rfl⟩ := exists_pair_zero h0B hk
    obtain ⟨n, hbn, hn⟩ := (hb.and h420).exists
    have h3 : ((3 * n : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ 9).mpr (by omega)
    push_cast at h3
    exact hbB (nine r b hr (by rw [← hbn]; exact h3))
  · -- `e = 16`: `7B` is filled from `7t - 14a/3 < 1`, then four copies of a pair.
    have hs : 6 * ((B.card : ℝ) * a - 16 * windowMass P a t) < 2 * a := by
      have := hd 2 (by omega)
      push_cast at this hs6
      rw [this] at hs6
      exact hs6
    have h7 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod 16) ∈ 7 • B → (1 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 3) (q := 1) (H₀ := 1) (by push_cast; linarith)
        (by push_cast; linarith)
    have hb7 : b ∉ 7 • B := fun hb7 => by
      obtain ⟨n, hn, hbn, hnS⟩ := (h7.and (hb.and hP.omits)).exists
      exact hnS (hn n (hbn ▸ hb7) (one_mul _).le)
    have hb4 : b ∈ ({4, 8, 12} : Finset (ZMod 16)) := by
      obtain ⟨n, hbn, hn⟩ := (hb.and h60060).exists
      obtain ⟨k, rfl⟩ := (by norm_num : 4 ∣ 60060).trans hn
      have hb0 : b ≠ 0 := fun h0 => hbB (h0 ▸ h06)
      rw [← hbn] at hb0 ⊢
      push_cast at hb0 ⊢
      exact four_mul_mem k hb0
    obtain ⟨r₁, r₂, hr₁, hr₂, hr₁₂, rfl⟩ := exists_triple_zero h0B hk
    have hcase := sixteen r₁ r₂ hr₁ hr₂ hr₁₂ b hb4 fun i j hij hbij =>
      hb7 (hbij ▸ natCast_mul_add_mem_nsmul_triple r₁ r₂ hij)
    have m₀ : (0 : ZMod 16) ∈ ({0, r₁, r₂} : Finset (ZMod 16)) := by simp
    have m₁ : r₁ ∈ ({0, r₁, r₂} : Finset (ZMod 16)) := by simp
    have m₂ : r₂ ∈ ({0, r₁, r₂} : Finset (ZMod 16)) := by simp
    obtain ⟨α, hα, β, hβ, hgood, hbαβ⟩ : ∃ α ∈ ({0, r₁, r₂} : Finset (ZMod 16)),
        ∃ β ∈ ({0, r₁, r₂} : Finset (ZMod 16)), (α ≠ β ∨ α ≠ w) ∧
          b = ((4 : ℕ) : ZMod 16) * (α + β) := by
      rw [Nat.cast_ofNat]
      rcases hcase with h | ⟨h₁, h₂⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact ⟨r₁, m₁, r₂, m₂, Or.inl hr₁₂, h⟩
        · exact ⟨0, m₀, r₁, m₁, Or.inl hr₁.symm, h⟩
        · exact ⟨0, m₀, r₂, m₂, Or.inl hr₂.symm, h⟩
      · by_cases hw₁ : r₁ = w
        · exact ⟨r₂, m₂, r₂, m₂, Or.inr fun h => hr₁₂ (hw₁.trans h.symm), h₂⟩
        · exact ⟨r₁, m₁, r₁, m₁, Or.inr hw₁, h₁⟩
    have h8 := pairs_tail he hl hT hP.scale hz hfix4
      (hfix5.mono fun _ hn => holes_pair_le hn.2.2.2.2 hwB hα hβ hgood) (m := 4) (H₀ := 1)
      (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨n, hn, hbn, hnS⟩ := (h8.and (hb.and hP.omits)).exists
    exact hnS (hn n (hbn.trans hbαβ) (one_mul _).le)
  · -- `e = 17`: `8B` is filled from `8t - 20a/3 < 1`, and Cauchy–Davenport fills `ZMod 17`.
    have hs : 6 * ((B.card : ℝ) * a - 17 * windowMass P a t) < a := by
      have := hd 1 (by omega)
      push_cast at this hs6
      rw [this, one_mul] at hs6
      exact hs6
    have h8 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod 17) ∈ 8 • B → (1 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 4) (q := 0) (H₀ := 1) (by push_cast; linarith)
        (by push_cast; linarith)
    have hfull : 8 • B = Finset.univ := by
      have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
      have hcd := cauchyDavenportMulti 17 8 (fun _ => B) (by norm_num) fun _ => ⟨0, h0B⟩
      rw [sumFinset_const] at hcd
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk, smul_eq_mul] at hcd
      have hle := Finset.card_le_univ (8 • B)
      rw [ZMod.card] at hle
      exact Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
    obtain ⟨n, hn, -, hnS⟩ := (h8.and (hb.and hP.omits)).exists
    exact hnS (hn n (hfull ▸ Finset.mem_univ _) (one_mul _).le)
  · -- `6|B| = e + 1`, `e ≥ 23`.
    have hs : 6 * ((B.card : ℝ) * a - e * windowMass P a t) < a := by
      have := hd 1 hk
      push_cast at this
      rw [this, one_mul] at hs6
      exact hs6
    have h6 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 6 • B →
        (1 - 432 / 1705 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 3) (q := 0)
        (H₀ := 1 - 432 / 1705) (by push_cast; linarith)
        (by push_cast; linarith)
    have h5 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 5 • B →
        (1 - 67 / 220 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 2) (q := 1)
        (H₀ := 1 - 67 / 220) (by push_cast; linarith)
        (by push_cast; linarith)
    have hcap := prefix_le_window hP hT hlab ha0.le (y := 2389 / 13750) (by linarith) ht
    have hL6 := layer_le_card hP hb h6 (l := 2389 / 13750) (m := 432 / 1705) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    have hL5 := layer_le_card hP hb h5 (l := 432 / 1705) (m := 67 / 220) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    rw [card_filter_sub_notMem] at hL6 hL5
    have hg6 := hgrow 6 le_rfl (by norm_num)
    have hg5 := hgrow 5 (by norm_num) (by norm_num)
    have c1 := le_of_mul_card_le hcap (α := 1 / 6) (β := 1 / 6) (e₀ := 23)
      (by have : ((6 * B.card : ℕ) : ℝ) = (e + 1 : ℕ) := by rw [hk]
          push_cast at this; linarith) (by norm_num) he23 (by norm_num) (by linarith)
    have c2 := le_of_mul_card_le hL6 (α := 0) (β := 4) (e₀ := 23)
      (by have : e - (6 • B).card ≤ 4 := by omega
          have h' : ((e - (6 • B).card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast this
          linarith) (by norm_num) he23 (by norm_num) (by norm_num)
    have c3 := le_of_mul_card_le hL5 (α := 1 / 6) (β := 19 / 6) (e₀ := 23)
      (by have : 6 * (e - (5 • B).card) ≤ e + 19 := by omega
          have h' : ((6 * (e - (5 • B).card) : ℕ) : ℝ) ≤ (e + 19 : ℕ) := by exact_mod_cast this
          push_cast at h'; linarith) (by norm_num) he23 (by norm_num) (by norm_num)
    push_cast at c1 c2 c3
    linarith
  · -- `6|B| = e + 2`, `e ≥ 28`.
    have hs : 6 * ((B.card : ℝ) * a - e * windowMass P a t) < 2 * a := by
      have := hd 2 hk
      push_cast at this
      rw [this] at hs6
      exact hs6
    have h6 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 6 • B →
        (1 - 324 / 1705 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 3) (q := 0)
        (H₀ := 1 - 324 / 1705) (by push_cast; linarith)
        (by push_cast; linarith)
    have h6' : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (6 • B).erase (6 • w) →
        (1 - 360 / 1705 : ℝ) * n ≤ y → y ∈ S n :=
      worst_tail he hl hwB hT hP.scale hz hfix5 (by linarith) (h := 6)
        (H₀ := 1 - 360 / 1705) (by norm_num)
        (by push_cast; linarith)
    have h5 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 5 • B →
        (1 - 67 / 220 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 2) (q := 1)
        (H₀ := 1 - 67 / 220) (by push_cast; linarith)
        (by push_cast; linarith)
    have hcap := prefix_le_window hP hT hlab ha0.le (y := 2389 / 13750) (by linarith) ht
    have hL6 := layer_le_card hP hb h6 (l := 2389 / 13750) (m := 324 / 1705) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    have hL6' := layer_le_card hP hb h6' (l := 324 / 1705) (m := 360 / 1705) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    have hL5 := layer_le_card hP hb h5 (l := 360 / 1705) (m := 67 / 220) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    rw [card_filter_sub_notMem] at hL6 hL6' hL5
    rw [Finset.card_erase_of_mem (Finset.nsmul_mem_nsmul hwB)] at hL6'
    have hg6 := hgrow 6 le_rfl (by norm_num)
    have hg5 := hgrow 5 (by norm_num) (by norm_num)
    have c1 := le_of_mul_card_le hcap (α := 1 / 6) (β := 1 / 3) (e₀ := 28)
      (by have : ((6 * B.card : ℕ) : ℝ) = (e + 2 : ℕ) := by rw [hk]
          push_cast at this; linarith) (by norm_num) he28 (by norm_num) (by linarith)
    have c2 := le_of_mul_card_le hL6 (α := 0) (β := 3) (e₀ := 28)
      (by have : e - (6 • B).card ≤ 3 := by omega
          have h' : ((e - (6 • B).card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast this
          linarith) (by norm_num) he28 (by norm_num) (by norm_num)
    have c3 := le_of_mul_card_le hL6' (α := 0) (β := 4) (e₀ := 28)
      (by have : e - ((6 • B).card - 1) ≤ 4 := by omega
          have h' : ((e - ((6 • B).card - 1) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast this
          linarith) (by norm_num) he28 (by norm_num) (by norm_num)
    have c4 := le_of_mul_card_le hL5 (α := 1 / 6) (β := 14 / 6) (e₀ := 28)
      (by have : 6 * (e - (5 • B).card) ≤ e + 14 := by omega
          have h' : ((6 * (e - (5 • B).card) : ℕ) : ℝ) ≤ (e + 14 : ℕ) := by exact_mod_cast this
          push_cast at h'; linarith) (by norm_num) he28 (by norm_num) (by norm_num)
    push_cast at c1 c2 c3 c4
    linarith
  · -- `6|B| = e + 3`, `e ≥ 27`.
    have hs : 6 * ((B.card : ℝ) * a - e * windowMass P a t) < 3 * a := by
      have := hd 3 hk
      push_cast at this
      rw [this] at hs6
      exact hs6
    have h6' : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (6 • B).erase (6 • w) →
        (1 - 270 / 1705 : ℝ) * n ≤ y → y ∈ S n :=
      worst_tail he hl hwB hT hP.scale hz hfix5 (by linarith) (h := 6)
        (H₀ := 1 - 270 / 1705) (by norm_num)
        (by push_cast; linarith)
    have h5' : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (5 • B).erase (5 • w) →
        (1 - 3109 / 10230 : ℝ) * n ≤ y → y ∈ S n :=
      worst_tail he hl hwB hT hP.scale hz hfix5 (by linarith) (h := 5)
        (H₀ := 1 - 3109 / 10230) (by norm_num)
        (by push_cast; linarith)
    have h4' : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (4 • B).erase (4 • w) →
        (1 - 67 / 220 : ℝ) * n ≤ y → y ∈ S n :=
      worst_tail he hl hwB hT hP.scale hz hfix5 (by linarith) (h := 4)
        (H₀ := 1 - 67 / 220) (by norm_num)
        (by push_cast; linarith)
    have hP6 := prefix_le_card hP hb h6' ha0.le (m := 270 / 1705) (by linarith)
      (by norm_num) le_rfl
    have hL5 := layer_le_card hP hb h5' (l := 270 / 1705) (m := 3109 / 10230) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    have hL4 := layer_le_card hP hb h4' (l := 3109 / 10230) (m := 67 / 220) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    rw [card_filter_sub_notMem] at hP6 hL5 hL4
    rw [Finset.card_erase_of_mem (Finset.nsmul_mem_nsmul hwB)] at hP6 hL5 hL4
    have hg6 := hgrow 6 le_rfl (by norm_num)
    have hg5 := hgrow 5 (by norm_num) (by norm_num)
    have hg4 := hgrow 4 (by norm_num) (by norm_num)
    have c1 := le_of_mul_card_le hP6 (α := 0) (β := 3) (e₀ := 27)
      (by have : e - ((6 • B).card - 1) ≤ 3 := by omega
          have h' : ((e - ((6 • B).card - 1) : ℕ) : ℝ) ≤ 3 := by exact_mod_cast this
          linarith) (by norm_num) he27 (by norm_num) (by linarith)
    have c2 := le_of_mul_card_le hL5 (α := 1 / 6) (β := 15 / 6) (e₀ := 27)
      (by have : 6 * (e - ((5 • B).card - 1)) ≤ e + 15 := by omega
          have h' : ((6 * (e - ((5 • B).card - 1)) : ℕ) : ℝ) ≤ (e + 15 : ℕ) := by
            exact_mod_cast this
          push_cast at h'; linarith) (by norm_num) he27 (by norm_num) (by norm_num)
    have c3 := le_of_mul_card_le hL4 (α := 1 / 3) (β := 2) (e₀ := 27)
      (by have : 3 * (e - ((4 • B).card - 1)) ≤ e + 6 := by omega
          have h' : ((3 * (e - ((4 • B).card - 1)) : ℕ) : ℝ) ≤ (e + 6 : ℕ) := by
            exact_mod_cast this
          push_cast at h'; linarith) (by norm_num) he27 (by norm_num) (by norm_num)
    push_cast at c1 c2 c3
    linarith

end Erdos361.Row3
