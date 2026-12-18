module

public import Erdos361.UpperBound.Anchors.A1.ShortPrefix
public import Mathlib.Algebra.Order.Ring.Rat
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # The sixfold bound of anchor A1

On `327/5000 ≤ a ≤ 4/55`, excess `P(c) > μ` at `c = 67/220` leaves at most `a/6` of projected
mass modulo `x_n` through `t = c - 2a`. A violation gives the sixfold index of `SixIndex`: an
order `e ∤ 420`, a projection `B ∋ 0` with `e < 6|B| ≤ e + 3` and the deficit
`s = |B| a - e Z(t) < (6|B| - e) a / 6`. The tails of `SixTails` then fill all labels of `hB`,
or all but `h w`, from `h(t - a + s)` or `h(t - a) + (h - 1)s`, and the prefix through `c` lies
in the labels whose complement misses the filled set.

* `6|B| = e + 1` with `e ≥ 17`: the window cap through `c - 2·4/55`, then the labels missing
  `6B` and `5B`.
* `6|B| = e + 2` with `e ≥ 16`: the window cap, then `6B`, `6B` without `6w`, and `5B`.
* `6|B| = e + 3` with `e ≥ 27`: `6B` without `6w`, then `5B` without `5w`.
* `e = 9`: the target label `b ∈ 3 ZMod 9` lies in `6B` for every `B = {0, r}`.
* `e = 11`: with `B = {0, r}` and `b = b' r`, every multiple `m z` of a member of label `j r`
  misses `n` by a label `(b' - m j) r` with a tail, which gives a floor for each label. For
  `b' = 10` the floors are refined by whether label `3r` has a member below `5n/18`. The floor
  sums are checked by `decide`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A1

open Shared

/-- **A label count against the order.** `Δ e ≤ N w` with `N ≤ α e + β` gives
`Δ ≤ (α + β/e₀) w` for `e ≥ e₀`. -/
theorem le_of_mul_card_le {Δ w α β : ℝ} {N e e₀ : ℕ} (hΔ : Δ * e ≤ N * w)
    (hN : (N : ℝ) ≤ α * e + β) (hβ : 0 ≤ β) (he : e₀ ≤ e) (he₀ : 0 < e₀) (hw : 0 ≤ w) :
    Δ ≤ (α + β / e₀) * w := by
  have he₀' : (0 : ℝ) < e₀ := by exact_mod_cast he₀
  have he' : (e₀ : ℝ) ≤ e := by exact_mod_cast he
  have hepos : (0 : ℝ) < e := he₀'.trans_le he'
  have h1 : (N : ℝ) * w ≤ (α * e + β) * w := mul_le_mul_of_nonneg_right hN hw
  have h2 : β * w ≤ β * w * (e / e₀) :=
    le_mul_of_one_le_right (mul_nonneg hβ hw) ((one_le_div he₀').mpr he')
  have h3 : (α + β / e₀) * w * e = α * w * e + β * w * (e / e₀) := by ring
  refine le_of_mul_le_mul_right ?_ hepos
  linarith

/-- The orders left by the sixfold index: `6|B| - e ∈ {1, 2, 3}` with `e ∤ 420`, and
`6|B| ≤ e + 2` at even `e`. -/
theorem sixfold_orders {e k : ℕ} (he420 : ¬e ∣ 420) (hlo : e < 6 * k) (hhi : 6 * k ≤ e + 3)
    (heven : e % 2 = 0 → 6 * k ≤ e + 2) :
    (e = 9 ∧ k = 2) ∨ (e = 11 ∧ k = 2) ∨ (6 * k = e + 1 ∧ 17 ≤ e) ∨
      (6 * k = e + 2 ∧ 16 ≤ e) ∨ (6 * k = e + 3 ∧ 27 ≤ e) := by
  rcases lt_or_ge e 27 with h | h
  · interval_cases e <;> omega
  · omega

/-- A set `B ∋ 0` of two labels is `{0, r}` with `r ≠ 0`. -/
theorem exists_pair_zero {e : ℕ} {B : Finset (ZMod e)} (h0 : (0 : ZMod e) ∈ B)
    (hB : B.card = 2) : ∃ r, r ≠ 0 ∧ B = {0, r} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hB
  rcases Finset.mem_insert.mp h0 with h | h
  · exact ⟨y, fun hy => hxy (h.symm.trans hy.symm), by rw [← h]⟩
  · have h' : (0 : ZMod e) = y := Finset.mem_singleton.mp h
    exact ⟨x, fun hx => hxy (hx.trans h'), by rw [← h', Finset.pair_comm]⟩

/-- The `i`-fold sums of `{0, r}` contain `j r` for `j ≤ i`. -/
theorem natCast_mul_mem_nsmul_pair {e : ℕ} (r : ZMod e) {i j : ℕ} (hji : j ≤ i) :
    (j : ZMod e) * r ∈ i • ({0, r} : Finset (ZMod e)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
  have hr : r ∈ ({0, r} : Finset (ZMod e)) := by simp
  have h0 : (0 : ZMod e) ∈ ({0, r} : Finset (ZMod e)) := by simp
  have h := Finset.add_mem_add (Finset.nsmul_mem_nsmul (n := j) hr)
    (Finset.nsmul_mem_nsmul (n := d) h0)
  rwa [← add_nsmul, nsmul_zero, add_zero, nsmul_eq_mul] at h

/-- **The window cap.** Members through `T_n` have labels in `B`, so for `a ≤ y ≤ t` the prefix
through `y n` has `e P(y) ≤ |B| (y - a)`. -/
theorem prefix_le_window {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t y : ℝ}
    {T : ℕ → ℕ} {e : ℕ} [NeZero e] {B : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B) (ha0 : 0 ≤ a)
    (hay : a ≤ y) (hyt : y ≤ t) :
    P y * e ≤ B.card * (y - a) := by
  have hE : Tendsto (fun n : ℕ => ((min ⌊y * n⌋₊ (T n) : ℕ) : ℝ) / n) U (𝓝 y) := by
    have h := (tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (ha0.trans hay)))).min hT
    rw [min_eq_left hyt] at h
    refine h.congr fun n => ?_
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)]
  have h := prefix_le_of_labels hP (fun n : ℕ => min ⌊y * n⌋₊ (T n)) hE B
    (hlab.mono fun n hn z hz _ hzE => hn z hz (hzE.trans (min_le_right _ _)))
    (fun _ n => (leastPositive (S n) : ℝ)) (fun _ => a) (fun _ => hP.scale)
    fun _ => Eventually.of_forall fun n z hz h1 _ => by
      exact_mod_cast (Nat.sInf_le ⟨h1, hz⟩ : leastPositive (S n) ≤ z)
  rwa [Finset.sum_const, nsmul_eq_mul, max_eq_right (by linarith)] at h

/-- **A floor from a tail.** Let every label of `F` be filled from `H₀ n`, `H₀ ≥ 0`, and let the
targets have label `b`. Members `z, u` of `S_n` with `b - m z - u ∈ F` have
`m z + u > (1 - H₀) n`, since otherwise the complement `n - m z - u` lies in the tail. -/
theorem floor_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a H₀ : ℝ}
    {e : ℕ} {b : ZMod e} {F : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ F → H₀ * n ≤ y → y ∈ S n) (hH₀ : 0 ≤ H₀) :
    ∀ᶠ n : ℕ in U, ∀ z ∈ S n, ∀ u ∈ S n, ∀ m : ℕ, b - m * (z : ZMod e) - u ∈ F →
      (1 - H₀) * n < m * z + u := by
  filter_upwards [hP.omits, hb, htail] with n hnS hbn hn z hz u hu m hF
  by_contra! hle
  have hHn := mul_nonneg hH₀ (Nat.cast_nonneg (α := ℝ) n)
  have hle' : m * z + u ≤ n := by
    have : ((m * z + u : ℕ) : ℝ) ≤ n := by
      push_cast
      linarith
    exact_mod_cast this
  have hy := hn (n - (m * z + u))
    (by rw [Nat.cast_sub hle', hbn]; push_cast; rwa [sub_add_eq_sub_sub])
    (by rw [Nat.cast_sub hle']; push_cast; linarith)
  have hmz : m * z ∈ S n := by simpa [smul_eq_mul] using (S n).nsmul_mem hz m
  have := (S n).add_mem hy ((S n).add_mem hmz hu)
  exact hnS (by rwa [Nat.sub_add_cancel hle'] at this)

/-- A maximum over a list, cast to `ℝ` and scaled by `n ≥ 0`, stays below `z ≥ 0` when every
entry does. -/
theorem cast_foldr_max_mul_le {l : List ℕ} {g : ℕ → ℚ} {n z : ℝ} (hn : 0 ≤ n) (hz : 0 ≤ z)
    (h : ∀ m ∈ l, (g m : ℝ) * n ≤ z) :
    ((l.foldr (fun m acc => max (g m) acc) 0 : ℚ) : ℝ) * n ≤ z := by
  induction l with
  | nil => simpa using hz
  | cons m l ih =>
    rw [List.foldr_cons, Rat.cast_max, max_mul_of_nonneg _ _ hn]
    exact max_le (h m (by simp)) (ih fun m' hm' => h m' (by simp [hm']))

/-- A floor `(1 - i η)/(m + 1)` from `(m + 1) z > (1 - i η) n`. -/
theorem cast_floor_le {η : ℚ} {i m : ℕ} {n z : ℝ}
    (h : (1 - i * (η : ℝ)) * n < (m + 1 : ℕ) * z + (0 : ℕ)) :
    (((1 - η * i) / (m + 1) : ℚ) : ℝ) * n ≤ z := by
  push_cast at h ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- The tail scale `η = c - 17 a₀/6` of order `11`: the `i`-fold sums of `{0, r}` fill their
labels from `i η`. -/
def eta11 : ℚ := 67 / 220 - 17 / 6 * (327 / 5000)

/-- The floor of label `j r` from the multiple `(m + 1) z`, which misses `n` by the label
`(b - (m + 1) j) r`, filled from `max 2 (b - (m + 1) j) · η`. -/
def restTerm11 (b j m : ℕ) : ℚ :=
  (1 - eta11 * (max 2 ((b + 121 - (m + 1) * j) % 11) : ℕ)) / (m + 1)

/-- The best floor of label `j r` from the multiples `(m + 1) z`, `m < 11`. -/
def rest11 (b j : ℕ) : ℚ :=
  (List.range 11).foldr (fun m acc => max (restTerm11 b j m) acc) 0

/-- The window floor of label `j r`: `a₀` for `j ≤ 1`, and `c - 2·4/55` above the window. -/
def base11 (j : ℕ) : ℚ := if j ≤ 1 then 327 / 5000 else 67 / 220 - 8 / 55

/-- The floor of label `j r` with an extra floor `X j`. -/
def lam11 (b : ℕ) (X : ℕ → ℚ) (j : ℕ) : ℚ := max (base11 j) (max (X j) (rest11 b j))

/-- **Order `11` by floors.** With `B = {0, r}`, the targets in label `b' r` and the tails of
`iB` from `i η`, every label `j r` has members only above its floor `λ_j`, so
`11 P(c) ≤ ∑ (c - λ_j)₊`. -/
theorem eleven_sum {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {T : ℕ → ℕ} {r b : ZMod 11} {b' : ℕ} {X : ℕ → ℚ} (hP : StandingProfile U S P a)
    (ha : 327 / 5000 ≤ a) (ha' : a ≤ 4 / 55)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (67 / 220 - 2 * a))) (hr : r ≠ 0)
    (hb' : (b' : ZMod 11) * r = b) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod 11) ∈ ({0, r} : Finset (ZMod 11)))
    (htail : ∀ i : ℕ, 2 ≤ i → ∀ᶠ n : ℕ in U, ∀ y : ℕ,
      (y : ZMod 11) ∈ i • ({0, r} : Finset (ZMod 11)) → (i * (eta11 : ℝ)) * n ≤ y → y ∈ S n)
    (hX : ∀ j : ℕ, j < 11 → ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 11) = (j : ZMod 11) * r →
      (X j : ℝ) * n ≤ z)
    (hsum : ∑ j ∈ Finset.range 11, max 0 (67 / 220 - lam11 b' X j) < 3 / 5) :
    P (67 / 220) ≤ 3 / 55 := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hl := hP.le_atTop
  have hη : (eta11 : ℝ) = 67 / 220 - 17 / 6 * (327 / 5000) := by
    unfold eta11
    push_cast
    ring
  -- Floors from the tails of `iB`, `2 ≤ i ≤ 10`.
  have hfl : ∀ᶠ n : ℕ in U, ∀ i : ℕ, i ∈ Finset.Icc 2 10 → ∀ z ∈ S n, ∀ u ∈ S n, ∀ m : ℕ,
      b - m * (z : ZMod 11) - u ∈ i • ({0, r} : Finset (ZMod 11)) →
      (1 - (i : ℝ) * (eta11 : ℝ)) * n < m * z + u :=
    (Filter.eventually_all_finset _).mpr fun i hi =>
      floor_of_tail hP hb (htail i (Finset.mem_Icc.mp hi).1)
        (mul_nonneg (Nat.cast_nonneg i) (by rw [hη]; norm_num))
  have h121 : ((121 : ℕ) : ZMod 11) = 0 := (ZMod.natCast_eq_zero_iff 121 11).mpr (by norm_num)
  have hrest (j : ℕ) (hj : j < 11) : ∀ᶠ n : ℕ in U, ∀ z ∈ S n,
      (z : ZMod 11) = (j : ZMod 11) * r → ((rest11 b' j : ℚ) : ℝ) * n ≤ z := by
    filter_upwards [hfl] with n hn z hz hzl
    refine cast_foldr_max_mul_le (Nat.cast_nonneg n) (Nat.cast_nonneg z) fun m hm => ?_
    have hm11 := List.mem_range.mp hm
    have hmj : (m + 1) * j ≤ b' + 121 := by
      exact (Nat.mul_le_mul (show m + 1 ≤ 11 by omega) (show j ≤ 11 by omega)).trans
        (by omega)
    have hmem : b - ((m + 1 : ℕ) : ZMod 11) * z - ((0 : ℕ) : ZMod 11) ∈
        (max 2 ((b' + 121 - (m + 1) * j) % 11)) • ({0, r} : Finset (ZMod 11)) := by
      have heq : b - ((m + 1 : ℕ) : ZMod 11) * z - ((0 : ℕ) : ZMod 11) =
          (((b' + 121 - (m + 1) * j) % 11 : ℕ) : ZMod 11) * r := by
        rw [ZMod.natCast_mod, Nat.cast_sub hmj, Nat.cast_add b' 121, h121, hzl, ← hb']
        push_cast
        ring
      rw [heq]
      exact natCast_mul_mem_nsmul_pair r (le_max_right _ _)
    exact cast_floor_le (hn _ (Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le (by norm_num)
      (by omega)⟩) z hz 0 (S n).zero_mem (m + 1) hmem)
  have hconst (q : ℝ) : Tendsto (fun n : ℕ => q * n / n) U (𝓝 q) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hl (eventually_gt_atTop 0)] with n hn
      rw [mul_div_assoc, div_self (Nat.cast_ne_zero.mpr hn.ne'), mul_one])
  -- The labels `ℓ = j r` with `j = (ℓ r⁻¹).val`.
  have hj (ℓ : ZMod 11) : (((ℓ * r⁻¹).val : ℕ) : ZMod 11) * r = ℓ := by
    rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ (G₀ := ZMod 11) hr]
  have h2 : P (67 / 220) * ((11 : ℕ) : ℝ) ≤
      ∑ ℓ : ZMod 11, max (0 : ℝ) (67 / 220 - (lam11 b' X (ℓ * r⁻¹).val : ℝ)) := by
    refine (prefix_le_of_labels hP (fun n => ⌊(67 / 220 : ℝ) * n⌋₊)
      (tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by norm_num))))
      Finset.univ (Eventually.of_forall fun _ _ _ _ _ => Finset.mem_univ _)
      (fun ℓ n => max (if (ℓ * r⁻¹).val ≤ 1 then (leastPositive (S n) : ℝ) else T n)
        (max ((X (ℓ * r⁻¹).val : ℝ) * n) ((rest11 b' (ℓ * r⁻¹).val : ℝ) * n)))
      (fun ℓ => max (if (ℓ * r⁻¹).val ≤ 1 then a else 67 / 220 - 2 * a)
        (max (X (ℓ * r⁻¹).val : ℝ) (rest11 b' (ℓ * r⁻¹).val : ℝ))) ?_ ?_).trans
      (Finset.sum_le_sum fun ℓ _ => ?_)
    · intro ℓ
      refine tendsto_max_div ?_ (tendsto_max_div (hconst _) (hconst _))
      by_cases h : (ℓ * r⁻¹).val ≤ 1
      · simp only [h, ↓reduceIte]
        exact hP.scale
      · simp only [h, ↓reduceIte]
        exact hT
    · intro ℓ
      have hjl := ZMod.val_lt (ℓ * r⁻¹)
      filter_upwards [hlab, hX _ hjl, hrest _ hjl] with n hlabn hXn hrestn z hz h1 hzℓ
      have hzl : (z : ZMod 11) = (((ℓ * r⁻¹).val : ℕ) : ZMod 11) * r := hzℓ.trans (hj ℓ).symm
      refine max_le ?_ (max_le (hXn z hz hzl) (hrestn z hz hzl))
      by_cases h : (ℓ * r⁻¹).val ≤ 1
      · simp only [h, ↓reduceIte]
        exact_mod_cast (Nat.sInf_le ⟨h1, hz⟩ : leastPositive (S n) ≤ z)
      · simp only [h, ↓reduceIte]
        by_contra! hzT
        have hmem := hlabn z hz (by exact_mod_cast hzT.le)
        rw [hzℓ] at hmem
        rcases Finset.mem_insert.mp hmem with h0 | h0
        · exact h (by simp [h0])
        · rw [Finset.mem_singleton] at h0
          exact h (by rw [h0, mul_inv_cancel₀ hr, ZMod.val_one'' (by norm_num)])
    · refine max_le_max le_rfl (sub_le_sub_left ?_ _)
      simp only [lam11, Rat.cast_max]
      refine max_le_max ?_ le_rfl
      by_cases h : (ℓ * r⁻¹).val ≤ 1
      · simp only [base11, h, ↓reduceIte]
        push_cast
        linarith
      · simp only [base11, h, ↓reduceIte]
        push_cast
        linarith
  have hreindex : ∑ ℓ : ZMod 11, max (0 : ℝ) (67 / 220 - (lam11 b' X (ℓ * r⁻¹).val : ℝ)) =
      ∑ j ∈ Finset.range 11, max (0 : ℝ) (67 / 220 - (lam11 b' X j : ℝ)) := by
    rw [Fintype.sum_bijective (· * r⁻¹)
      (mul_left_injective₀ (inv_ne_zero hr)).bijective_of_finite
      (fun ℓ => max (0 : ℝ) (67 / 220 - (lam11 b' X (ℓ * r⁻¹).val : ℝ)))
      (fun j : ZMod 11 => max (0 : ℝ) (67 / 220 - (lam11 b' X j.val : ℝ))) fun _ => rfl]
    exact Fin.sum_univ_eq_sum_range (fun j => max (0 : ℝ) (67 / 220 - (lam11 b' X j : ℝ))) 11
  have hq := (Rat.cast_lt (K := ℝ)).mpr hsum
  rw [hreindex] at h2
  push_cast at hq h2
  linarith

/-- The targets of order `9` are multiples of `3`, which `6{0, r}` contains. -/
theorem nine : ∀ r b : ZMod 9, r ≠ 0 → 3 * b = 0 → b ∈ 6 • ({0, r} : Finset (ZMod 9)) := by
  decide +kernel

/-- **Order `11`.** The targets have label `b' r` with `7 ≤ b' ≤ 10`, and the floor sums stay
below `3/5`. For `b' = 10` either every member of label `3r` lies above `5n/18`, or one below
gives label `2r` the floor `1 - 2η - 5/9` through `z + 2 z₃`. -/
theorem eleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {T : ℕ → ℕ} {r b : ZMod 11} (hP : StandingProfile U S P a)
    (ha : 327 / 5000 ≤ a) (ha' : a ≤ 4 / 55)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (67 / 220 - 2 * a))) (hr : r ≠ 0)
    (hbB : b ∉ 6 • ({0, r} : Finset (ZMod 11))) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod 11) ∈ ({0, r} : Finset (ZMod 11)))
    (htail : ∀ i : ℕ, 2 ≤ i → ∀ᶠ n : ℕ in U, ∀ y : ℕ,
      (y : ZMod 11) ∈ i • ({0, r} : Finset (ZMod 11)) → (i * (eta11 : ℝ)) * n ≤ y → y ∈ S n) :
    P (67 / 220) ≤ 3 / 55 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hb' : (((b * r⁻¹).val : ℕ) : ZMod 11) * r = b := by
    rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ (G₀ := ZMod 11) hr]
  have hb7 : 7 ≤ (b * r⁻¹).val := by
    by_contra! h
    exact hbB (by rw [← hb']; exact natCast_mul_mem_nsmul_pair r (by omega))
  have hb11 := ZMod.val_lt (b * r⁻¹)
  generalize (b * r⁻¹).val = b' at hb' hb7 hb11
  have hX0 : ∀ j : ℕ, j < 11 → ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 11) = (j : ZMod 11) * r →
      (((fun _ => (0 : ℚ)) j : ℚ) : ℝ) * n ≤ z :=
    fun _ _ => Eventually.of_forall fun n z _ _ => by simp
  interval_cases b'
  · exact eleven_sum hP ha ha' hT hr hb' hb hlab htail hX0 (by decide +kernel)
  · exact eleven_sum hP ha ha' hT hr hb' hb hlab htail hX0 (by decide +kernel)
  · exact eleven_sum hP ha ha' hT hr hb' hb hlab htail hX0 (by decide +kernel)
  by_cases h3 : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 11) = ((3 : ℕ) : ZMod 11) * r →
      5 / 18 * (n : ℝ) ≤ z
  · -- Every member of label `3r` lies above `5n/18`.
    refine eleven_sum hP ha ha' hT hr hb' hb hlab htail
      (X := fun j => if j = 3 then 5 / 18 else 0) (fun j _ => ?_) (by decide +kernel)
    by_cases hj : j = 3
    · subst hj
      filter_upwards [h3] with n hn z hz hzl
      simpa using hn z hz hzl
    · exact Eventually.of_forall fun n z _ _ => by simp [hj]
  · -- A member `z₃ < 5n/18` of label `3r` gives label `2r` the floor `1 - 2η - 5/9`.
    have h3' := Ultrafilter.eventually_not.mpr h3
    have htail2 := floor_of_tail hP hb (htail 2 le_rfl)
      (mul_nonneg (Nat.cast_nonneg 2) (by unfold eta11; norm_num))
    refine eleven_sum hP ha ha' hT hr hb' hb hlab htail
      (X := fun j => if j = 2 then 1 - 2 * eta11 - 2 * (5 / 18) else 0) (fun j _ => ?_)
      (by decide +kernel)
    by_cases hj : j = 2
    · subst hj
      filter_upwards [h3', htail2] with n hn3 hn2 z hz hzl
      push Not at hn3
      obtain ⟨z₃, hz₃, hz₃l, hz₃lt⟩ := hn3
      have heq : b - ((1 : ℕ) : ZMod 11) * z - ((2 * z₃ : ℕ) : ZMod 11) =
          ((2 : ℕ) : ZMod 11) * r := by
        rw [← hb', Nat.cast_mul, hzl, hz₃l]
        push_cast
        ring
      have h := hn2 z hz (2 * z₃) (by simpa [smul_eq_mul] using (S n).nsmul_mem hz₃ 2) 1
        (by rw [heq]; exact natCast_mul_mem_nsmul_pair r le_rfl)
      show ((1 - 2 * eta11 - 2 * (5 / 18) : ℚ) : ℝ) * n ≤ z
      push_cast at h hz₃lt ⊢
      linarith
    · exact Eventually.of_forall fun n z _ _ => by simp [hj]

/-- **The sixfold bound.** -/
theorem sixfold : Sixfold := by
  intro U S P a hP h420 ha ha' hH
  by_contra! hviol
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  obtain ⟨e, T, b, w, B, he, he420, hlo6, hhi6, heven, h0B, hwB, hbB, hgrow, hT, hz, hfix⟩ :=
    exists_sixfoldIndex hP (leastPositive_actualPeriod hP ha0) h420 (by linarith) (by linarith)
      hviol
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
  -- The deficit `s = |B| a - e Z(t)` is below `(6|B| - e) a / 6`.
  have hs6 : 6 * ((B.card : ℝ) * a - e * windowMass P a (67 / 220 - 2 * a)) <
      (6 * (B.card : ℝ) - e) * a := by
    have := mul_lt_mul_of_pos_left hviol (show (0 : ℝ) < e by exact_mod_cast he)
    linarith
  have hd (d : ℕ) (hk : 6 * B.card = e + d) : 6 * (B.card : ℝ) - e = d := by
    have : ((6 * B.card : ℕ) : ℝ) = (e + d : ℕ) := by rw [hk]
    push_cast at this
    linarith
  rcases sixfold_orders he420 hlo6 hhi6 heven with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨hk, he17⟩ |
    ⟨hk, he16⟩ | ⟨hk, he27⟩
  · -- `e = 9`.
    obtain ⟨r, hr, rfl⟩ := exists_pair_zero h0B hk
    obtain ⟨n, hbn, hn⟩ := (hb.and h420).exists
    have h3 : ((3 * n : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ 9).mpr (by omega)
    push_cast at h3
    exact hbB (nine r b hr (by rw [← hbn]; exact h3))
  · -- `e = 11`.
    obtain ⟨r, hr, rfl⟩ := exists_pair_zero h0B hk
    rw [hk] at hs6
    have hη : (eta11 : ℝ) = 67 / 220 - 17 / 6 * (327 / 5000) := by
      unfold eta11
      push_cast
      ring
    refine absurd hH (not_lt.mpr (eleven hP ha ha' hT hr hbB hb hlab fun i hi => ?_))
    have hm1 : (1 : ℝ) ≤ ((i / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i / 2 by omega)
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have h := pair_tail he hl hT hP.scale hz hfix4 (m := i / 2) (q := i % 2)
      (H₀ := i * (eta11 : ℝ)) ?_ ?_
    · rwa [Nat.div_add_mod] at h
    · rw [hk]
      push_cast at hs6 ⊢
      have hpos : 0 ≤ a - 2 * (2 * a - 11 * windowMass P a (67 / 220 - 2 * a)) := by linarith
      have := mul_le_mul_of_nonneg_right hm1 hpos
      linarith
    · rw [Nat.div_add_mod, hk]
      push_cast at hs6 ⊢
      refine mul_lt_mul_of_pos_left ?_ hi0
      rw [hη]
      linarith
  · -- `6|B| = e + 1`, `e ≥ 17`.
    have hs : 6 * ((B.card : ℝ) * a - e * windowMass P a (67 / 220 - 2 * a)) < a := by
      have := hd 1 hk
      push_cast at this
      rw [this, one_mul] at hs6
      exact hs6
    have h6 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 6 • B →
        (1 - 15649 / 55000 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 3) (q := 0)
        (H₀ := 1 - 15649 / 55000) (by push_cast; linarith)
        (by push_cast; linarith)
    have h5 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 5 • B →
        (1 - 67 / 220 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 2) (q := 1)
        (H₀ := 1 - 67 / 220) (by push_cast; linarith)
        (by push_cast; linarith)
    have hcap := prefix_le_window hP hT hlab ha0.le (y := 7 / 44) (by linarith) (by linarith)
    have hL6 := layer_le_card hP hb h6 (l := 7 / 44) (m := 15649 / 55000) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    have hL5 := layer_le_card hP hb h5 (l := 15649 / 55000) (m := 67 / 220) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    rw [card_filter_sub_notMem] at hL6 hL5
    have hg6 := hgrow 6 le_rfl (by norm_num)
    have hg5 := hgrow 5 (by norm_num) (by norm_num)
    have c1 := le_of_mul_card_le hcap (α := 1 / 6) (β := 1 / 6) (e₀ := 17)
      (by have : ((6 * B.card : ℕ) : ℝ) = (e + 1 : ℕ) := by rw [hk]
          push_cast at this; linarith) (by norm_num) he17 (by norm_num) (by linarith)
    have c2 := le_of_mul_card_le hL6 (α := 0) (β := 4) (e₀ := 17)
      (by have : e - (6 • B).card ≤ 4 := by omega
          have h' : ((e - (6 • B).card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast this
          linarith) (by norm_num) he17 (by norm_num) (by norm_num)
    have c3 := le_of_mul_card_le hL5 (α := 1 / 6) (β := 19 / 6) (e₀ := 17)
      (by have : 6 * (e - (5 • B).card) ≤ e + 19 := by omega
          have h' : ((6 * (e - (5 • B).card) : ℕ) : ℝ) ≤ (e + 19 : ℕ) := by exact_mod_cast this
          push_cast at h'; linarith) (by norm_num) he17 (by norm_num) (by norm_num)
    push_cast at c1 c2 c3
    linarith
  · -- `6|B| = e + 2`, `e ≥ 16`.
    have hs : 6 * ((B.card : ℝ) * a - e * windowMass P a (67 / 220 - 2 * a)) < 2 * a := by
      have := hd 2 hk
      push_cast at this
      rw [this] at hs6
      exact hs6
    have h6 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 6 • B →
        (1 - 3013 / 13750 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 3) (q := 0)
        (H₀ := 1 - 3013 / 13750) (by push_cast; linarith)
        (by push_cast; linarith)
    have h6' : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (6 • B).erase (6 • w) →
        (1 - 13251 / 55000 : ℝ) * n ≤ y → y ∈ S n :=
      worst_tail he hl hwB hT hP.scale hz hfix5 (by linarith) (h := 6)
        (H₀ := 1 - 13251 / 55000) (by norm_num)
        (by push_cast; linarith)
    have h5 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 5 • B →
        (1 - 67 / 220 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 2) (q := 1)
        (H₀ := 1 - 67 / 220) (by push_cast; linarith)
        (by push_cast; linarith)
    have hcap := prefix_le_window hP hT hlab ha0.le (y := 7 / 44) (by linarith) (by linarith)
    have hL6 := layer_le_card hP hb h6 (l := 7 / 44) (m := 3013 / 13750) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    have hL6' := layer_le_card hP hb h6' (l := 3013 / 13750) (m := 13251 / 55000) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    have hL5 := layer_le_card hP hb h5 (l := 13251 / 55000) (m := 67 / 220) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    rw [card_filter_sub_notMem] at hL6 hL6' hL5
    rw [Finset.card_erase_of_mem (Finset.nsmul_mem_nsmul hwB)] at hL6'
    have hg6 := hgrow 6 le_rfl (by norm_num)
    have hg5 := hgrow 5 (by norm_num) (by norm_num)
    have c1 := le_of_mul_card_le hcap (α := 1 / 6) (β := 1 / 3) (e₀ := 16)
      (by have : ((6 * B.card : ℕ) : ℝ) = (e + 2 : ℕ) := by rw [hk]
          push_cast at this; linarith) (by norm_num) he16 (by norm_num) (by linarith)
    have c2 := le_of_mul_card_le hL6 (α := 0) (β := 3) (e₀ := 16)
      (by have : e - (6 • B).card ≤ 3 := by omega
          have h' : ((e - (6 • B).card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast this
          linarith) (by norm_num) he16 (by norm_num) (by norm_num)
    have c3 := le_of_mul_card_le hL6' (α := 0) (β := 4) (e₀ := 16)
      (by have : e - ((6 • B).card - 1) ≤ 4 := by omega
          have h' : ((e - ((6 • B).card - 1) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast this
          linarith) (by norm_num) he16 (by norm_num) (by norm_num)
    have c4 := le_of_mul_card_le hL5 (α := 1 / 6) (β := 14 / 6) (e₀ := 16)
      (by have : 6 * (e - (5 • B).card) ≤ e + 14 := by omega
          have h' : ((6 * (e - (5 • B).card) : ℕ) : ℝ) ≤ (e + 14 : ℕ) := by exact_mod_cast this
          push_cast at h'; linarith) (by norm_num) he16 (by norm_num) (by norm_num)
    push_cast at c1 c2 c3 c4
    linarith
  · -- `6|B| = e + 3`, `e ≥ 27`.
    have hs : 6 * ((B.card : ℝ) * a - e * windowMass P a (67 / 220 - 2 * a)) < 3 * a := by
      have := hd 3 hk
      push_cast at this
      rw [this] at hs6
      exact hs6
    have h6' : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (6 • B).erase (6 • w) →
        (1 - 20507 / 110000 : ℝ) * n ≤ y → y ∈ S n :=
      worst_tail he hl hwB hT hP.scale hz hfix5 (by linarith) (h := 6)
        (H₀ := 1 - 20507 / 110000) (by norm_num)
        (by push_cast; linarith)
    have h5' : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (5 • B).erase (5 • w) →
        (1 - 67 / 220 : ℝ) * n ≤ y → y ∈ S n :=
      worst_tail he hl hwB hT hP.scale hz hfix5 (by linarith) (h := 5)
        (H₀ := 1 - 67 / 220) (by norm_num)
        (by push_cast; linarith)
    have hP6 := prefix_le_card hP hb h6' ha0.le (m := 20507 / 110000) (by linarith)
      (by norm_num) le_rfl
    have hL5 := layer_le_card hP hb h5' (l := 20507 / 110000) (m := 67 / 220) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    rw [card_filter_sub_notMem] at hP6 hL5
    rw [Finset.card_erase_of_mem (Finset.nsmul_mem_nsmul hwB)] at hP6 hL5
    have hg6 := hgrow 6 le_rfl (by norm_num)
    have hg5 := hgrow 5 (by norm_num) (by norm_num)
    have c1 := le_of_mul_card_le hP6 (α := 0) (β := 3) (e₀ := 27)
      (by have : e - ((6 • B).card - 1) ≤ 3 := by omega
          have h' : ((e - ((6 • B).card - 1) : ℕ) : ℝ) ≤ 3 := by exact_mod_cast this
          linarith) (by norm_num) he27 (by norm_num) (by linarith)
    have c2 := le_of_mul_card_le hL5 (α := 1 / 6) (β := 15 / 6) (e₀ := 27)
      (by have : 6 * (e - ((5 • B).card - 1)) ≤ e + 15 := by omega
          have h' : ((6 * (e - ((5 • B).card - 1)) : ℕ) : ℝ) ≤ (e + 15 : ℕ) := by
            exact_mod_cast this
          push_cast at h'; linarith) (by norm_num) he27 (by norm_num) (by norm_num)
    push_cast at c1 c2
    linarith

end Erdos361.A1
