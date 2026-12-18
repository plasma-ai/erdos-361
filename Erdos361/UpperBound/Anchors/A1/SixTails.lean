module

public import Erdos361.UpperBound.Shared.Scaled
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sixfold tails of anchor A1

Physical tails from the last window `W(T) = (T - x_n, T]`. Each label `r` of the projection `B`
has `d_r` holes among its `φ = x_n / e` positions in the window, and `D = ∑ d_r` holes in all.
Two labels with at most `D' < φ` holes between them give a run of their sum label of step `e`
and length `2(φ - D' - 1)`, and a label with at most `D` holes has a member by
`T - x_n + e(D + 1)`. Runs add, and a run of a full period fills the tail of its label.

Let `w` have the most holes. A word of `h ≥ 2` labels of `B` with sum other than `h w` has a pair
of different labels, or of one label other than `w`, with at most `D` holes. With the remaining
`h - 2` labels it gives a tail by `h(t - a) + (h - 1)s` in the limit, where `e D / n → s`. A word
of `m` pairs, each with at most `2D` holes, and `q` single labels gives a tail by
`(2m + q)(t - a + s)` once the `m` pairs cover a period. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A1

open Shared

/-- The step-`e` run of length `L` from `W`: every `W + e g` with `g ≤ L` is a member of `S`. -/
def FilledRun (S : AddSubmonoid ℕ) (e : ℕ) (W : ℤ) (L : ℕ) : Prop :=
  ∀ g ≤ L, ∃ z ∈ S, (z : ℤ) = W + e * g

/-- The label `ℓ` modulo `e` has a run of length `L` from some `W ≤ V`. -/
def LabelRun (S : AddSubmonoid ℕ) (e : ℕ) (ℓ : ZMod e) (V : ℤ) (L : ℕ) : Prop :=
  ∃ W : ℤ, (W : ZMod e) = ℓ ∧ W ≤ V ∧ FilledRun S e W L

/-- Runs add. -/
theorem LabelRun.add {S : AddSubmonoid ℕ} {e : ℕ} {ℓ ℓ' : ZMod e} {V V' : ℤ} {L L' : ℕ}
    (h : LabelRun S e ℓ V L) (h' : LabelRun S e ℓ' V' L') :
    LabelRun S e (ℓ + ℓ') (V + V') (L + L') := by
  obtain ⟨W, hW, hWV, hrun⟩ := h
  obtain ⟨W', hW', hWV', hrun'⟩ := h'
  refine ⟨W + W', by push_cast; rw [hW, hW'], by linarith, fun g hg => ?_⟩
  obtain ⟨z, hz, hze⟩ := hrun (min g L) (min_le_right _ _)
  obtain ⟨z', hz', hze'⟩ := hrun' (g - min g L) (by omega)
  refine ⟨z + z', (S.add_mem hz hz'), ?_⟩
  have hsplit : min g L + (g - min g L) = g := by omega
  have hsplit' : ((min g L : ℕ) : ℤ) + ((g - min g L : ℕ) : ℤ) = g := by exact_mod_cast hsplit
  push_cast
  linear_combination hze + hze' + (e : ℤ) * hsplit'

/-- A run of a full period fills the tail of its label, by padding with `x = e (x / e)`. -/
theorem LabelRun.mem {S : AddSubmonoid ℕ} {x e : ℕ} {ℓ : ZMod e} {V : ℤ} {L : ℕ}
    (h : LabelRun S e ℓ V L) (hx : x ∈ S) (hx₀ : 0 < x) (he : 0 < e) (hex : e ∣ x)
    (hL : x / e ≤ L + 1) {z : ℕ} (hz : (z : ZMod e) = ℓ) (hzV : V ≤ z) : z ∈ S := by
  obtain ⟨W, hW, hWV, hrun⟩ := h
  have hφ : 0 < x / e := Nat.div_pos (Nat.le_of_dvd hx₀ hex) he
  refine mem_of_run hx (Nat.mul_div_cancel' hex) hφ he (D := 0) (fun r hr => ?_) ?_
    (by simpa using hWV.trans hzV)
  · simpa using hrun r (by omega)
  · rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, hz, hW]

/-- The empty word has the run `{0}`. -/
theorem labelRun_zero (S : AddSubmonoid ℕ) (e : ℕ) : LabelRun S e 0 0 0 :=
  ⟨0, by simp, le_rfl, fun g hg => ⟨0, S.zero_mem, by simp [show g = 0 by omega]⟩⟩

/-- Runs of the labels of `A` give runs of the labels of `A + A'`. -/
theorem labelRun_add_mem {S : AddSubmonoid ℕ} {e : ℕ} {A A' : Finset (ZMod e)} {V V' : ℤ}
    {L L' : ℕ} (hA : ∀ ℓ ∈ A, LabelRun S e ℓ V L) (hA' : ∀ ℓ ∈ A', LabelRun S e ℓ V' L') :
    ∀ ℓ ∈ A + A', LabelRun S e ℓ (V + V') (L + L') := by
  intro ℓ hℓ
  obtain ⟨ℓ₁, h₁, ℓ₂, h₂, rfl⟩ := Finset.mem_add.mp hℓ
  exact (hA ℓ₁ h₁).add (hA' ℓ₂ h₂)

/-- Runs of the labels of `A` give runs of the labels of `j A`. -/
theorem labelRun_nsmul_mem {S : AddSubmonoid ℕ} {e : ℕ} {A : Finset (ZMod e)} {V : ℤ} {L : ℕ}
    (hA : ∀ ℓ ∈ A, LabelRun S e ℓ V L) (j : ℕ) : ∀ ℓ ∈ j • A, LabelRun S e ℓ (j * V) (j * L) := by
  induction j with
  | zero =>
    intro ℓ hℓ
    rw [zero_nsmul, Finset.mem_zero] at hℓ
    subst hℓ
    simpa using labelRun_zero S e
  | succ j ih =>
    rw [succ_nsmul, show (((j + 1 : ℕ) : ℤ)) * V = j * V + V by push_cast; ring,
      show (j + 1) * L = j * L + L by ring]
    exact labelRun_add_mem ih hA

/-- **A pair of window labels.** Two labels of `W(T)` with at most `D < x / e` holes between
them give a run of their sum of length `2(x / e - D - 1)` from at most `2(T - x) + e(D + 2)`. -/
theorem labelRun_pair {S : AddSubmonoid ℕ} {x e T D : ℕ} {α β : ZMod e} (he : 0 < e)
    (hex : e ∣ x) (hD : D < x / e)
    (hholes : windowHoles S x e T α + windowHoles S x e T β ≤ D) :
    LabelRun S e (α + β) (2 * ((T : ℤ) - x) + e * (D + 2)) (2 * (x / e - D - 1)) := by
  classical
  obtain ⟨w, hw⟩ := exists_windowStart he T x α
  obtain ⟨v, hv⟩ := exists_windowStart he T x β
  let φ := x / e
  let G (w : ℤ) := (Finset.range φ).filter (fun g : ℕ => ∃ z ∈ S, (z : ℤ) = w + e * g)
  have hG (w : ℤ) : G w ⊆ Finset.range φ := Finset.filter_subset _ _
  have hc {r : ZMod e} {w : ℤ}
      (hw : ((w : ℤ) : ZMod e) = r ∧ (T : ℤ) - x < w ∧ w ≤ (T : ℤ) - x + e) :
      φ - (G w).card ≤ windowHoles S x e T r := by
    apply Nat.sub_le_sub_left ?_ _
    exact card_windowFiber_le he hex hw fun g hg hg' =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, hg'⟩
  have hH : φ - (G w).card + (φ - (G v).card) ≤ D := (add_le_add (hc hw) (hc hv)).trans hholes
  refine ⟨w + v + e * D, ?_, ?_, fun g hg => ?_⟩
  · push_cast
    rw [hw.1, hv.1, ZMod.natCast_self, zero_mul, add_zero]
  · have he' : (0 : ℤ) ≤ e := by positivity
    nlinarith [hw.2.2, hv.2.2]
  · obtain ⟨i, hi, j, hj, hij⟩ := exists_add_eq_of_holes (g := D + g) (hG w) (hG v)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨y, hy, hye⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨y', hy', hye'⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨y + y', S.add_mem hy hy', ?_⟩
    have hsum : (i : ℤ) + j = (D : ℤ) + g := by exact_mod_cast hij
    push_cast
    linear_combination hye + hye' + (e : ℤ) * hsum

/-- **A single window label.** A label of `W(T)` with at most `d < x / e` holes has a member by
`T - x + e(d + 1)`. -/
theorem labelRun_single {S : AddSubmonoid ℕ} {x e T d : ℕ} {α : ZMod e} (he : 0 < e)
    (hex : e ∣ x) (hd : d < x / e) (hholes : windowHoles S x e T α ≤ d) :
    LabelRun S e α ((T : ℤ) - x + e * (d + 1)) 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_windowStart he T x α
  let φ := x / e
  let G := (Finset.range φ).filter (fun g : ℕ => ∃ z ∈ S, (z : ℤ) = w + e * g)
  have hc : φ - G.card ≤ windowHoles S x e T α := by
    apply Nat.sub_le_sub_left ?_ _
    exact card_windowFiber_le he hex hw fun g hg hg' =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, hg'⟩
  -- Some offset `g ≤ d` of the label is occupied.
  obtain ⟨g, hgG, hgd⟩ : ∃ g ∈ G, g ≤ d := by
    by_contra! hnone
    have hsub : G ⊆ Finset.Ioo d φ := fun g hg => Finset.mem_Ioo.mpr
      ⟨hnone g hg, Finset.mem_range.mp (Finset.mem_filter.mp hg).1⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Ioo] at this
    omega
  obtain ⟨y, hy, hye⟩ := (Finset.mem_filter.mp hgG).2
  refine ⟨w + e * g, ?_, ?_, fun g' hg' => ⟨y, hy, ?_⟩⟩
  · push_cast
    rw [hw.1, ZMod.natCast_self, zero_mul, add_zero]
  · have hg' : (g : ℤ) ≤ d := by exact_mod_cast hgd
    have he' : (0 : ℤ) ≤ e := by positivity
    nlinarith [hw.2.2]
  · rw [show g' = 0 by omega]
    simpa using hye

/-- **Words avoiding the most deficient label.** A word of `h ≥ 2` labels of `B` with sum other
than `h w` splits as a pair of different labels, or of one label other than `w` twice, and
`h - 2` more labels. -/
theorem exists_goodPair {e : ℕ} {B : Finset (ZMod e)} {w : ZMod e} (hw : w ∈ B) {h : ℕ}
    (hh : 2 ≤ h) {ℓ : ZMod e} (hℓ : ℓ ∈ h • B) (hne : ℓ ≠ h • w) :
    ∃ α ∈ B, ∃ β ∈ B, (α ≠ β ∨ α ≠ w) ∧ ℓ - (α + β) ∈ (h - 2) • B := by
  induction h, hh using Nat.le_induction generalizing ℓ with
  | base =>
    rw [two_nsmul] at hℓ
    obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp hℓ
    refine ⟨α, hα, β, hβ, ?_, by simp⟩
    by_contra! hαβ
    obtain ⟨rfl, rfl⟩ := hαβ
    exact hne (two_nsmul α).symm
  | succ h hh ih =>
    rw [succ_nsmul] at hℓ
    obtain ⟨ℓ', hℓ', r, hr, rfl⟩ := Finset.mem_add.mp hℓ
    by_cases hw' : ℓ' = h • w
    · subst hw'
      have hrw : r ≠ w := fun hrw => hne (by rw [hrw, succ_nsmul])
      refine ⟨w, hw, r, hr, Or.inl (Ne.symm hrw), ?_⟩
      have heq : h • w + r - (w + r) = (h - 1) • w := by
        conv_lhs => rw [show h = h - 1 + 1 by omega, succ_nsmul]
        abel
      rw [heq, show h + 1 - 2 = h - 1 by omega]
      exact Finset.nsmul_mem_nsmul hw
    · obtain ⟨α, hα, β, hβ, hgood, hrest⟩ := ih hℓ' hw'
      refine ⟨α, hα, β, hβ, hgood, ?_⟩
      rw [show h + 1 - 2 = h - 2 + 1 by omega, succ_nsmul,
        show ℓ' + r - (α + β) = (ℓ' - (α + β)) + r by abel]
      exact Finset.add_mem_add hrest hr

/-- A good pair has at most all the holes of `B` between its labels. -/
theorem holes_pair_le {e : ℕ} {B : Finset (ZMod e)} {f : ZMod e → ℕ} {w α β : ZMod e}
    (hw : ∀ r ∈ B, f r ≤ f w) (hwB : w ∈ B) (hα : α ∈ B) (hβ : β ∈ B) (hgood : α ≠ β ∨ α ≠ w) :
    f α + f β ≤ ∑ r ∈ B, f r := by
  classical
  rcases hgood with hne | hne
  · rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset hα (Finset.singleton_subset_iff.mpr hβ))
  · calc f α + f β ≤ f α + f w := Nat.add_le_add_left (hw β hβ) _
      _ = ∑ r ∈ {α, w}, f r := (Finset.sum_pair hne).symm
      _ ≤ ∑ r ∈ B, f r :=
        Finset.sum_le_sum_of_subset (Finset.insert_subset hα (Finset.singleton_subset_iff.mpr hwB))

/-- `2m` copies of `B` are `m` copies of `B + B`. -/
theorem two_mul_nsmul {e : ℕ} (B : Finset (ZMod e)) (m : ℕ) : (2 * m) • B = m • (B + B) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by ring, add_nsmul, ih, two_nsmul, succ_nsmul]

/-- With `e D / n → s`, the holes `D` of `B` satisfy `e D / n → |B| a - e z`. -/
theorem tendsto_holes {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x T : ℕ → ℕ} {a z : ℝ}
    {e : ℕ} {B : Finset (ZMod e)} (he : 0 < e)
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hB : ∀ᶠ n : ℕ in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B) :
    Tendsto (fun n => (e : ℝ) * ((∑ r ∈ B, windowHoles (S n) (x n) e (T n) r : ℕ) : ℝ) / n) U
      (𝓝 (B.card * a - e * z)) := by
  refine ((hx.const_mul (B.card : ℝ)).sub (hz.const_mul (e : ℝ))).congr' ?_
  filter_upwards [hB] with n hn
  obtain ⟨hx0, hxS, hdvd, himg⟩ := hn
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hsum := sum_windowHoles (T := T n) hxS hx0 he hdvd
  rw [himg] at hsum
  rw [Nat.cast_sum, hsum, Nat.cast_div hdvd he']
  field_simp

/-- **Tails from runs.** If eventually every label of `A` has a run of a full period from at
most `V n`, with `V n / n → H < H₀`, then eventually every `y ≥ H₀ n` of a label of `A` is in
`S n`. -/
theorem tail_of_runs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x : ℕ → ℕ} {e : ℕ}
    {A : Finset (ZMod e)} {V : ℕ → ℤ} {L : ℕ → ℕ} {H H₀ : ℝ} (he : 0 < e)
    (hruns : ∀ᶠ n : ℕ in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧ x n / e ≤ L n + 1 ∧
      ∀ ℓ ∈ A, LabelRun (S n) e ℓ (V n) (L n))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 H)) (hH : H < H₀)
    (hl : (U : Filter ℕ) ≤ atTop) :
    ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ A → H₀ * n ≤ y → y ∈ S n := by
  filter_upwards [hruns, hV.eventually (gt_mem_nhds hH), hl (eventually_gt_atTop 0)]
    with n hn hVn hn0 y hy hyH
  obtain ⟨hx0, hxS, hdvd, hL, hrun⟩ := hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ hn'] at hVn
  exact (hrun _ hy).mem hxS hx0 he hdvd hL rfl (by exact_mod_cast (hVn.trans_le hyH).le)

/-- The start `p (T - x) + q e D + r e` of a run, over `n`, tends to `p (t - a) + q s`. -/
theorem tendsto_runStart {U : Ultrafilter ℕ} {x T D : ℕ → ℕ} {a t s : ℝ} {e : ℕ}
    (hl : (U : Filter ℕ) ≤ atTop) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 s)) (p q r : ℝ) :
    Tendsto (fun n => (p * ((T n : ℝ) - x n) + q * (e * D n) + r * e) / n) U
      (𝓝 (p * (t - a) + q * s)) := by
  have he : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have hlim := (((hT.sub hx).const_mul p).add (hD.const_mul q)).add (he.const_mul r)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr fun n => ?_
  ring

/-- Two quantities over `n` with limits `α < β` compare eventually. -/
theorem eventually_lt_of_tendsto {U : Ultrafilter ℕ} {f g : ℕ → ℝ} {α β : ℝ}
    (hl : (U : Filter ℕ) ≤ atTop) (hf : Tendsto (fun n => f n / n) U (𝓝 α))
    (hg : Tendsto (fun n => g n / n) U (𝓝 β)) (h : α < β) : ∀ᶠ n : ℕ in U, f n < g n := by
  filter_upwards [(hg.sub hf).eventually (lt_mem_nhds (sub_pos.mpr h)),
    hl (eventually_gt_atTop 0)] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [← sub_div, lt_div_iff₀ hn', zero_mul, sub_pos] at hn
  exact hn

/-- **Tails avoiding the most deficient label.** Let `w` have the most holes of `B` in the
window, and `s = |B| a - e z < a/2`. For `h ≥ 2` every label of `hB` other than `h w` has a tail
from `H₀ n` for each `H₀ > h(t - a) + (h - 1)s`. -/
theorem worst_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x T : ℕ → ℕ} {a t z : ℝ}
    {e : ℕ} {B : Finset (ZMod e)} {w : ZMod e} (he : 0 < e) (hl : (U : Filter ℕ) ≤ atTop)
    (hwB : w ∈ B) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n : ℕ in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B ∧
      ∀ r ∈ B, windowHoles (S n) (x n) e (T n) r ≤ windowHoles (S n) (x n) e (T n) w)
    (hs : 2 * (B.card * a - e * z) < a) {h : ℕ} (hh : 2 ≤ h) {H₀ : ℝ}
    (hH : h * (t - a) + (h - 1) * (B.card * a - e * z) < H₀) :
    ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (h • B).erase (h • w) → H₀ * n ≤ y → y ∈ S n := by
  set s := (B.card : ℝ) * a - e * z
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℕ, D = fun n => ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r :=
    ⟨_, rfl⟩
  have hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 s) := hDdef ▸
    tendsto_holes he hx hz (hfix.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩)
  -- Eventually `2 e D + e < x`, so a pair with at most `D` holes covers a period.
  have hcov := eventually_lt_of_tendsto hl (tendsto_runStart hl hT hx hD 0 2 1) hx
    (by linarith)
  have hstart := tendsto_runStart hl hT hx hD h (h - 1) h
  refine tail_of_runs (x := x) he (V := fun n => 2 * ((T n : ℤ) - x n) + e * (D n + 2) +
      ((h - 2 : ℕ) : ℤ) * ((T n : ℤ) - x n + e * (D n + 1)))
    (L := fun n => 2 * (x n / e - D n - 1) + (h - 2) * 0) ?_ (hstart.congr fun n => ?_) hH hl
  · filter_upwards [hfix, hcov] with n hn hc
    obtain ⟨hx0, hxS, hdvd, -, hw⟩ := hn
    have hφ : e * (2 * D n + 1) < e * (x n / e) := by
      rw [Nat.mul_div_cancel' hdvd]
      have : ((e * (2 * D n + 1) : ℕ) : ℝ) < x n := by push_cast; linarith
      exact_mod_cast this
    have hφ' := Nat.lt_of_mul_lt_mul_left hφ
    refine ⟨hx0, hxS, hdvd, by omega, fun ℓ hℓ => ?_⟩
    obtain ⟨hne, hℓ⟩ := Finset.mem_erase.mp hℓ
    obtain ⟨α, hα, β, hβ, hgood, hrest⟩ := exists_goodPair hwB hh hℓ hne
    have hDn : D n = ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r := by rw [hDdef]
    have hpair := labelRun_pair he hdvd (by omega)
      (hDn ▸ holes_pair_le hw hwB hα hβ hgood)
    have hsingle : ∀ r ∈ B, LabelRun (S n) e r ((T n : ℤ) - x n + e * (D n + 1)) 0 :=
      fun r hr => labelRun_single he hdvd (by omega)
        (hDn ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr)
    have := hpair.add (labelRun_nsmul_mem hsingle (h - 2) _ hrest)
    rwa [add_sub_cancel] at this
  · push_cast [Nat.cast_sub hh]
    ring

/-- **Tails of pairs.** With `s = |B| a - e z` and `a < 2m(a - 2s)`, every label of `(2m + q)B`
has a tail from `H₀ n` for each `H₀ > (2m + q)(t - a + s)`. -/
theorem pair_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x T : ℕ → ℕ} {a t z : ℝ}
    {e : ℕ} {B : Finset (ZMod e)} (he : 0 < e) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n : ℕ in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    {m q : ℕ} (hm : a < 2 * m * (a - 2 * (B.card * a - e * z))) {H₀ : ℝ}
    (hH : (2 * m + q : ℕ) * (t - a + (B.card * a - e * z)) < H₀) :
    ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (2 * m + q) • B → H₀ * n ≤ y → y ∈ S n := by
  set s := (B.card : ℝ) * a - e * z
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℕ, D = fun n => ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r :=
    ⟨_, rfl⟩
  have hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 s) :=
    hDdef ▸ tendsto_holes he hx hz hfix
  -- Eventually the `m` pairs, each with at most `2D` holes, cover a period.
  have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have hf : Tendsto (fun n => ((x n : ℝ) + 4 * m * (e * D n) + 2 * m * e) / n) U
      (𝓝 (a + 4 * m * s)) := by
    have := (hx.add (hD.const_mul (4 * m : ℝ))).add (he0.const_mul (2 * m : ℝ))
    rw [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    ring
  have hcov := eventually_lt_of_tendsto hl hf (hx.const_mul (2 * m : ℝ) |>.congr
      fun n => (mul_div_assoc _ _ _).symm) (by linarith)
  have hstart := tendsto_runStart hl hT hx hD (2 * m + q : ℕ) (2 * m + q : ℕ) (2 * m + q : ℕ)
  refine tail_of_runs (x := x) he
    (V := fun n => (m : ℤ) * (2 * ((T n : ℤ) - x n) + e * (2 * D n + 2)) +
      q * ((T n : ℤ) - x n + e * (D n + 1)))
    (L := fun n => m * (2 * (x n / e - 2 * D n - 1)) + q * 0) ?_ (hstart.congr fun n => ?_)
    (by rw [← mul_add]; exact hH) hl
  · filter_upwards [hfix, hcov] with n hn hc
    obtain ⟨hx0, hxS, hdvd, -⟩ := hn
    have hDn : D n = ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r := by rw [hDdef]
    obtain ⟨φ, hφ⟩ : ∃ φ, x n = e * φ := ⟨x n / e, (Nat.mul_div_cancel' hdvd).symm⟩
    have hφe : x n / e = φ := by rw [hφ, Nat.mul_div_cancel_left _ he]
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hc' : (e : ℝ) * (φ + 4 * m * D n + 2 * m) < e * (2 * m * φ) := by
      rw [hφ] at hc
      push_cast at hc
      linarith
    have hc'' : φ + 4 * m * D n + 2 * m < 2 * m * φ := by
      exact_mod_cast lt_of_mul_lt_mul_left hc' he'.le
    have hm1 : 1 ≤ m := by
      by_contra! h0
      simp only [Nat.lt_one_iff.mp h0] at hc''
      omega
    have h2D : 2 * D n + 1 ≤ φ := by nlinarith
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h2D
    refine ⟨hx0, hxS, hdvd, ?_, fun ℓ hℓ => ?_⟩
    · rw [hφe, show φ - 2 * D n - 1 = u by omega]
      subst hu
      nlinarith
    · rw [add_nsmul, two_mul_nsmul] at hℓ
      have hpair : ∀ ℓ ∈ B + B, LabelRun (S n) e ℓ (2 * ((T n : ℤ) - x n) + e * (2 * D n + 2))
          (2 * (x n / e - 2 * D n - 1)) := by
        intro ℓ hℓ
        obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp hℓ
        exact_mod_cast labelRun_pair (D := 2 * D n) he hdvd (by omega)
          (by have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα (f := fun r =>
                windowHoles (S n) (x n) e (T n) r)
              have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hβ (f := fun r =>
                windowHoles (S n) (x n) e (T n) r)
              rw [hDn]
              omega)
      have hsingle : ∀ r ∈ B, LabelRun (S n) e r ((T n : ℤ) - x n + e * (D n + 1)) 0 :=
        fun r hr => labelRun_single he hdvd (by omega)
          (hDn ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr)
      exact labelRun_add_mem (labelRun_nsmul_mem hpair m) (labelRun_nsmul_mem hsingle q) ℓ hℓ
  · push_cast
    ring

end Erdos361.A1
