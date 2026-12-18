module

public import Erdos361.UpperBound.Anchors.A1.SixTails
public import Erdos361.UpperBound.Shared.Scaled
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row 3: tails of good pairs

The support cases of the caps of range C (`Certificates.Row3Caps.supports`) have excess
`δ = |B| - e β` above `1/2`, where `A1.worst_tail` needs `s < a/2` and `A1.pair_tail` needs
`2m(a - 2s) > a`. With `w` the label of `B` with the most holes, a pair `α ≠ w`, `β` of `B` has at
most `D` holes between them (`A1.holes_pair_le`), so its run has length `2(x/e - D - 1)`, and
`k` such pairs cover a period once `2k(a - s) > a`. With `r - 2k` single labels they fill every
label of `k (B \ {w}) + (r - k) B` from `r(t - a) + (r - k)s`.

A good pair with `D < x/e` holes also meets every class modulo `x` of its sum label, each by
`2T - x + e(D + 2)` (`classRun_pair`): offsets `i, j` of the two labels reach every residue `ρ`
modulo `x/e`, as `i + j = ρ` when `ρ ≥ D` (`exists_add_eq_of_holes`) and as `i + j ≡ ρ` with
`i + j < x/e + D` otherwise, by pigeonhole. With `r - 2` single labels, every label of
`(B \ {w}) + (r - 1) B` is filled from `r(t - a) + a + (r - 1)s` when `s < a` (`class_tail`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A1

/-- **Tails of good pairs.** Let `w` have the most holes of `B` in the window, `s = |B| a - e z`
and `2k(a - s) > a`. For `2k ≤ r` every label of `k (B \ {w}) + (r - k) B` has a tail from
`H₀ n` for each `H₀ > r(t - a) + (r - k)s`. -/
theorem mixed_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x T : ℕ → ℕ} {a t z : ℝ}
    {e : ℕ} {B : Finset (ZMod e)} {w : ZMod e} (he : 0 < e) (hl : (U : Filter ℕ) ≤ atTop)
    (hwB : w ∈ B) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n : ℕ in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B ∧
      ∀ r ∈ B, windowHoles (S n) (x n) e (T n) r ≤ windowHoles (S n) (x n) e (T n) w)
    {k r : ℕ} (hkr : 2 * k ≤ r) (hk : a < 2 * k * (a - (B.card * a - e * z))) {H₀ : ℝ}
    (hH : r * (t - a) + (r - k : ℕ) * (B.card * a - e * z) < H₀) :
    ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ k • B.erase w + (r - k) • B → H₀ * n ≤ y →
      y ∈ S n := by
  set s := (B.card : ℝ) * a - e * z
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℕ, D = fun n => ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r :=
    ⟨_, rfl⟩
  have hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 s) := hDdef ▸
    tendsto_holes he hx hz (hfix.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩)
  -- Eventually the `k` good pairs, each with at most `D` holes, cover a period.
  have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have hf : Tendsto (fun n => ((x n : ℝ) + 2 * k * (e * D n) + 2 * k * e) / n) U
      (𝓝 (a + 2 * k * s)) := by
    have := (hx.add (hD.const_mul (2 * k : ℝ))).add (he0.const_mul (2 * k : ℝ))
    rw [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    ring
  have hcov := eventually_lt_of_tendsto hl hf (hx.const_mul (2 * k : ℝ) |>.congr
      fun n => (mul_div_assoc _ _ _).symm) (by linarith)
  have hstart := tendsto_runStart hl hT hx hD r (r - k : ℕ) r
  refine tail_of_runs (x := x) he
    (V := fun n => (k : ℤ) * (2 * ((T n : ℤ) - x n) + e * (D n + 2)) +
      ((r - 2 * k : ℕ) : ℤ) * ((T n : ℤ) - x n + e * (D n + 1)))
    (L := fun n => k * (2 * (x n / e - D n - 1)) + (r - 2 * k) * 0) ?_
    (hstart.congr fun n => ?_) hH hl
  · filter_upwards [hfix, hcov] with n hn hc
    obtain ⟨hx0, hxS, hdvd, -, hw⟩ := hn
    have hDn : D n = ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r := by rw [hDdef]
    obtain ⟨φ, hφ⟩ : ∃ φ, x n = e * φ := ⟨x n / e, (Nat.mul_div_cancel' hdvd).symm⟩
    have hφe : x n / e = φ := by rw [hφ, Nat.mul_div_cancel_left _ he]
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hc' : (e : ℝ) * (φ + 2 * k * D n + 2 * k) < e * (2 * k * φ) := by
      rw [hφ] at hc
      push_cast at hc
      linarith
    have hc'' : φ + 2 * k * D n + 2 * k < 2 * k * φ := by
      exact_mod_cast lt_of_mul_lt_mul_left hc' he'.le
    have hDφ : D n + 1 ≤ φ := by
      by_contra! hlt
      have := Nat.mul_le_mul_left (2 * k) (Nat.lt_succ_iff.mp hlt)
      omega
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hDφ
    refine ⟨hx0, hxS, hdvd, ?_, fun ℓ hℓ => ?_⟩
    · rw [hφe, show φ - D n - 1 = u by omega]
      subst hu
      nlinarith
    · rw [show r - k = k + (r - 2 * k) by omega, add_nsmul, ← add_assoc, ← nsmul_add] at hℓ
      have hpair : ∀ ℓ ∈ B.erase w + B, LabelRun (S n) e ℓ
          (2 * ((T n : ℤ) - x n) + e * (D n + 2)) (2 * (x n / e - D n - 1)) := by
        intro ℓ hℓ
        obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp hℓ
        obtain ⟨hαw, hαB⟩ := Finset.mem_erase.mp hα
        exact labelRun_pair he hdvd (by omega)
          (hDn ▸ holes_pair_le hw hwB hαB hβ (Or.inr hαw))
      have hsingle : ∀ r ∈ B, LabelRun (S n) e r ((T n : ℤ) - x n + e * (D n + 1)) 0 :=
        fun r hr => labelRun_single he hdvd (by omega)
          (hDn ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr)
      exact labelRun_add_mem (labelRun_nsmul_mem hpair k) (labelRun_nsmul_mem hsingle _) ℓ hℓ
  · push_cast [Nat.cast_sub hkr, Nat.cast_sub ((Nat.le_mul_of_pos_left k two_pos).trans hkr)]
    ring

/-- Every integer of label `ℓ` modulo `e` is congruent modulo `x` to a member of `S` at most
`V`. -/
def ClassRun (S : AddSubmonoid ℕ) (x e : ℕ) (ℓ : ZMod e) (V : ℤ) : Prop :=
  ∀ c : ℤ, (c : ZMod e) = ℓ → ∃ z ∈ S, (z : ℤ) ≤ V ∧ (x : ℤ) ∣ c - z

/-- A class run and a member add. -/
theorem ClassRun.add {S : AddSubmonoid ℕ} {x e : ℕ} {ℓ ℓ' : ZMod e} {V V' : ℤ}
    (h : ClassRun S x e ℓ V) (h' : LabelRun S e ℓ' V' 0) : ClassRun S x e (ℓ + ℓ') (V + V') := by
  obtain ⟨W, hW, hWV, hrun⟩ := h'
  obtain ⟨z', hz', hz'W⟩ := hrun 0 le_rfl
  rw [Nat.cast_zero, mul_zero, add_zero] at hz'W
  have hz'ℓ : (((z' : ℤ)) : ZMod e) = ℓ' := by rw [hz'W, hW]
  intro c hc
  obtain ⟨z, hz, hzV, hdvd⟩ := h (c - z') (by rw [Int.cast_sub, hc, hz'ℓ, add_sub_cancel_right])
  refine ⟨z + z', S.add_mem hz hz', by push_cast; linarith, ?_⟩
  rw [show c - ((z + z' : ℕ) : ℤ) = c - z' - z by push_cast; ring]
  exact hdvd

/-- A class run fills its label above its bound. -/
theorem ClassRun.mem {S : AddSubmonoid ℕ} {x e : ℕ} {ℓ : ZMod e} {V : ℤ}
    (h : ClassRun S x e ℓ V) (hx : x ∈ S) (hx₀ : 0 < x) {y : ℕ} (hy : (y : ZMod e) = ℓ)
    (hyV : V ≤ y) : y ∈ S := by
  obtain ⟨z, hz, hzV, k, hk⟩ := h y (by rw [Int.cast_natCast, hy])
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx₀
  have hk0 : 0 ≤ k := by
    by_contra hneg
    have : (x : ℤ) * k < 0 := mul_neg_of_pos_of_neg hx' (not_le.mp hneg)
    linarith
  obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have hy' : y = z + k' * x := by
    have : (y : ℤ) = z + k' * x := by linarith
    exact_mod_cast this
  rw [hy']
  exact S.add_mem hz (by simpa [smul_eq_mul] using S.nsmul_mem hx k')

/-- **A good pair meets every class**. Two labels of `W(T)` with at most
`D < x/e` holes between them meet every class modulo `x` of their sum label by
`2(T - x) + x + e(D + 2)`. -/
theorem classRun_pair {S : AddSubmonoid ℕ} {x e T D : ℕ} {α β : ZMod e} (he : 0 < e)
    (hex : e ∣ x) (hD : D < x / e)
    (hholes : windowHoles S x e T α + windowHoles S x e T β ≤ D) :
    ClassRun S x e (α + β) (2 * ((T : ℤ) - x) + x + e * (D + 2)) := by
  classical
  obtain ⟨w, hw⟩ := exists_windowStart he T x α
  obtain ⟨v, hv⟩ := exists_windowStart he T x β
  set φ := x / e with hφdef
  have hφ : 0 < φ := by omega
  have hxφ : (x : ℤ) = e * φ := by exact_mod_cast (Nat.mul_div_cancel' hex).symm
  let G (w : ℤ) := (Finset.range φ).filter (fun g : ℕ => ∃ z ∈ S, (z : ℤ) = w + e * g)
  have hG (w : ℤ) : G w ⊆ Finset.range φ := Finset.filter_subset _ _
  have hc {r : ZMod e} {w : ℤ}
      (hw : ((w : ℤ) : ZMod e) = r ∧ (T : ℤ) - x < w ∧ w ≤ (T : ℤ) - x + e) :
      φ - (G w).card ≤ windowHoles S x e T r := by
    apply Nat.sub_le_sub_left ?_ _
    exact card_windowFiber_le he hex hw fun g hg hg' =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, hg'⟩
  have hH : φ - (G w).card + (φ - (G v).card) ≤ D := (add_le_add (hc hw) (hc hv)).trans hholes
  have hGw := Finset.card_le_card (hG w)
  have hGv := Finset.card_le_card (hG v)
  rw [Finset.card_range] at hGw hGv
  intro c hcα
  -- `c = w + v + e m`.
  obtain ⟨m, hm⟩ : (e : ℤ) ∣ c - (w + v) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcα, hw.1, hv.1, sub_self]
  set ρ := (m % φ).toNat with hρdef
  have hρ0 : 0 ≤ m % φ := Int.emod_nonneg _ (by exact_mod_cast hφ.ne')
  have hρ : (ρ : ℤ) = m % φ := Int.toNat_of_nonneg hρ0
  have hρφ : ρ < φ := by
    have := Int.emod_lt_of_pos m (by exact_mod_cast hφ : (0 : ℤ) < φ)
    omega
  have hρm : ((ρ : ℕ) : ZMod φ) = (m : ZMod φ) := by
    rw [← Int.cast_natCast, hρ, ZMod.intCast_mod]
  -- Offsets `i, j` of the two labels with `i + j ≡ m` modulo `φ` and `i + j ≤ φ + D`.
  obtain ⟨i, hi, j, hj, hij, hle⟩ : ∃ i ∈ G w, ∃ j ∈ G v,
      ((i + j : ℕ) : ZMod φ) = (m : ZMod φ) ∧ i + j ≤ φ + D := by
    by_cases hρD : D ≤ ρ
    · obtain ⟨i, hi, j, hj, hij⟩ := exists_add_eq_of_holes (g := ρ) (hG w) (hG v)
        (by omega) (by omega) (by omega) (by omega)
      exact ⟨i, hi, j, hj, by rw [hij]; exact hρm, by omega⟩
    · have : NeZero φ := ⟨hφ.ne'⟩
      have hinj : Set.InjOn (fun i : ℕ => (i : ZMod φ)) (Finset.range φ) := by
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
        exact hab
      have hA : ((G w).image fun i : ℕ => (ρ : ZMod φ) - i).card = (G w).card :=
        Finset.card_image_of_injOn fun a ha b hb hab =>
          hinj (hG w ha) (hG w hb) (sub_right_injective hab)
      have hB : ((G v).image fun j : ℕ => (j : ZMod φ)).card = (G v).card :=
        Finset.card_image_of_injOn fun a ha b hb hab => hinj (hG v ha) (hG v hb) hab
      obtain ⟨y, hy⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
        (Finset.subset_univ ((G w).image fun i : ℕ => (ρ : ZMod φ) - i))
        (Finset.subset_univ ((G v).image fun j : ℕ => (j : ZMod φ)))
        (by rw [Finset.card_univ, ZMod.card, hA, hB]; omega)
      obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyA
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hyB
      have hsum : ((i + j : ℕ) : ZMod φ) = (ρ : ZMod φ) := by
        rw [Nat.cast_add, hji]
        ring
      refine ⟨i, hi, j, hj, by rw [hsum]; exact hρm, ?_⟩
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hρφ] at hsum
      have hi' := Finset.mem_range.mp (hG w hi)
      have hj' := Finset.mem_range.mp (hG v hj)
      have hq : (i + j) / φ < 2 := (Nat.div_lt_iff_lt_mul hφ).mpr (by omega)
      have hdm := Nat.div_add_mod (i + j) φ
      have : φ * ((i + j) / φ) ≤ φ * 1 := Nat.mul_le_mul_left φ (by omega)
      omega
  obtain ⟨y, hy, hye⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨y', hy', hye'⟩ := (Finset.mem_filter.mp hj).2
  refine ⟨y + y', S.add_mem hy hy', ?_, ?_⟩
  · have hle' : ((i : ℤ) + j) ≤ φ + D := by exact_mod_cast hle
    have he' : (0 : ℤ) ≤ e := by positivity
    have h₁ := mul_le_mul_of_nonneg_left hle' he'
    push_cast
    rw [hye, hye']
    nlinarith [hw.2.2, hv.2.2]
  · have hdvd : (φ : ℤ) ∣ m - ((i + j : ℕ) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hij, sub_self]
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    rw [hxφ]
    push_cast at hk ⊢
    linear_combination hm - hye - hye' + (e : ℤ) * hk

/-- **Class tails.** Let `w` have the most holes of `B` in the window and
`s = |B| a - e z < a`. For `r ≥ 2` every label of `(B \ {w}) + (r - 1) B` has a tail from `H₀ n`
for each `H₀ > r(t - a) + a + (r - 1)s`: a good pair `α ≠ w`, `β` meets every class modulo `x`
of its label (`classRun_pair`), and `r - 2` single labels shift it. -/
theorem class_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x T : ℕ → ℕ} {a t z : ℝ}
    {e : ℕ} {B : Finset (ZMod e)} {w : ZMod e} (he : 0 < e) (hl : (U : Filter ℕ) ≤ atTop)
    (hwB : w ∈ B) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n : ℕ in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B ∧
      ∀ r ∈ B, windowHoles (S n) (x n) e (T n) r ≤ windowHoles (S n) (x n) e (T n) w)
    {r : ℕ} (hr : 2 ≤ r) (hs : B.card * a - e * z < a) {H₀ : ℝ}
    (hH : r * (t - a) + a + (r - 1 : ℕ) * (B.card * a - e * z) < H₀) :
    ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ B.erase w + (r - 1) • B → H₀ * n ≤ y →
      y ∈ S n := by
  set s := (B.card : ℝ) * a - e * z
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℕ, D = fun n => ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r :=
    ⟨_, rfl⟩
  have hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 s) := hDdef ▸
    tendsto_holes he hx hz (hfix.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩)
  have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  -- Eventually `e (D + 1) < x`, so `D < x/e`.
  have hf : Tendsto (fun n => ((e : ℝ) * D n + e) / n) U (𝓝 s) := by
    have := hD.add he0
    rw [add_zero] at this
    exact this.congr fun n => by ring
  have hgap := eventually_lt_of_tendsto hl hf hx hs
  -- The start `r (T - x) + (r - 1) e D + r e + x` of the class run.
  have hstart : Tendsto (fun n => ((r : ℝ) * ((T n : ℝ) - x n) + ((r - 1 : ℕ) : ℝ) * (e * D n) +
      r * e + x n) / n) U (𝓝 (r * (t - a) + ((r - 1 : ℕ) : ℝ) * s + a)) := by
    have := (tendsto_runStart hl hT hx hD r ((r - 1 : ℕ) : ℝ) r).add hx
    exact this.congr fun n => by ring
  filter_upwards [hfix, hgap, hstart.eventually (gt_mem_nhds (by linarith : _ < H₀)),
    hl (eventually_gt_atTop 0)] with n hn hc hVn hn0 y hy hyH
  obtain ⟨hx0, hxS, hdvd, -, hw⟩ := hn
  have hDn : D n = ∑ r ∈ B, windowHoles (S n) (x n) e (T n) r := by rw [hDdef]
  obtain ⟨φ, hφ⟩ : ∃ φ, x n = e * φ := ⟨x n / e, (Nat.mul_div_cancel' hdvd).symm⟩
  have hφe : x n / e = φ := by rw [hφ, Nat.mul_div_cancel_left _ he]
  have hDφ : D n < x n / e := by
    have hc' : e * (D n + 1) < e * φ := by
      rw [hφ] at hc
      have : ((e * (D n + 1) : ℕ) : ℝ) < ((e * φ : ℕ) : ℝ) := by push_cast at hc ⊢; linarith
      exact_mod_cast this
    rw [hφe]
    have := Nat.lt_of_mul_lt_mul_left hc'
    omega
  -- The label of `y` is `α + β + δ` with `α ≠ w` and `δ ∈ (r - 2) B`.
  rw [show r - 1 = r - 2 + 1 by omega, succ_nsmul', ← add_assoc] at hy
  obtain ⟨ℓ, hℓ, δ, hδ, hyℓ⟩ := Finset.mem_add.mp hy
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp hℓ
  obtain ⟨hαw, hαB⟩ := Finset.mem_erase.mp hα
  have hpair := classRun_pair he hdvd hDφ
    (hDn ▸ holes_pair_le hw hwB hαB hβ (Or.inr hαw))
  have hsingle : ∀ q ∈ B, LabelRun (S n) e q ((T n : ℤ) - x n + e * (D n + 1)) 0 :=
    fun q hq => labelRun_single he hdvd hDφ
      (hDn ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq)
  have hδrun := labelRun_nsmul_mem hsingle (r - 2) δ hδ
  rw [mul_zero] at hδrun
  refine (hpair.add hδrun).mem hxS hx0 hyℓ.symm ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ hn'] at hVn
  have hV : ((2 * ((T n : ℤ) - x n) + x n + e * (D n + 2) +
      ((r - 2 : ℕ) : ℤ) * ((T n : ℤ) - x n + e * (D n + 1)) : ℤ) : ℝ) < y := by
    push_cast [Nat.cast_sub hr, Nat.cast_sub (by omega : 1 ≤ r)] at hVn ⊢
    have heq : 2 * ((T n : ℝ) - x n) + x n + e * (D n + 2) +
        ((r : ℝ) - 2) * ((T n : ℝ) - x n + e * (D n + 1)) =
        r * ((T n : ℝ) - x n) + ((r : ℝ) - 1) * (e * D n) + r * e + x n := by ring
    rw [heq]
    linarith
  exact_mod_cast hV.le

end Erdos361.Row3
