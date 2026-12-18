module

public import Erdos361.UpperBound.Rows.Row0Ranges.Assembly
import Erdos361.UpperBound.Anchors.A11.Floor
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0.HallMixedRanks
import Erdos361.UpperBound.Rows.Row0Ranges.Quotients
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 0 for minima from `1/12` to `1/10`

Let `s = 7/30`, `B = 1/30`, and split the prefix mass `P s = m₀ + p`
into the last window `m₀` of width `a` and the short prefix `p = P (s - a)` of width `s - 2a`.

Four full slots and one short slot fit the budget `5s - a ≤ 1 + a`. In the actual stabilizer
quotient of order `e`, Kneser gives `4 r₀ + r₁ ≤ e + 3` with `r₁ ≤ r₀`, and A11 gives `e ≥ 64`.
At a fixed order the two windows hold at most `(s - a)(1 + 3/e)/5 < B`. So the order grows,
`4 m₀ + p ≤ a`, and `p > (2/15 - a)/3`. The short donor then has a difference step `d` and Lev
parameter `k` with `d k ≤ 3`. For every type but `(2, 1)` with an odd minimum, one translated
Lev word straddles the target (`FixedUpperCheck`). In the remaining type, reflected sums of the
donor exclude every odd member of the last window and every even member below
`s - 2 (B - p)`, so `m₀ ≤ B - p` (`parity_top`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0Ranges

open Shared

/-! ## The finite check -/

/-- The words `(h, j, i)` for the donor type `(d, k)`: the `h`-fold Lev interval of the donor
with `j - i` copies of its least member and `i` copies of its maximum added. The type `(2, 1)`
uses its word only when the minimum is even. -/
def upperWords : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 1, 1 => [(8, 1, 1), (5, 6, 1), (3, 8, 0), (4, 6, 3), (3, 7, 2), (2, 8, 1), (2, 8, 0)]
  | 1, 2 => [(9, 0, 0)]
  | 1, 3 => [(8, 1, 0)]
  | 2, 1 => [(6, 3, 2)]
  | 3, 1 => [(4, 5, 2)]
  | _, _ => []

/-- Every word of a type `(d, k)` with `d, k < 4` has `2k ≤ h` and `i ≤ j`. -/
theorem upperWords_admissible : ∀ d < 4, ∀ k < 4, ∀ x ∈ upperWords d k,
    2 * k ≤ x.1 ∧ x.2.2 ≤ x.2.1 := by
  decide

/-- Every word lies in the class of the target: `(h + j) ρ = 0` modulo `d`, for each residue `ρ`
of the minimum, and for `d = 2` when the minimum is even. -/
theorem upperWords_class {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : d * k ≤ 3) {ρ : ZMod d}
    (hρ : d = 2 → ρ = 0) : ∀ x ∈ upperWords d k, ((x.1 + x.2.1 : ℕ) : ZMod d) * ρ = 0 := by
  have hd3 := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk3 := (Nat.le_mul_of_pos_left k hd).trans hdk
  intro x hx
  interval_cases d
  · exact Subsingleton.elim _ _
  · rw [hρ rfl, mul_zero]
  · interval_cases k <;> norm_num at hdk
    obtain rfl : x = (4, 5, 2) := by simpa [upperWords] using hx
    rw [show ((4 + 5 : ℕ) : ZMod 3) = 0 by decide, zero_mul]

/-- **The FixedLarge upper check** (six residue cases and eleven words). For each donor type
`(d, k)` with `d k ≤ 3` there are no scale `a ∈ [1/12, 1/10]`, span `w` and short mass
`p > (2/15 - a)/3` with `2a + w ≤ 7/30` and `d k p ≤ w ≤ d (k + 1) p` such that, for every
word `(h, j, i)` of `upperWords d k`, either the normalized lower endpoint
`(h + j) a + (2k + i) w - k (k + 1) d p` is at least `1` or the upper endpoint
`(h + j) a + (h - 2k + i) w + k (k + 1) d p` is at most `1`. Equivalently, one may normalize
by `A = a/p`, `W = w/p` and `T = 1/p`. -/
def FixedUpperCheck : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → d * k ≤ 3 → ∀ a w p : ℝ, 1 / 12 ≤ a → a ≤ 1 / 10 →
    2 * a + w ≤ 7 / 30 → (2 / 15 - a) / 3 < p → d * k * p ≤ w → w ≤ d * (k + 1) * p →
    (∀ x ∈ upperWords d k,
      1 ≤ (x.1 + x.2.1) * a + (2 * k + x.2.2) * w - k * (k + 1) * d * p ∨
        (x.1 + x.2.1) * a + ((x.1 : ℝ) - 2 * k + x.2.2) * w + k * (k + 1) * d * p ≤ 1) → False

/-- The donor types in the FixedLarge upper check are infeasible. -/
theorem fixedUpperCheck : FixedUpperCheck := by
  intro d k hd hk hdk a w p ha₁ ha₂ haw hp hlow hhigh hwords
  have hd3 := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk3 := (Nat.le_mul_of_pos_left k hd).trans hdk
  interval_cases d <;> interval_cases k <;> norm_num at hdk
  all_goals norm_num at hlow hhigh
  · have h₁ := hwords (8, 1, 1) (by simp [upperWords])
    have h₂ := hwords (5, 6, 1) (by simp [upperWords])
    have h₃ := hwords (3, 8, 0) (by simp [upperWords])
    have h₄ := hwords (4, 6, 3) (by simp [upperWords])
    have h₅ := hwords (3, 7, 2) (by simp [upperWords])
    have h₆ := hwords (2, 8, 1) (by simp [upperWords])
    have h₇ := hwords (2, 8, 0) (by simp [upperWords])
    norm_num at h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rcases h₁ with h₁ | h₁ <;> try linarith
    rcases h₂ with h₂ | h₂ <;> try linarith
    rcases h₃ with h₃ | h₃ <;> try linarith
    rcases h₄ with h₄ | h₄ <;> try linarith
    rcases h₅ with h₅ | h₅ <;> try linarith
    rcases h₆ with h₆ | h₆ <;> try linarith
    rcases h₇ with h₇ | h₇ <;> linarith
  · have h := hwords (9, 0, 0) (by simp [upperWords])
    norm_num at h
    rcases h with h | h <;> linarith
  · have h := hwords (8, 1, 0) (by simp [upperWords])
    norm_num at h
    rcases h with h | h <;> linarith
  · have h := hwords (6, 3, 2) (by simp [upperWords])
    norm_num at h
    rcases h with h | h <;> linarith
  · have h := hwords (4, 5, 2) (by simp [upperWords])
    norm_num at h
    rcases h with h | h <;> linarith

/-! ## The parity branch -/

/-- **The parity branch**. Let the donor `X n` have an odd least
member `lo n` and Lev intervals of type `(2, 1)`: for `h ≥ 2`, `h • X n` contains every integer
of the parity of `h` between `h lo n + g n` and `h hi n - g n`, whose normalized limits are
`h a + 2w - 4p` and `h a + (h - 2) w + 4p`. Then `3 X` reflected in `n / 2` and `6 X + lo`
reflected in `n` exclude every odd member of the last window, and `6 X + 2y` excludes every even
member `y` below `7/30 - 2 (1/30 - p)`, so the last window carries at most `1/30 - p`. -/
theorem parity_top {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {X : ℕ → Finset ℕ}
    {lo hi g E : ℕ → ℕ} {a w p m : ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hS : ∀ᶠ n in U, n ∉ S n ∧ 4 ∣ n ∧ lo n ∈ S n ∧ 0 < lo n ∧ lo n % 2 = 1 ∧
      ∀ z ∈ X n, z ∈ S n)
    (hint : ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = h * 1 →
      h * lo n + g n ≤ z → z + g n ≤ h * hi n → z ∈ h • X n)
    (hlo : Tendsto (fun n => (lo n : ℝ) / n) U (𝓝 a))
    (hL : ∀ h : ℕ, Tendsto (fun n => ((h * lo n + g n : ℕ) : ℝ) / n) U
      (𝓝 (h * a + 2 * w - 4 * p)))
    (hH : ∀ h : ℕ, Tendsto (fun n => ((h * hi n : ℕ) : ℝ) / n - ((g n : ℕ) : ℝ) / n) U
      (𝓝 (h * a + (h - 2) * w + 4 * p)))
    (hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (7 / 30)))
    (hm : Tendsto (fun n => ((rowResidues (S n) (lo n) (E n)).card : ℝ) / n) U (𝓝 m))
    (ha₁ : 1 / 12 ≤ a) (ha₂ : a ≤ 1 / 10) (haw : 2 * a + w ≤ 7 / 30)
    (hp : (2 / 15 - a) / 3 < p) (hwp : 2 * p ≤ w) : m ≤ 1 / 30 - p := by
  classical
  -- The slacks of the three reflections.
  set δ := min (min (2 * a + w + 4 * p - 4 / 15) (1 - a - 7 / 30 - (6 * a + 2 * w - 4 * p)))
    (min (4 * a + 2 * w + 8 * p - 1 / 2) (4 * a + 4 * w + 4 * p - 8 / 15)) with hδ
  have hδ₁ : δ ≤ 2 * a + w + 4 * p - 4 / 15 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ 1 - a - 7 / 30 - (6 * a + 2 * w - 4 * p) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δ ≤ 4 * a + 2 * w + 8 * p - 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₄ : δ ≤ 4 * a + 4 * w + 4 * p - 8 / 15 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := by
    simp only [hδ, lt_min_iff]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := min ε (δ / 20) with hη
  have hη0 : 0 < η := lt_min hε (by linarith)
  have hηε : η ≤ ε := min_le_left _ _
  have hηδ : η ≤ δ / 20 := min_le_right _ _
  suffices m ≤ 1 / 30 - p + η by linarith
  -- Eventually the window has at most `(1/30 - p + η) n + 1` members.
  have hcount : ∀ᶠ n in U,
      ((rowResidues (S n) (lo n) (E n)).card : ℝ) ≤ (1 / 30 - p + η) * n + 1 := by
    filter_upwards [hS, hint 3 (by norm_num), hint 6 (by norm_num),
      (hL 3).eventually (gt_mem_nhds (show _ < 3 * a + 2 * w - 4 * p + η by push_cast; linarith)),
      (hL 6).eventually (gt_mem_nhds (show _ < 6 * a + 2 * w - 4 * p + η by push_cast; linarith)),
      (hH 3).eventually (lt_mem_nhds (show 3 * a + w + 4 * p - η < _ by push_cast; linarith)),
      (hH 6).eventually (lt_mem_nhds (show 6 * a + 4 * w + 4 * p - η < _ by push_cast; linarith)),
      hlo.eventually (lt_mem_nhds (show a - η < a by linarith)),
      hlo.eventually (gt_mem_nhds (show a < a + η by linarith)),
      hE.eventually (lt_mem_nhds (show 7 / 30 - η < 7 / 30 by linarith)),
      hE.eventually (gt_mem_nhds (show 7 / 30 < 7 / 30 + η by linarith)),
      hU (eventually_gt_atTop 0)] with n ⟨hnS, h4n, hloS, hlo0, hloodd, hXS⟩ h3 h6 hL3 hL6 hH3
      hH6 hlo₁ hlo₂ hE₁ hE₂ hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn'] at hL3 hL6 hlo₂ hE₂
    rw [lt_div_iff₀ hn'] at hlo₁ hE₁
    rw [← sub_div, lt_div_iff₀ hn'] at hH3 hH6
    push_cast at hL3 hL6 hH3 hH6
    -- The slacks, scaled by `n`.
    have k₁ : 3 * η * n ≤ (2 * a + w + 4 * p - 4 / 15) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn'.le
    have k₂ : 3 * η * n ≤ (1 - a - 7 / 30 - (6 * a + 2 * w - 4 * p)) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn'.le
    have k₃ : 4 * η * n ≤ (4 * a + 2 * w + 8 * p - 1 / 2) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn'.le
    have k₄ : 5 * η * n ≤ (4 * a + 4 * w + 4 * p - 8 / 15) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn'.le
    have k₅ : (6 * a + 2 * w) * n ≤ 2 / 3 * n := mul_le_mul_of_nonneg_right (by linarith) hn'.le
    have k₆ : η * n ≤ 1 / 100 * n := mul_le_mul_of_nonneg_right (by linarith) hn'.le
    have k₇ : 0 ≤ (1 / 30 - p + η) * n := mul_nonneg (by linarith) hn'.le
    have hhalf : n / 2 ∉ S n := fun h => hnS (by
      have := (S n).add_mem h h
      rwa [show n / 2 + n / 2 = n by omega] at this)
    have hn2 : ((n / 2 : ℕ) : ℝ) = n / 2 := by
      rw [Nat.cast_div (dvd_trans (by norm_num) h4n) (by norm_num)]
      norm_num
    -- Every member of the window is even and at least `(7/30 - 2 (1/30 - p) - η) n`.
    have hmem : ∀ y ∈ (lastWindow (lo n) (E n)).filter (· ∈ S n),
        y % 2 = 0 ∧ (7 / 30 - 2 * (1 / 30 - p) - η) * n ≤ y := by
      intro y hy
      obtain ⟨hyW, hyS⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyE, hEy⟩ := mem_lastWindow.mp hyW
      have hyE' : (y : ℝ) ≤ E n := by exact_mod_cast hyE
      have hEy' : (E n : ℝ) < y + lo n := by exact_mod_cast hEy
      by_cases hodd : y % 2 = 1
      · exfalso
        by_cases hy3 : (y : ℝ) ≤ (1 / 2 - (3 * a + 2 * w - 4 * p) - 2 * η) * n
        · -- The reflection `n / 2 - y` lies in `3 X`.
          have hyn : y ≤ n / 2 := by
            have : (y : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by rw [hn2]; linarith
            exact_mod_cast this
          have hz : ((n / 2 - y : ℕ) : ℝ) = n / 2 - y := by rw [Nat.cast_sub hyn, hn2]
          have hz3 : n / 2 - y ∈ 3 • X n := by
            refine h3 _ ?_ ?_ ?_
            · rw [← ZMod.natCast_mod, show (n / 2 - y) % 2 = 1 by omega]
              decide
            · have : (((3 * lo n + g n : ℕ) : ℝ)) ≤ ((n / 2 - y : ℕ) : ℝ) := by
                push_cast
                rw [hz]
                linarith
              exact_mod_cast this
            · have : ((n / 2 - y : ℕ) : ℝ) + (g n : ℝ) ≤ ((3 * hi n : ℕ) : ℝ) := by
                push_cast
                rw [hz]
                linarith
              exact_mod_cast this
          apply hhalf
          have := (S n).add_mem (Anchors.mem_of_mem_nsmul hXS hz3) hyS
          rwa [Nat.sub_add_cancel hyn] at this
        · -- The reflection `n - lo - y` lies in `6 X`.
          push Not at hy3
          have hyn : lo n + y ≤ n := by
            have : ((lo n + y : ℕ) : ℝ) ≤ n := by push_cast; linarith
            exact_mod_cast this
          have hz : ((n - (lo n + y) : ℕ) : ℝ) = n - lo n - y := by
            rw [Nat.cast_sub hyn]
            push_cast
            ring
          have hz6 : n - (lo n + y) ∈ 6 • X n := by
            refine h6 _ ?_ ?_ ?_
            · rw [← ZMod.natCast_mod, show (n - (lo n + y)) % 2 = 0 by omega]
              decide
            · have : (((6 * lo n + g n : ℕ) : ℝ)) ≤ ((n - (lo n + y) : ℕ) : ℝ) := by
                push_cast
                rw [hz]
                linarith
              exact_mod_cast this
            · have : ((n - (lo n + y) : ℕ) : ℝ) + (g n : ℝ) ≤ ((6 * hi n : ℕ) : ℝ) := by
                push_cast
                rw [hz]
                linarith
              exact_mod_cast this
          apply hnS
          have := (S n).add_mem (Anchors.mem_of_mem_nsmul hXS hz6) ((S n).add_mem hloS hyS)
          rwa [Nat.sub_add_cancel hyn] at this
      · refine ⟨by omega, ?_⟩
        by_contra hlow
        push Not at hlow
        -- The reflection `n - 2y` lies in `6 X`.
        have hyn : y + y ≤ n := by
          have : ((y + y : ℕ) : ℝ) ≤ n := by push_cast; linarith
          exact_mod_cast this
        have hz : ((n - (y + y) : ℕ) : ℝ) = n - 2 * y := by
          rw [Nat.cast_sub hyn]
          push_cast
          ring
        have hz6 : n - (y + y) ∈ 6 • X n := by
          refine h6 _ ?_ ?_ ?_
          · rw [← ZMod.natCast_mod, show (n - (y + y)) % 2 = 0 by omega]
            decide
          · have : (((6 * lo n + g n : ℕ) : ℝ)) ≤ ((n - (y + y) : ℕ) : ℝ) := by
              push_cast
              rw [hz]
              linarith
            exact_mod_cast this
          · have : ((n - (y + y) : ℕ) : ℝ) + (g n : ℝ) ≤ ((6 * hi n : ℕ) : ℝ) := by
              push_cast
              rw [hz]
              linarith
            exact_mod_cast this
        apply hnS
        have := (S n).add_mem (Anchors.mem_of_mem_nsmul hXS hz6) ((S n).add_mem hyS hyS)
        rwa [Nat.sub_add_cancel hyn] at this
    -- Count the even integers from `L'` to `E n`.
    rw [(projectedPrefixCard (S n) (lo n) (E n) hloS hlo0).1]
    set W := (lastWindow (lo n) (E n)).filter (· ∈ S n)
    set L' := ⌈(7 / 30 - 2 * (1 / 30 - p) - η) * n⌉₊
    have hsub : W ⊆ Finset.Icc L' (E n) := fun y hy => Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr (hmem y hy).2, (mem_lastWindow.mp (Finset.mem_filter.mp hy).1).1⟩
    have hfilt : W.filter (fun z : ℕ => (z : ZMod 2) = 0) = W :=
      Finset.filter_true_of_mem fun y hy => by
        rw [← ZMod.natCast_mod, (hmem y hy).1]
        rfl
    have hc := card_filter_class_le hsub (0 : ZMod 2)
    rw [hfilt] at hc
    have hL' : (7 / 30 - 2 * (1 / 30 - p) - η) * n ≤ L' := Nat.le_ceil _
    have hdiv : (((E n - L') / 2 : ℕ) : ℝ) ≤ ((E n - L' : ℕ) : ℝ) / 2 := Nat.cast_div_le
    have hsubE : ((E n - L' : ℕ) : ℝ) ≤ 2 * ((1 / 30 - p + η) * n) := by
      rw [natCast_sub_eq_max]
      exact max_le (by linarith) (by linarith)
    calc (W.card : ℝ) ≤ (((E n - L') / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ (1 / 30 - p + η) * n + 1 := by push_cast; linarith
  -- Pass to the limit.
  have hlim : Tendsto (fun n : ℕ => (1 / 30 - p + η) + 1 / (n : ℝ)) U (𝓝 (1 / 30 - p + η)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hU)
  refine le_of_tendsto_of_tendsto hm hlim ?_
  filter_upwards [hcount, hU (eventually_gt_atTop 0)] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ (1 : ℝ) hn'.ne']
  linarith

/-! ## The range -/

/-- Four copies of a set are its double of the double. -/
private theorem four_nsmul_eq {G : Type} [AddCommGroup G] [DecidableEq G] (C : Finset G) :
    (4 : ℕ) • C = (C + C) + (C + C) := by
  change (2 + 2 : ℕ) • C = _
  rw [add_nsmul, two_nsmul]

/-- **Row 0 on `[1/12, 1/10]`**. On multiples of `60060`, a submonoid omitting `n` whose least
positive member has scale in `[1/12, 1/10]` has at most `(1/30 + o(1)) n` positive members
through `7n/30`. -/
theorem fixedUpper_scaled : Range (1 / 12) (1 / 10) := by
  classical
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hexcess => ?_
  have hU := hP.le_atTop
  have ha : 0 < a := by linarith
  set x : ℕ → ℕ := fun n => leastPositive (S n) with hx
  have hY : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  set E : ℕ → ℕ := fun n => ⌊(7 / 30 : ℝ) * n⌋₊ with hEdef
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (7 / 30)) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hEle (n : ℕ) : (E n : ℝ) ≤ 7 / 30 * n := Nat.floor_le (by positivity)
  have h4E (n : ℕ) : 4 * E n ≤ n := by
    have : ((4 * E n : ℕ) : ℝ) ≤ n := by push_cast; linarith [hEle n]
    exact_mod_cast this
  -- The last window `m₀ = Z_a(s)` and the short prefix `p = P (s - a) = Z_a(s - a)`.
  have hm₀ := projectedPrefixLimit U S P x a hP.toIsProfile hY E (7 / 30) hE
  have hzero : P (7 / 30 - a - a) = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)
  have hsplit : P (7 / 30) = windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) := by
    unfold windowMass
    rw [hzero]
    ring
  -- The short slot, trimmed against the room `n - 4 E n` left by four full slots.
  have hτ : Tendsto (fun n => ((n - 4 * E n : ℕ) : ℝ) / n) U (𝓝 (1 / 15)) := by
    refine tendsto_div_of_abs_sub_le (K := 8) hU (Eventually.of_forall fun n => ?_)
    have h1 := abs_floor_sub_le (show (0 : ℝ) ≤ 7 / 30 by norm_num) n
    rw [Nat.cast_sub (h4E n)]
    push_cast
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨T, hTle, hTlim, hTbud, -, hTcard⟩ := inwardTrim U S P x a (fun n => n - 4 * E n)
    (1 / 15) 1 (fun _ => 7 / 30 - a) hP.toIsProfile hY hτ (by linarith) (fun _ => by linarith)
    (by rw [Fin.sum_univ_one]; linarith)
  have hp_lim : Tendsto (fun n => ((rowResidues (S n) (x n) (T 0 n)).card : ℝ) / n) U
      (𝓝 (windowMass P a (7 / 30 - a))) := hTcard 0
  -- The actual stabilizer quotient of four full slots and one short slot.
  have hq (n : ℕ) (hxS : x n ∈ S n) (hx0 : 0 < x n) (hnS : n ∉ S n)
      (hb : 4 * E n + 1 * T 0 n + 1 ≤ n + x n) := word_quotient hxS hx0 hnS (by norm_num) hb
  choose! e he using hq
  have hgood : ∀ᶠ n in U, x n ∈ S n ∧ 0 < x n ∧ n ∉ S n ∧ 4 * E n + 1 * T 0 n + 1 ≤ n + x n ∧
      T 0 n ≤ E n := by
    filter_upwards [hY.mem, hS, hP.omits, hTbud] with n hxn hSn hnS hb
    rw [Fin.sum_univ_one] at hb
    refine ⟨hxn, hSn.2, hnS, by have := h4E n; omega, Nat.le_floor ?_⟩
    have := hTle 0 n
    have hn := Nat.cast_nonneg (α := ℝ) n
    nlinarith
  -- A11: the order is eventually at least `64`.
  have h64 : ∀ᶠ n in U, 64 ≤ e n := by
    refine A11.fourFull_order_floor_eventually A11.fourFullWidthBound_row0 hP
      (hS.mono fun _ h => h.1) (by linarith) (by linarith) hY (by linarith) hexcess ?_
    filter_upwards [hgood] with n ⟨hxn, hx0, hnS, hb, _⟩
    obtain ⟨he0, hex, hap, hmiss, -⟩ := he n hxn hx0 hnS hb
    rw [four_nsmul_eq] at hap hmiss
    refine ⟨he0, hex, fun h => hmiss ?_, Shared.Aperiodic.of_add hap⟩
    exact Finset.mem_add.mpr ⟨_, h, 0, by simpa using zero_mem_rowResidues _ _ _, add_zero _⟩
  by_cases hbdd : ∃ M : ℕ, ∀ᶠ n in U, e n ≤ M
  · -- A fixed order `c ≥ 64`: the two windows hold at most `(s - a)(1 + 3/c)/5 < B`.
    obtain ⟨M, hM⟩ := hbdd
    obtain ⟨c, -, hc⟩ := boundedEventuallyConst U e M hM
    obtain ⟨n₀, hn₀, hc₀⟩ := (h64.and hc).exists
    have hc64 : 64 ≤ c := hc₀ ▸ hn₀
    have hc' : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    have hranks : ∀ᶠ n in U, 4 * (rowResidues (S n) c (E n)).card +
        (rowResidues (S n) c (T 0 n)).card + 2 ≤ c + 5 := by
      filter_upwards [hgood, hc] with n ⟨hxn, hx0, hnS, hb, _⟩ hcn
      have h := (he n hxn hx0 hnS hb).2.2.2.2.1
      rw [hcn] at h
      omega
    obtain ⟨r₀, -, hr₀⟩ := boundedEventuallyConst U (fun n => (rowResidues (S n) c (E n)).card) c
      (hranks.mono fun n h => by omega)
    obtain ⟨r₁, -, hr₁⟩ := boundedEventuallyConst U
      (fun n => (rowResidues (S n) c (T 0 n)).card) (c + 3) (hranks.mono fun n h => by omega)
    obtain ⟨n₁, hrank₁, hr₀₁, hr₁₁, hgood₁⟩ := (hranks.and (hr₀.and (hr₁.and hgood))).exists
    have hrank : 4 * r₀ + r₁ + 2 ≤ c + 5 := by omega
    have hr₁₀ : r₁ ≤ r₀ := by
      rw [← hr₀₁, ← hr₁₁]
      exact Finset.card_le_card (rowResidues_mono _ _ hgood₁.2.2.2.2)
    -- The last window holds at most `a r₀ / c`.
    have hm₀le : windowMass P a (7 / 30) ≤ r₀ / c * a := by
      refine le_of_tendsto_of_tendsto hm₀ (hY.tendsto.const_mul ((r₀ : ℝ) / c)) ?_
      filter_upwards [hgood, hc, hr₀, hU (eventually_gt_atTop 0)] with n ⟨hxn, hx0, hnS, hb, _⟩
        hcn hr₀n hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have h := (he n hxn hx0 hnS hb).2.2.2.2.2.1 (by norm_num)
      rw [hcn] at h
      rw [hr₀n] at h
      have h' : ((rowResidues (S n) (x n) (E n)).card : ℝ) * c ≤ r₀ * x n := by exact_mod_cast h
      rw [div_mul_div_comm, div_le_div_iff₀ hn' (mul_pos hc' hn')]
      have := mul_le_mul_of_nonneg_right h' hn'.le
      linarith
    -- The short prefix holds at most `v r₁ / c`, counting each class of `[x, T]`.
    have hp_le : windowMass P a (7 / 30 - a) ≤ r₁ / c * (7 / 30 - a - a) := by
      have hpP : windowMass P a (7 / 30 - a) = P (7 / 30 - a) := by
        unfold windowMass
        rw [hzero, sub_zero]
      rw [hpP]
      have hspan : Tendsto (fun n => ((T 0 n - x n : ℕ) : ℝ) / n) U (𝓝 (7 / 30 - a - a)) := by
        have hlim := ((hTlim 0).sub hY.tendsto).max (tendsto_const_nhds (x := (0 : ℝ)))
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ 7 / 30 - a - a)] at hlim
        refine hlim.congr fun n => ?_
        rw [natCast_sub_eq_max, ← max_div_div_right (Nat.cast_nonneg n), zero_div, sub_div]
      have hlim : Tendsto (fun n => (r₁ : ℝ) * (((T 0 n - x n : ℕ) : ℝ) / n / c + 1 / n)) U
          (𝓝 (r₁ / c * (7 / 30 - a - a))) := by
        have := ((hspan.div_const (c : ℝ)).add
          ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hU)).const_mul (r₁ : ℝ)
        rw [add_zero] at this
        convert this using 2
        ring
      refine le_of_tendsto_of_tendsto (profileAlongCutoffs U S P hP.toIsProfile _ _ (hTlim 0))
        hlim ?_
      filter_upwards [hgood, hc, hr₁, hU (eventually_gt_atTop 0)] with n ⟨hxn, hx0, hnS, hb, _⟩
        hcn hr₁n hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      -- The members through `T` lie in `[x, T]` with labels in the short row.
      have hsub : Anchors.prefixMembers (S n) (T 0 n) ⊆ Finset.Icc (x n) (T 0 n) := by
        intro z hz
        obtain ⟨⟨hz1, hzT⟩, hzS⟩ := Anchors.mem_prefixMembers.mp hz
        exact Finset.mem_Icc.mpr ⟨Nat.sInf_le ⟨hz1, hzS⟩, hzT⟩
      have hcount := card_le_card_labels_mul hsub (A := rowResidues (S n) c (T 0 n))
        (fun z hz => natCast_mem_rowResidues (Anchors.mem_prefixMembers.mp hz).2
          (Anchors.mem_prefixMembers.mp hz).1.2) (zero_mem_rowResidues _ _ _)
      rw [Anchors.card_prefixMembers, hr₁n] at hcount
      have hdiv : (((T 0 n - x n) / c : ℕ) : ℝ) ≤ ((T 0 n - x n : ℕ) : ℝ) / c := Nat.cast_div_le
      have hreal : (semigroupPrefixCard (S n) (T 0 n) : ℝ) ≤
          r₁ * (((T 0 n - x n : ℕ) : ℝ) / c + 1) := by
        calc (semigroupPrefixCard (S n) (T 0 n) : ℝ)
            ≤ ((r₁ * ((T 0 n - x n) / c + 1) : ℕ) : ℝ) := by exact_mod_cast hcount
          _ ≤ _ := by
            push_cast
            exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      rw [div_le_iff₀ hn']
      calc (semigroupPrefixCard (S n) (T 0 n) : ℝ) ≤ r₁ * (((T 0 n - x n : ℕ) : ℝ) / c + 1) :=
            hreal
        _ = r₁ * (((T 0 n - x n : ℕ) : ℝ) / n / c + 1 / n) * n := by
          field_simp
    -- The capacities contradict the strict excess.
    have hrank' : 4 * (r₀ : ℝ) + r₁ ≤ c + 3 := by
      have : ((4 * r₀ + r₁ : ℕ) : ℝ) ≤ ((c + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith
    have hr₁₀' : (r₁ : ℝ) ≤ r₀ := by exact_mod_cast hr₁₀
    have hc64' : (64 : ℝ) ≤ c := by exact_mod_cast hc64
    have h₁ : a / 4 * (4 * r₀ + r₁) ≤ a / 4 * (c + 3) :=
      mul_le_mul_of_nonneg_left hrank' (by linarith)
    have h₂ : (7 / 30 - a - a - a / 4) * (5 * r₁) ≤ (7 / 30 - a - a - a / 4) * (c + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h₃ : (c + 3) * (7 / 30 - a) ≤ (c + 3) * (3 / 20) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hcap : r₀ * a + r₁ * (7 / 30 - a - a) < c / 30 := by linarith
    have : r₀ / c * a + r₁ / c * (7 / 30 - a - a) < 1 / 30 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hc']
      linarith
    linarith
  -- A growing order: `4 m₀ + p ≤ a`.
  push Not at hbdd
  have hgrow (M : ℕ) : ∀ᶠ n in U, M < e n := hbdd M
  have h4 : 4 * windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) ≤ a := by
    have hM (M : ℕ) (hM0 : 0 < M) :
        4 * windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) ≤ a * (1 + 3 / M) := by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
      refine le_of_tendsto_of_tendsto ((hm₀.const_mul 4).add hp_lim)
        (hY.tendsto.mul_const (1 + 3 / (M : ℝ))) ?_
      filter_upwards [hgood, hgrow M, hU (eventually_gt_atTop 0)] with n
        ⟨hxn, hx0, hnS, hb, _⟩ hMn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      obtain ⟨-, -, -, -, hrank, hc₀, hc₁⟩ := he n hxn hx0 hnS hb
      have h₀ : ((rowResidues (S n) (x n) (E n)).card : ℝ) * e n ≤
          (rowResidues (S n) (e n) (E n)).card * x n := by exact_mod_cast hc₀ (by norm_num)
      have h₁ : ((rowResidues (S n) (x n) (T 0 n)).card : ℝ) * e n ≤
          (rowResidues (S n) (e n) (T 0 n)).card * x n := by exact_mod_cast hc₁ le_rfl
      have hrank' : 4 * ((rowResidues (S n) (e n) (E n)).card : ℝ) +
          (rowResidues (S n) (e n) (T 0 n)).card ≤ e n + 3 := by
        have : ((4 * (rowResidues (S n) (e n) (E n)).card +
            (rowResidues (S n) (e n) (T 0 n)).card : ℕ) : ℝ) ≤ ((e n + 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega)
        push_cast at this
        linarith
      have heM : (M : ℝ) < e n := by exact_mod_cast hMn
      have hx' : (0 : ℝ) ≤ x n := Nat.cast_nonneg _
      have hkey : (4 * ((rowResidues (S n) (x n) (E n)).card : ℝ) +
          (rowResidues (S n) (x n) (T 0 n)).card) * e n ≤ (e n + 3) * x n := by
        have := mul_le_mul_of_nonneg_right hrank' hx'
        linarith
      have hfrac : (e n + 3 : ℝ) * x n ≤ (1 + 3 / M) * x n * e n := by
        have h3 : (3 : ℝ) * e n ≤ 3 / M * e n * M := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, div_self hM'.ne', mul_one]
        have := mul_le_mul_of_nonneg_right
          (show (e n + 3 : ℝ) ≤ (1 + 3 / M) * e n by
            have : 3 / (M : ℝ) * M ≤ 3 / M * e n :=
              mul_le_mul_of_nonneg_left heM.le (by positivity)
            rw [div_mul_cancel₀ _ hM'.ne'] at this
            linarith) hx'
        linarith
      have hen : (0 : ℝ) < e n := by linarith
      rw [mul_div_assoc', ← add_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn']
      have := le_trans hkey hfrac
      have h' : (4 * ((rowResidues (S n) (x n) (E n)).card : ℝ) +
          (rowResidues (S n) (x n) (T 0 n)).card) * e n ≤ (x n * (1 + 3 / M)) * e n := by
        linarith
      exact le_of_mul_le_mul_right h' hen
    refine ge_of_tendsto (f := fun M : ℕ => a * (1 + 3 / (M : ℝ))) ?_
      ((eventually_gt_atTop 0).mono fun M hM0 => hM M hM0)
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).const_add 1).const_mul a
  have hp : (2 / 15 - a) / 3 < windowMass P a (7 / 30 - a) := by linarith
  have hpP : windowMass P a (7 / 30 - a) = P (7 / 30 - a) := by
    unfold windowMass
    rw [hzero, sub_zero]
  rw [hpP] at hp hsplit
  have hp0 : 0 < P (7 / 30 - a) := by linarith
  -- The short donor `X n = S ∩ [x n, E n - x n]`, with maximum `hi n`.
  let X : ℕ → Finset ℕ := fun n => Anchors.prefixMembers (S n) (E n - x n)
  let hi : ℕ → ℕ := fun n => (X n).sup id
  have hXcut : Tendsto (fun n => ((E n - x n : ℕ) : ℝ) / n) U (𝓝 (7 / 30 - a)) := by
    have hlim := (hE.sub hY.tendsto).max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 7 / 30 - a)] at hlim
    refine hlim.congr fun n => ?_
    rw [natCast_sub_eq_max, ← max_div_div_right (Nat.cast_nonneg n), zero_div, sub_div]
  have hXlim : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P (7 / 30 - a))) :=
    profileAlongCutoffs U S P hP.toIsProfile _ _ hXcut
  -- Eventually the donor has at least three members.
  have hcard : ∀ᶠ n in U, 3 ≤ (X n).card := by
    have hgrow : Tendsto (fun n => ((X n).card : ℝ) / n * n) U atTop :=
      Tendsto.pos_mul_atTop hp0 hXlim (tendsto_natCast_atTop_atTop.mono_left hU)
    filter_upwards [hgrow.eventually_ge_atTop 3, hU (eventually_gt_atTop 0)] with n hn hn0
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn0.ne')] at hn
    exact_mod_cast hn
  -- The donor's structure.
  have hstruct : ∀ᶠ n in U, 0 < n ∧ 60060 ∣ n ∧ n ∉ S n ∧ 3 ≤ (X n).card ∧ x n ∈ X n ∧
      hi n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (hi n) ∧ (∀ z ∈ X n, z ∈ S n) ∧
      (hi n : ℝ) ≤ E n - x n := by
    filter_upwards [hU (eventually_gt_atTop 0), hS, hP.omits, hcard] with n hn0 hSn hnS hc
    have hne : (X n).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hloX, hlole⟩ := Anchors.leastPositive_mem_prefixMembers hne
    obtain ⟨y, hyX, hyeq⟩ := Finset.exists_mem_eq_sup (X n) hne id
    have hhiX : hi n ∈ X n := by
      show (X n).sup id ∈ X n
      rw [hyeq]
      exact hyX
    have hhiE := (Anchors.mem_prefixMembers.mp hhiX).1
    have hxE : x n ≤ E n := by omega
    refine ⟨hn0, hSn.1, hnS, hc, hloX, hhiX,
      fun z hz => Finset.mem_Icc.mpr ⟨hlole z hz, Finset.le_sup (f := id) hz⟩,
      fun z hz => (Anchors.mem_prefixMembers.mp hz).2, ?_⟩
    have : ((hi n : ℕ) : ℝ) ≤ ((E n - x n : ℕ) : ℝ) := by exact_mod_cast hhiE.2
    rwa [Nat.cast_sub hxE] at this
  -- The span and its limit.
  obtain ⟨w, -, -, hwlim⟩ := boundedTendsto U (fun n => ((hi n - x n : ℕ) : ℝ) / n) 0 1 (by
    filter_upwards [hstruct] with n ⟨hn0, _, _, _, _, _, _, _, hhin⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn']
    have : ((hi n - x n : ℕ) : ℝ) ≤ hi n := by exact_mod_cast Nat.sub_le _ _
    linarith [hEle n, (Nat.cast_nonneg (x n) : (0 : ℝ) ≤ x n)])
  have hhi : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 (a + w)) := by
    refine (hP.scale.add hwlim).congr' ?_
    filter_upwards [hstruct] with n ⟨_, _, _, _, hloX, _, hsub, _, _⟩
    rw [← add_div, Nat.cast_sub (Finset.mem_Icc.mp (hsub hloX)).2, add_sub_cancel]
  have haw : a + w ≤ 7 / 30 - a := by
    refine le_of_tendsto_of_tendsto hhi (hE.sub hY.tendsto) ?_
    filter_upwards [hstruct] with n ⟨hn0, _, _, _, _, _, _, _, hhin⟩
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hhin (Nat.cast_nonneg n)
  -- Lev's limiting block for the donor.
  obtain ⟨d, k, ρ, hd1, hk1, -, -, hev, hdkw, hwdk, hint, hends⟩ :=
    levLimitingBlock U X x hi (P (7 / 30 - a)) a w hU (by
      filter_upwards [hstruct] with n ⟨_, _, _, _, hloX, hhiX, hsub, _, _⟩
      exact ⟨hloX, hhiX, hsub⟩) hXlim hp0 hP.scale hwlim
  set p := P (7 / 30 - a) with hpdef
  -- The type: `d k p ≤ w ≤ s - 2a < 4p`, so `d k ≤ 3` and `d ∣ 6`.
  have hdk : d * k ≤ 3 := by
    have h1 : ((d * k : ℕ) : ℝ) * p < 4 * p := by push_cast; linarith
    have h2 : d * k < 4 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hp0.le
    omega
  have hd3 : d ≤ 3 := le_trans (Nat.le_mul_of_pos_right d hk1) hdk
  have hk3 : k ≤ 3 := le_trans (Nat.le_mul_of_pos_left k hd1) hdk
  have hd6 : d ∣ 6 := by interval_cases d <;> norm_num
  -- The facts that a word uses.
  have hfacts : ∀ᶠ n in U, n ∉ S n ∧ d ∣ n ∧ x n ∈ S n ∧ hi n ∈ S n ∧ (∀ z ∈ X n, z ∈ S n) ∧
      (x n : ZMod d) = ρ ∧ (hi n : ZMod d) = ρ := by
    filter_upwards [hstruct, hev] with n ⟨_, h6, hnS, _, hloX, hhiX, hsub, hXS, _⟩ ⟨hstep, _, hρ⟩
    refine ⟨hnS, hd6.trans (dvd_trans (by norm_num) h6), hXS _ hloX, hXS _ hhiX, hXS, hρ, ?_⟩
    have hdvd : d ∣ hi n - x n := by
      rw [← hstep]
      exact Finset.gcd_dvd (f := (· - x n)) hhiX
    rw [← hρ]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((Nat.modEq_iff_dvd' (Finset.mem_Icc.mp (hsub hloX)).2).mpr hdvd)).symm
  by_cases hpar : d = 2 ∧ ρ ≠ 0
  · -- Step two with an odd minimum: the parity branch.
    obtain ⟨rfl, hρ⟩ := hpar
    obtain rfl : k = 1 := by omega
    obtain rfl : ρ = 1 := by
      rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) ρ with h | h
      · exact absurd h hρ
      · exact h
    have hm := parity_top (S := S) (X := X) (lo := x) (hi := hi)
      (g := fun n => 2 * levEndpoint ((hi n - x n) / 2) (X n).card) (E := E) (a := a) (w := w)
      (p := p) hU (by
        filter_upwards [hS, hstruct, hfacts] with n hSn ⟨_, h6, hnS, _, _, _, _, hXS, _⟩
          ⟨_, _, hxS, _, _, hxρ, _⟩
        refine ⟨hnS, dvd_trans (by norm_num) h6, hxS, hSn.2, ?_, hXS⟩
        have := (ZMod.natCast_eq_natCast_iff' (x n) 1 2).mp (by rw [hxρ]; rfl)
        simpa using this) (fun h hh => hint h (by omega)) hP.scale
        (fun h => by convert (hends h).1 using 2; push_cast; ring)
        (fun h => by convert (hends h).2 using 2; push_cast; ring) hE hm₀ haLo haHi
        (by linarith) hp (by push_cast at hdkw; linarith)
    linarith
  · -- Every other type: a word straddles the target.
    have hρ0 : d = 2 → ρ = 0 := fun hd2 => by
      by_contra h
      exact hpar ⟨hd2, h⟩
    have hwords : ∀ y ∈ upperWords d k,
        1 ≤ (y.1 + y.2.1) * a + (2 * k + y.2.2) * w - k * (k + 1) * d * p ∨
          (y.1 + y.2.1) * a + ((y.1 : ℝ) - 2 * k + y.2.2) * w + k * (k + 1) * d * p ≤ 1 := by
      intro y hy
      obtain ⟨hh, hm⟩ := upperWords_admissible d (by omega) k (by omega) y hy
      rcases levWord_not_straddle (g := fun n => d * levEndpoint ((hi n - x n) / d) (X n).card)
        hU hfacts (hint y.1 hh) hP.scale hhi (hends y.1).1 (hends y.1).2
        (upperWords_class hd1 hk1 hdk hρ0 y hy) hm with h | h
      · left
        linear_combination h
      · right
        linear_combination h
    exact fixedUpperCheck d k hd1 hk1 hdk a w p haLo haHi (by linarith) hp hdkw hwdk hwords

end Erdos361.Row0Ranges
