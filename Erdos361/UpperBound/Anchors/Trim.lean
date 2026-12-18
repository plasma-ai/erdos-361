module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Trim: the subquarter bound for minima of at least one tenth

Anchor A13. On multiples of `6`, a submonoid omitting `n` whose least positive member is at
least `n / 10` has at most `(1/30 + o(1)) n` positive members through `7n/30`, and so at most
`(max (1/30) (s - 1/5) + o(1)) n` through `sn`.

Suppose the positive members `D_n` through `7n/30` have mass `p > 1/30`. Lev's limiting block
gives the donor `D_n` a difference step `d` and a Lev parameter `k` with `d k p ≤ w ≤ d (k + 1) p`,
where `w` is its normalized span. Since `a ≥ 1/10` and `a + w ≤ 7/30`, `d k ≤ 3`, so `d ∣ 6 ∣ n`.
A word `(h, e, m)` adds `e - m` copies of the least member and `m` copies of the maximum to the
`h`-fold Lev interval. When `d ∣ h + e` the interval lies in the class of `n`, so its normalized
endpoints cannot straddle `1`. For the type `(1, 2)` the twofold sum and the reflection of the
threefold sum in `n` have disjoint images modulo the maximum `y_n`, and Lev's growth inequality
bounds their sizes. The finite check `TrimCheck` states that these alternatives are inconsistent
for each of the five types. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Anchors

open Shared

/-! ## The finite check -/

/-- The words `(h, e, m)` of the Trim certificate for the donor type `(d, k)`: the `h`-fold Lev
interval of the donor with `e - m` copies of its least member and `m` copies of its maximum
added. -/
def trimWords : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 1, 1 => [(3, 6, 0), (4, 4, 0), (3, 4, 1), (4, 1, 0), (4, 1, 1), (6, 0, 0)]
  | 1, 2 => [(6, 0, 0)]
  | 1, 3 => [(6, 0, 0)]
  | 2, 1 => [(6, 0, 0)]
  | 3, 1 => [(2, 4, 2)]
  | _, _ => []

/-- Every word of a type `(d, k)` with `d, k < 4` is admissible: `2k ≤ h`, `d ∣ h + e` and
`m ≤ e`. -/
theorem trimWords_admissible : ∀ d < 4, ∀ k < 4, ∀ x ∈ trimWords d k,
    2 * k ≤ x.1 ∧ d ∣ x.1 + x.2.1 ∧ x.2.2 ≤ x.2.1 := by
  decide

/-- **Trim check.** For each donor type `(d, k)` with `d k ≤ 3` there are no scale `a ≥ 1/10`,
span `w` and mass `p > 1/30` with `a + w ≤ 7/30` and `d k p ≤ w ≤ d (k + 1) p` such that, for
every word `(h, e, m)` of `trimWords d k`, either the normalized lower endpoint
`(h + e) a + (2k + m) w - k (k + 1) d p` is at least `1` or the upper endpoint
`(h + e) a + (h - 2k + m) w + k (k + 1) d p` is at most `1`, and, for the type `(1, 2)`,
`6p ≤ a + (w - a)₊ + (2w - a)₊`. -/
def TrimCheck : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → d * k ≤ 3 → ∀ a w p : ℝ, 1 / 10 ≤ a → a + w ≤ 7 / 30 →
    1 / 30 < p → d * k * p ≤ w → w ≤ d * (k + 1) * p →
    (∀ x ∈ trimWords d k,
      1 ≤ (x.1 + x.2.1) * a + (2 * k + x.2.2) * w - k * (k + 1) * d * p ∨
        (x.1 + x.2.1) * a + ((x.1 : ℝ) - 2 * k + x.2.2) * w + k * (k + 1) * d * p ≤ 1) →
    (d = 1 → k = 2 → 6 * p ≤ a + max 0 (w - a) + max 0 (2 * w - a)) → False

/-- The five donor types in the Trim check are infeasible. -/
theorem trimCheck : TrimCheck := by
  intro d k hd hk hdk a w p ha haw hp hlow hhigh hwords hproj
  have hd3 := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk3 := (Nat.le_mul_of_pos_left k hd).trans hdk
  interval_cases d <;> interval_cases k <;> norm_num at hdk
  all_goals norm_num at hlow hhigh
  · have h₁ := hwords (3, 6, 0) (by simp [trimWords])
    have h₂ := hwords (4, 4, 0) (by simp [trimWords])
    have h₃ := hwords (3, 4, 1) (by simp [trimWords])
    have h₄ := hwords (4, 1, 0) (by simp [trimWords])
    have h₅ := hwords (4, 1, 1) (by simp [trimWords])
    have h₆ := hwords (6, 0, 0) (by simp [trimWords])
    norm_num at h₁ h₂ h₃ h₄ h₅ h₆
    rcases h₁ with h₁ | h₁ <;> try linarith
    rcases h₂ with h₂ | h₂ <;> try linarith
    rcases h₃ with h₃ | h₃ <;> try linarith
    rcases h₄ with h₄ | h₄ <;> try linarith
    rcases h₅ with h₅ | h₅ <;> try linarith
    rcases h₆ with h₆ | h₆ <;> linarith
  · have h := hwords (6, 0, 0) (by simp [trimWords])
    norm_num at h
    have hp' := hproj rfl rfl
    rcases le_total 0 (w - a) with h₂ | h₂
    all_goals rcases le_total 0 (2 * w - a) with h₃ | h₃
    all_goals simp only [max_eq_right, max_eq_left, h₂, h₃] at hp'
    all_goals rcases h with h | h <;> linarith
  · have h := hwords (6, 0, 0) (by simp [trimWords])
    norm_num at h
    rcases h with h | h <;> linarith
  · have h := hwords (6, 0, 0) (by simp [trimWords])
    norm_num at h
    rcases h with h | h <;> linarith
  · have h := hwords (2, 4, 2) (by simp [trimWords])
    norm_num at h
    rcases h with h | h <;> linarith

/-! ## The donor -/

/-- The positive members of `S` through `E`, counted by `semigroupPrefixCard S E`. -/
noncomputable def prefixMembers (S : AddSubmonoid ℕ) (E : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 E).filter (· ∈ S)

theorem card_prefixMembers (S : AddSubmonoid ℕ) (E : ℕ) :
    (prefixMembers S E).card = semigroupPrefixCard S E := rfl

theorem mem_prefixMembers {S : AddSubmonoid ℕ} {E x : ℕ} :
    x ∈ prefixMembers S E ↔ (1 ≤ x ∧ x ≤ E) ∧ x ∈ S := by
  classical
  simp [prefixMembers, Finset.mem_filter, Finset.mem_Icc]

/-- A nonempty prefix contains the least positive member, which lies below all its members. -/
theorem leastPositive_mem_prefixMembers {S : AddSubmonoid ℕ} {E : ℕ}
    (h : (prefixMembers S E).Nonempty) :
    leastPositive S ∈ prefixMembers S E ∧ ∀ x ∈ prefixMembers S E, leastPositive S ≤ x := by
  obtain ⟨x, hx⟩ := h
  have hle (z : ℕ) (hz : z ∈ prefixMembers S E) : leastPositive S ≤ z :=
    Nat.sInf_le (s := {x | 0 < x ∧ x ∈ S})
      ⟨(mem_prefixMembers.mp hz).1.1, (mem_prefixMembers.mp hz).2⟩
  have hmem : 0 < leastPositive S ∧ leastPositive S ∈ S :=
    Nat.sInf_mem (s := {x | 0 < x ∧ x ∈ S})
      ⟨x, (mem_prefixMembers.mp hx).1.1, (mem_prefixMembers.mp hx).2⟩
  exact ⟨mem_prefixMembers.mpr ⟨⟨hmem.1, (hle x hx).trans (mem_prefixMembers.mp hx).1.2⟩,
    hmem.2⟩, hle⟩

/-- Sums of members are members. -/
theorem mem_of_mem_nsmul {S : AddSubmonoid ℕ} {X : Finset ℕ} (hX : ∀ x ∈ X, x ∈ S) {h z : ℕ}
    (hz : z ∈ h • X) : z ∈ S := by
  obtain ⟨xs, -, hmem, rfl⟩ := (Reciprocal.mem_repeatedSumset (B := X) (h := h)).mp hz
  exact S.list_sum_mem fun x hx => hX x (hmem x hx)

/-! ## Lev words -/

/-- **A Lev word cannot straddle the target.** Let the donor `X n` of a family omitting `n` have
least member `lo n` and maximum `hi n`, both members of `S n` in the class `ρ` modulo `d ∣ n`, and
let its `h`-fold sum contain every integer of class `h ρ` between `h lo n + g n` and
`h hi n - g n`, with normalized limits `α` and `ζ`. If `d ∣ h + e` and `m ≤ e`, adding `e - m`
copies of `lo n` and `m` copies of `hi n` gives endpoints with limits `α + e a + m w` and
`ζ + e a + m w`, which do not straddle `1`. -/
theorem lev_word_not_straddle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {X : ℕ → Finset ℕ}
    {lo hi g : ℕ → ℕ} {d h e m : ℕ} {ρ : ZMod d} {a w α ζ : ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hS : ∀ᶠ n in U, n ∉ S n ∧ d ∣ n ∧ lo n ∈ S n ∧ hi n ∈ S n ∧ (∀ x ∈ X n, x ∈ S n) ∧
      (lo n : ZMod d) = ρ ∧ (hi n : ZMod d) = ρ)
    (hint : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → h * lo n + g n ≤ z →
      z + g n ≤ h * hi n → z ∈ h • X n)
    (hlo : Tendsto (fun n => (lo n : ℝ) / n) U (𝓝 a))
    (hhi : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 (a + w)))
    (hα : Tendsto (fun n => ((h * lo n + g n : ℕ) : ℝ) / n) U (𝓝 α))
    (hζ : Tendsto (fun n => ((h * hi n : ℕ) : ℝ) / n - ((g n : ℕ) : ℝ) / n) U (𝓝 ζ))
    (hd : d ∣ h + e) (hm : m ≤ e) :
    1 ≤ α + e * a + m * w ∨ ζ + e * a + m * w ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hlow, hhigh⟩ := hcon
  -- The added copies `t n = (e - m) lo n + m hi n`.
  have ht : Tendsto (fun n => (((e - m) * lo n + m * hi n : ℕ) : ℝ) / n) U
      (𝓝 (e * a + m * w)) := by
    have hsum := (hlo.const_mul ((e : ℝ) - m)).add (hhi.const_mul (m : ℝ))
    rw [show ((e : ℝ) - m) * a + m * (a + w) = e * a + m * w by ring] at hsum
    refine Tendsto.congr (fun n => ?_) hsum
    push_cast [Nat.cast_sub hm]
    ring
  obtain ⟨n, ⟨hnS, hdn, hloS, hhiS, hXS, hloρ, hhiρ⟩, hintn, hl, hh, hn0⟩ :=
    (hS.and (hint.and (((hα.add ht).eventually
      (gt_mem_nhds (show α + (e * a + m * w) < 1 by linarith))).and
      (((hζ.add ht).eventually (lt_mem_nhds (show 1 < ζ + (e * a + m * w) by linarith))).and
        (hU (eventually_gt_atTop 0)))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [← add_div, div_lt_one hn'] at hl
  rw [← sub_div, ← add_div, one_lt_div hn'] at hh
  have hl' : h * lo n + g n + ((e - m) * lo n + m * hi n) < n := by exact_mod_cast hl
  have hh' : n + g n < h * hi n + ((e - m) * lo n + m * hi n) := by
    have : (n : ℝ) + g n < (h * hi n : ℕ) + (((e - m) * lo n + m * hi n : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  -- The target minus the added copies lies in the Lev interval.
  set t := (e - m) * lo n + m * hi n with ht_def
  have htn : t ≤ n := by omega
  have hz : n - t ∈ h • X n := by
    refine hintn (n - t) ?_ (by omega) (by omega)
    have hhe : ((h : ℕ) : ZMod d) + e = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (h + e) d).mpr hd
    rw [Nat.cast_sub htn, (ZMod.natCast_eq_zero_iff n d).mpr hdn, ht_def]
    push_cast [Nat.cast_sub hm]
    rw [hloρ, hhiρ]
    linear_combination (-ρ) * hhe
  have htS : t ∈ S n := by
    refine (S n).add_mem ?_ ?_
    · simpa [smul_eq_mul] using (S n).nsmul_mem hloS (e - m)
    · simpa [smul_eq_mul] using (S n).nsmul_mem hhiS m
  have hmem := (S n).add_mem (mem_of_mem_nsmul hXS hz) htS
  rw [Nat.sub_add_cancel htn] at hmem
  exact hnS hmem

/-! ## The projection bound of the type `(1, 2)` -/

/-- A set of integers in an interval of `M + 1` integers loses at most `M + 1 - y` elements to
reduction modulo `y`. -/
theorem card_le_card_image_natCast_add {X : Finset ℕ} {c M y : ℕ}
    (hX : X ⊆ Finset.Icc c (c + M)) :
    X.card ≤ (X.image (fun z : ℕ => (z : ZMod y))).card + (M + 1 - y) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := X) (fun z => z < c + y)
  have hlow : (X.filter (fun z => z < c + y)).card ≤
      (X.image (fun z : ℕ => (z : ZMod y))).card := by
    rw [← Finset.card_image_of_injOn (f := fun z : ℕ => (z : ZMod y))]
    · exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
    · intro z hz z' hz' hzz'
      replace hz := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      replace hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz')
      have hcz := (Finset.mem_Icc.mp (hX hz.1)).1
      have hcz' := (Finset.mem_Icc.mp (hX hz'.1)).1
      have hmod := (ZMod.natCast_eq_natCast_iff z z' y).mp hzz'
      rcases le_total z z' with hle | hle
      · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hle).mp hmod) (by omega)
        omega
      · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hle).mp hmod.symm) (by omega)
        omega
  have hhigh : (X.filter (fun z => ¬ z < c + y)).card ≤ M + 1 - y := by
    calc (X.filter (fun z => ¬ z < c + y)).card ≤ (Finset.Icc (c + y) (c + M)).card := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_filter] at hz
          have := Finset.mem_Icc.mp (hX hz.1)
          exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      _ = M + 1 - y := by rw [Nat.card_Icc]; omega
  omega

/-- **Disjoint projections.** If `n ∉ S`, `y ∈ S`, and members `u ∈ U` and `v ∈ V` of `S` always
have `u + v < n + y`, then the residues modulo `y` of `U` and of the reflections `n - v` are
disjoint, so the residues of `U` and of `V` number at most `y` in all. -/
theorem card_image_add_card_image_le {S : AddSubmonoid ℕ} {n y : ℕ} (hn : n ∉ S) (hy : y ∈ S)
    (hy0 : 0 < y) {U V : Finset ℕ} (hU : ∀ u ∈ U, u ∈ S) (hV : ∀ v ∈ V, v ∈ S)
    (huv : ∀ u ∈ U, ∀ v ∈ V, u + v < n + y) :
    (U.image (fun u : ℕ => (u : ZMod y))).card + (V.image (fun v : ℕ => (v : ZMod y))).card ≤
      y := by
  classical
  have : NeZero y := ⟨hy0.ne'⟩
  set I := U.image (fun u : ℕ => (u : ZMod y))
  set J := (V.image (fun v : ℕ => (v : ZMod y))).image (fun r => (n : ZMod y) - r)
  have hJ : J.card = (V.image (fun v : ℕ => (v : ZMod y))).card :=
    Finset.card_image_of_injective _ sub_right_injective
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro r hrI hrJ
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hrI
    obtain ⟨r', hr', hr'eq⟩ := Finset.mem_image.mp hrJ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr'
    have hcong : (n : ZMod y) = ((u + v : ℕ) : ZMod y) := by
      push_cast
      rw [← hr'eq]
      ring
    rcases le_or_gt (u + v) n with hle | hlt
    · exact hn (padding S y (u + v) n hy (S.add_mem (hU u hu) (hV v hv)) hle hcong)
    · have hmod := (ZMod.natCast_eq_natCast_iff n (u + v) y).mp hcong
      have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hlt.le).mp hmod)
        (by have := huv u hu v hv; omega)
      omega
  calc I.card + (V.image (fun v : ℕ => (v : ZMod y))).card = (I ∪ J).card := by
        rw [Finset.card_union_of_disjoint hdisj, hJ]
    _ ≤ Fintype.card (ZMod y) := Finset.card_le_univ _
    _ = y := ZMod.card y

/-- A donor `X ⊆ [lo, hi]` is the translate by `lo` of `X - lo`, so its `k`-fold sums are the
translates by `k lo` of those of `X - lo`. -/
theorem nsmul_eq_add_singleton {X : Finset ℕ} {lo hi : ℕ} (hX : X ⊆ Finset.Icc lo hi) (k : ℕ) :
    k • X = k • X.image (· - lo) + {k * lo} := by
  have hXB : X = X.image (· - lo) + {lo} := by
    ext z
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_singleton]
    constructor
    · intro hz
      exact ⟨z - lo, ⟨z, hz, rfl⟩, lo, rfl, Nat.sub_add_cancel (Finset.mem_Icc.mp (hX hz)).1⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, rfl, rfl⟩
      rwa [Nat.sub_add_cancel (Finset.mem_Icc.mp (hX hx)).1]
  conv_lhs => rw [hXB]
  rw [nsmul_add, Finset.nsmul_singleton, smul_eq_mul]

/-- The set `X - lo` of a donor `X ⊆ [lo, hi]` lies in `[0, hi - lo]`. -/
theorem image_sub_subset_Icc {X : Finset ℕ} {lo hi : ℕ} (hX : X ⊆ Finset.Icc lo hi) :
    X.image (· - lo) ⊆ Finset.Icc 0 (hi - lo) := by
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  have := Finset.mem_Icc.mp (hX hx)
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩

/-- The `k`-fold sums of a donor `X ⊆ [lo, hi]` lie in `[k lo, k lo + k (hi - lo)]`. -/
theorem nsmul_subset_Icc {X : Finset ℕ} {lo hi : ℕ} (hX : X ⊆ Finset.Icc lo hi) (k : ℕ) :
    k • X ⊆ Finset.Icc (k * lo) (k * lo + k * (hi - lo)) := by
  rw [nsmul_eq_add_singleton hX k]
  intro z hz
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp hz
  rw [Finset.mem_singleton] at hc
  subst hc
  have := Finset.mem_Icc.mp
    (Reciprocal.repeatedSumset_subset_Icc (image_sub_subset_Icc hX) k hb)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- **Lev's growth inequality for a donor** `X ⊆ [lo, hi]` containing both endpoints, with
difference step `1` and at least three members. -/
theorem card_nsmul_add_min_le {X : Finset ℕ} {lo hi : ℕ} (hlo : lo ∈ X) (hhi : hi ∈ X)
    (hX : X ⊆ Finset.Icc lo hi) (hstep : differenceStep X lo = 1) (hcard : 3 ≤ X.card)
    (j : ℕ) : (j • X).card + min (hi - lo) ((j + 1) * (X.card - 2) + 1) ≤ ((j + 1) • X).card := by
  classical
  have hinj : Set.InjOn (· - lo) (X : Set ℕ) := by
    intro x hx x' hx' hxx'
    have := (Finset.mem_Icc.mp (hX hx)).1
    have := (Finset.mem_Icc.mp (hX hx')).1
    simp only at hxx'
    omega
  have hBcard : (X.image (· - lo)).card = X.card := Finset.card_image_of_injOn hinj
  have hgrowth := levGrowth (X.image (· - lo)) (hi - lo) j
    (Finset.mem_image.mpr ⟨lo, hlo, Nat.sub_self lo⟩) (Finset.mem_image.mpr ⟨hi, hhi, rfl⟩)
    (image_sub_subset_Icc hX) (by rw [Finset.gcd_image]; exact hstep) (hBcard ▸ hcard)
  rw [hBcard] at hgrowth
  rw [nsmul_eq_add_singleton hX j, nsmul_eq_add_singleton hX (j + 1), Finset.card_add_singleton,
    Finset.card_add_singleton]
  exact hgrowth

/-- The lower bound `2N + 2 min(L, 2N) + min(L, 3N) - (2L - y)₊ - (3L - y)₊` for the residues
modulo `y` of the twofold and threefold sums of a donor of size `N` and span `L`. -/
def projectionBound (N L y : ℝ) : ℝ :=
  2 * N + 2 * min L (2 * N) + min L (3 * N) - max (2 * L - y) 0 - max (3 * L - y) 0

theorem projectionBound_div (N L y : ℝ) {c : ℝ} (hc : 0 < c) :
    projectionBound (N / c) (L / c) (y / c) = projectionBound N L y / c := by
  have hmax (x : ℝ) : max (x / c) 0 = max x 0 / c := by
    rcases le_total x 0 with h | h
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hc.le), max_eq_right h, zero_div]
    · rw [max_eq_left (div_nonneg h hc.le), max_eq_left h]
  unfold projectionBound
  rw [mul_div_assoc', mul_div_assoc', min_div_div_right hc.le, min_div_div_right hc.le,
    show 2 * (L / c) - y / c = (2 * L - y) / c by ring,
    show 3 * (L / c) - y / c = (3 * L - y) / c by ring, hmax, hmax]
  ring

/-- **The projection bound, finite form.** Let a donor `X ⊆ [lo, hi]` of members of `S`, containing
both endpoints, have difference step `1` and at least three members, and let `4 hi < n ∉ S`. Its
twofold sum and the reflection in `n` of its threefold sum have disjoint residues modulo `hi`,
and Lev's growth inequality bounds their sizes. -/
theorem projectionBound_le {S : AddSubmonoid ℕ} {n : ℕ} {X : Finset ℕ} {lo hi : ℕ}
    (hn : n ∉ S) (hXS : ∀ x ∈ X, x ∈ S) (hlo : lo ∈ X) (hhi : hi ∈ X)
    (hX : X ⊆ Finset.Icc lo hi) (hstep : differenceStep X lo = 1) (hcard : 3 ≤ X.card)
    (h4 : 4 * hi < n) : projectionBound X.card (hi - lo : ℕ) hi ≤ hi + 13 := by
  classical
  have hlohi := (Finset.mem_Icc.mp (hX hlo)).2
  have hspan : 2 ≤ hi - lo := by
    have := Finset.card_le_card hX
    rw [Nat.card_Icc] at this
    omega
  have hN2 : 2 ≤ X.card := by omega
  -- Lev's growth inequality for the twofold and threefold sums.
  have h1 := card_nsmul_add_min_le hlo hhi hX hstep hcard 1
  have h2 := card_nsmul_add_min_le hlo hhi hX hstep hcard 2
  rw [one_nsmul] at h1
  -- Reduction modulo `hi` loses at most the excess of each span over `hi`.
  have hp2 := card_le_card_image_natCast_add (y := hi) (nsmul_subset_Icc hX 2)
  have hp3 := card_le_card_image_natCast_add (y := hi) (nsmul_subset_Icc hX 3)
  -- The two projections are disjoint.
  have hdisj := card_image_add_card_image_le hn (hXS hi hhi) (by omega) (U := 2 • X) (V := 3 • X)
    (fun u hu => mem_of_mem_nsmul hXS hu) (fun v hv => mem_of_mem_nsmul hXS hv) (by
      intro u hu v hv
      have := Finset.mem_Icc.mp (nsmul_subset_Icc hX 2 hu)
      have := Finset.mem_Icc.mp (nsmul_subset_Icc hX 3 hv)
      omega)
  -- Pass to real numbers.
  set L := hi - lo with hL
  set N := X.card with hN
  have r1 : (N : ℝ) + min (L : ℝ) (2 * N) - 3 ≤ (2 • X).card := by
    simp only [Nat.reduceAdd] at h1
    rw [show 2 * (N - 2) + 1 = 2 * N - 3 by omega] at h1
    have h : ((N + min L (2 * N - 3) : ℕ) : ℝ) ≤ ((2 • X).card : ℕ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_min, Nat.cast_sub (by omega : 3 ≤ 2 * N)] at h
    push_cast at h
    have : min (L : ℝ) (2 * N) - 3 ≤ min (L : ℝ) (2 * N - 3) :=
      le_min (by linarith [min_le_left (L : ℝ) (2 * N)])
        (by linarith [min_le_right (L : ℝ) (2 * N)])
    linarith
  have r2 : ((2 • X).card : ℝ) + min (L : ℝ) (3 * N) - 5 ≤ (3 • X).card := by
    simp only [Nat.reduceAdd] at h2
    rw [show 3 * (N - 2) + 1 = 3 * N - 5 by omega] at h2
    have h : (((2 • X).card + min L (3 * N - 5) : ℕ) : ℝ) ≤ ((3 • X).card : ℕ) := by
      exact_mod_cast h2
    rw [Nat.cast_add, Nat.cast_min, Nat.cast_sub (by omega : 5 ≤ 3 * N)] at h
    push_cast at h
    have : min (L : ℝ) (3 * N) - 5 ≤ min (L : ℝ) (3 * N - 5) :=
      le_min (by linarith [min_le_left (L : ℝ) (3 * N)])
        (by linarith [min_le_right (L : ℝ) (3 * N)])
    linarith
  have r3 : ((2 • X).card : ℝ) ≤ ((2 • X).image (fun z : ℕ => (z : ZMod hi))).card +
      (max (2 * (L : ℝ) - hi) 0 + 1) := by
    have h : (((2 • X).card : ℕ) : ℝ) ≤
        ((((2 • X).image (fun z : ℕ => (z : ZMod hi))).card + (2 * L + 1 - hi) : ℕ) : ℝ) := by
      exact_mod_cast hp2
    rw [Nat.cast_add, natCast_sub_eq_max] at h
    push_cast at h
    have : max (2 * (L : ℝ) + 1 - hi) 0 ≤ max (2 * (L : ℝ) - hi) 0 + 1 :=
      max_le (by linarith [le_max_left (2 * (L : ℝ) - hi) 0])
        (by linarith [le_max_right (2 * (L : ℝ) - hi) 0])
    linarith
  have r4 : ((3 • X).card : ℝ) ≤ ((3 • X).image (fun z : ℕ => (z : ZMod hi))).card +
      (max (3 * (L : ℝ) - hi) 0 + 1) := by
    have h : (((3 • X).card : ℕ) : ℝ) ≤
        ((((3 • X).image (fun z : ℕ => (z : ZMod hi))).card + (3 * L + 1 - hi) : ℕ) : ℝ) := by
      exact_mod_cast hp3
    rw [Nat.cast_add, natCast_sub_eq_max] at h
    push_cast at h
    have : max (3 * (L : ℝ) + 1 - hi) 0 ≤ max (3 * (L : ℝ) - hi) 0 + 1 :=
      max_le (by linarith [le_max_left (3 * (L : ℝ) - hi) 0])
        (by linarith [le_max_right (3 * (L : ℝ) - hi) 0])
    linarith
  have r5 : (((2 • X).image (fun z : ℕ => (z : ZMod hi))).card : ℝ) +
      ((3 • X).image (fun z : ℕ => (z : ZMod hi))).card ≤ hi := by
    exact_mod_cast hdisj
  unfold projectionBound
  linarith

/-- **The projection bound of the type `(1, 2)`.** If the donor has difference step `1`, mass `p`,
span `w` with `2p ≤ w ≤ 3p`, and maximum of scale `a + w`, then
`6p ≤ a + (w - a)₊ + (2w - a)₊`. -/
theorem trim_projection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {X : ℕ → Finset ℕ}
    {lo hi : ℕ → ℕ} {p a w : ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hev : ∀ᶠ n in U, n ∉ S n ∧ (∀ x ∈ X n, x ∈ S n) ∧ lo n ∈ X n ∧ hi n ∈ X n ∧
      X n ⊆ Finset.Icc (lo n) (hi n) ∧ differenceStep (X n) (lo n) = 1 ∧ 3 ≤ (X n).card ∧
      4 * hi n < n)
    (hX : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 p))
    (hw : Tendsto (fun n => ((hi n - lo n : ℕ) : ℝ) / n) U (𝓝 w))
    (hhi : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 (a + w))) (hw2 : 2 * p ≤ w)
    (hw3 : w ≤ 3 * p) : 6 * p ≤ a + max 0 (w - a) + max 0 (2 * w - a) := by
  have hlim : Tendsto (fun n => projectionBound (((X n).card : ℝ) / n)
      (((hi n - lo n : ℕ) : ℝ) / n) ((hi n : ℝ) / n)) U (𝓝 (projectionBound p w (a + w))) := by
    unfold projectionBound
    exact ((((hX.const_mul 2).add ((hw.min (hX.const_mul 2)).const_mul 2)).add
      (hw.min (hX.const_mul 3))).sub (((hw.const_mul 2).sub hhi).max tendsto_const_nhds)).sub
      (((hw.const_mul 3).sub hhi).max tendsto_const_nhds)
  have hbound : Tendsto (fun n => (hi n : ℝ) / n + 13 / n) U (𝓝 (a + w)) := by
    simpa using hhi.add ((tendsto_const_div_atTop_nhds_zero_nat (13 : ℝ)).mono_left hU)
  have hle := le_of_tendsto_of_tendsto hlim hbound (by
    filter_upwards [hev, hU (eventually_gt_atTop 0)] with n
      ⟨hnS, hXS, hlo, hhi', hXsub, hstep, hcard, h4⟩ hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [projectionBound_div _ _ _ hn', ← add_div]
    exact div_le_div_of_nonneg_right (projectionBound_le hnS hXS hlo hhi' hXsub hstep hcard h4)
      hn'.le)
  unfold projectionBound at hle
  rw [min_eq_right hw2, min_eq_left hw3, show 2 * w - (a + w) = w - a by ring,
    show 3 * w - (a + w) = 2 * w - a by ring, max_comm (w - a), max_comm (2 * w - a)] at hle
  linarith

/-! ## The anchor -/

/-- **A13 (Trim) at `7/30`.** On multiples of `6`, a submonoid omitting `n` whose least positive
member is at least `(1/10 - o(1)) n` has at most `(1/30 + o(1)) n` positive members through
`7n/30`. -/
theorem trim (aHi : ℝ) :
    ScaledPrefixBound 6 (7 / 30) (1 / 30) (1 / 10) aHi := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo _ hlt => ?_
  -- The donor `X n`: the positive members through `7n/30`, with least member `lo n` and
  -- maximum `hi n`.
  let X : ℕ → Finset ℕ := fun n => prefixMembers (S n) ⌊(7 / 30 : ℝ) * n⌋₊
  let lo : ℕ → ℕ := fun n => leastPositive (S n)
  let hi : ℕ → ℕ := fun n => (X n).sup id
  have hU := hP.le_atTop
  have hXlim : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P (7 / 30))) :=
    hP.tendsto (7 / 30)
  have hp0 : 0 < P (7 / 30) := by linarith
  -- Eventually the donor has at least three members.
  have hcard : ∀ᶠ n in U, 3 ≤ (X n).card := by
    have hgrow : Tendsto (fun n => ((X n).card : ℝ) / n * n) U atTop :=
      Tendsto.pos_mul_atTop hp0 hXlim (tendsto_natCast_atTop_atTop.mono_left hU)
    filter_upwards [hgrow.eventually_ge_atTop 3, hU (eventually_gt_atTop 0)] with n hn hn0
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn0.ne')] at hn
    exact_mod_cast hn
  -- The donor's structure.
  have hstruct : ∀ᶠ n in U, 0 < n ∧ 6 ∣ n ∧ n ∉ S n ∧ 3 ≤ (X n).card ∧ lo n ∈ X n ∧
      hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n) ∧ (∀ x ∈ X n, x ∈ S n) ∧
      (hi n : ℝ) ≤ 7 / 30 * n := by
    filter_upwards [hU (eventually_gt_atTop 0), hS, hP.omits, hcard] with n hn0 hSn hnS hc
    have hne : (X n).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hloX, hlole⟩ := leastPositive_mem_prefixMembers hne
    obtain ⟨y, hyX, hyeq⟩ := Finset.exists_mem_eq_sup (X n) hne id
    have hhiX : hi n ∈ X n := by
      show (X n).sup id ∈ X n
      rw [hyeq]
      exact hyX
    refine ⟨hn0, hSn.1, hnS, hc, hloX, hhiX,
      fun x hx => Finset.mem_Icc.mpr ⟨hlole x hx, Finset.le_sup (f := id) hx⟩,
      fun x hx => (mem_prefixMembers.mp hx).2, ?_⟩
    calc (hi n : ℝ) ≤ ⌊(7 / 30 : ℝ) * n⌋₊ := by
          exact_mod_cast (mem_prefixMembers.mp hhiX).1.2
      _ ≤ 7 / 30 * n := Nat.floor_le (by positivity)
  -- The span and its limit.
  obtain ⟨w, -, -, hwlim⟩ := boundedTendsto U (fun n => ((hi n - lo n : ℕ) : ℝ) / n) 0 1 (by
    filter_upwards [hstruct] with n ⟨hn0, _, _, _, _, _, _, _, hhin⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn']
    have : ((hi n - lo n : ℕ) : ℝ) ≤ hi n := by exact_mod_cast Nat.sub_le _ _
    linarith)
  have hhi : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 (a + w)) := by
    refine (hP.scale.add hwlim).congr' ?_
    filter_upwards [hstruct] with n ⟨_, _, _, _, hloX, _, hsub, _, _⟩
    rw [← add_div, Nat.cast_sub (Finset.mem_Icc.mp (hsub hloX)).2, add_sub_cancel]
  have haw : a + w ≤ 7 / 30 := by
    refine le_of_tendsto hhi ?_
    filter_upwards [hstruct] with n ⟨hn0, _, _, _, _, _, _, _, hhin⟩
    rw [div_le_iff₀ (by exact_mod_cast hn0)]
    linarith
  -- Lev's limiting block for the donor.
  obtain ⟨d, j, ρ, hd1, hj1, -, -, hev, hdjw, hwdj, hint, hends⟩ :=
    levLimitingBlock U X lo hi (P (7 / 30)) a w hU (by
      filter_upwards [hstruct] with n ⟨_, _, _, _, hloX, hhiX, hsub, _, _⟩
      exact ⟨hloX, hhiX, hsub⟩) hXlim hp0 hP.scale hwlim
  -- The type: `d k ≤ 3`, so `d ∣ 6`.
  have hdj : d * j ≤ 3 := by
    have h1 : ((d * j : ℕ) : ℝ) * P (7 / 30) < 4 * P (7 / 30) := by push_cast; linarith
    have h2 : d * j < 4 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hp0.le
    omega
  have hd3 : d ≤ 3 := le_trans (Nat.le_mul_of_pos_right d hj1) hdj
  have hj3 : j ≤ 3 := le_trans (Nat.le_mul_of_pos_left j hd1) hdj
  have hd6 : d ∣ 6 := by interval_cases d <;> norm_num
  -- The facts that a word uses.
  have hfacts : ∀ᶠ n in U, n ∉ S n ∧ d ∣ n ∧ lo n ∈ S n ∧ hi n ∈ S n ∧ (∀ x ∈ X n, x ∈ S n) ∧
      (lo n : ZMod d) = ρ ∧ (hi n : ZMod d) = ρ := by
    filter_upwards [hstruct, hev] with n ⟨_, h6, hnS, _, hloX, hhiX, hsub, hXS, _⟩ ⟨hstep, _, hρ⟩
    refine ⟨hnS, hd6.trans h6, hXS _ hloX, hXS _ hhiX, hXS, hρ, ?_⟩
    have hdvd : d ∣ hi n - lo n := by
      rw [← hstep]
      exact Finset.gcd_dvd (f := (· - lo n)) hhiX
    rw [← hρ]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((Nat.modEq_iff_dvd' (Finset.mem_Icc.mp (hsub hloX)).2).mpr hdvd)).symm
  -- No word straddles the target.
  have hwords : ∀ x ∈ trimWords d j,
      1 ≤ (x.1 + x.2.1) * a + (2 * j + x.2.2) * w - j * (j + 1) * d * P (7 / 30) ∨
        (x.1 + x.2.1) * a + ((x.1 : ℝ) - 2 * j + x.2.2) * w + j * (j + 1) * d * P (7 / 30) ≤
          1 := by
    intro x hx
    obtain ⟨hh, hde, hm⟩ := trimWords_admissible d (by omega) j (by omega) x hx
    rcases lev_word_not_straddle (g := fun n => d * levEndpoint ((hi n - lo n) / d) (X n).card)
      hU hfacts (hint x.1 hh) hP.scale hhi (hends x.1).1 (hends x.1).2 hde hm with h | h
    · left
      linear_combination h
    · right
      linear_combination h
  -- The projection bound of the type `(1, 2)`.
  have hproj : d = 1 → j = 2 → 6 * P (7 / 30) ≤ a + max 0 (w - a) + max 0 (2 * w - a) := by
    rintro rfl rfl
    norm_num at hdjw hwdj
    refine trim_projection (S := S) hU ?_ hXlim hwlim hhi hdjw hwdj
    filter_upwards [hstruct, hev] with n ⟨hn0, _, hnS, hc, hloX, hhiX, hsub, hXS, hhin⟩
      ⟨hstep, _, _⟩
    refine ⟨hnS, hXS, hloX, hhiX, hsub, hstep, hc, ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have : ((4 * hi n : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast this
  exact trimCheck d j hd1 hj1 hdj a w (P (7 / 30)) haLo haw hlt hdjw hwdj hwords hproj

/-- **A13 (Trim).** On multiples of `6`, a submonoid omitting `n` whose least positive member is
at least `(1/10 - o(1)) n` has at most `(max (1/30) (s - 1/5) + o(1)) n` positive members through
`sn`, for every cutoff `s`. Rows 0, 19 and 25 use it for minima of at least `1/10`. -/
theorem trim_le_max (s aHi : ℝ) :
    ScaledPrefixBound 6 s (max (1 / 30) (s - 1 / 5)) (1 / 10) aHi := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hlt => ?_
  have h := (trim aHi).profile_le hP hS haLo haHi
  rcases le_total s (7 / 30) with hs | hs
  · have := profile_monotone hP.toIsProfile hs
    linarith [le_max_left (1 / 30 : ℝ) (s - 1 / 5)]
  · have := profile_sub_le hP.toIsProfile hs
    linarith [le_max_right (1 / 30 : ℝ) (s - 1 / 5)]

end Erdos361.Anchors
