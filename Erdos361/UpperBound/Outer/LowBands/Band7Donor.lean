module

public import Erdos361.UpperBound.Outer.Rows
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Outer.Bands.CoupledRows
import Erdos361.UpperBound.Outer.Bands.ProjectionCounts
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The donor window of band seven

When the top quotient order of the row at a cutoff `s > a` diverges along the ultrafilter and
every such quotient obeys the rank bound at arity `k`, the last stretch `(s - a, s]` of the
profile gains at most `a/k` (`profile_le_add_of_topCap`): the members of the stretch are a row
modulo the least positive member, and the row projects onto the quotient with ratio
`1/k + 1/d`.

At band seven the residual cover with a diverging top closes only up to the normalized minimum
`7/108`, and the join trim only from `1/12`. Between them the profile closes at the baseline
`1/72` (`band7_donor_le`). If the join `5/36` exceeds the baseline, the top cap leaves a mass
`p > 1/72 - a/7 ≥ (5/36 - 2a)/2` below the cutoff `5/36 - a`, so the short donor there has one
difference step and Lev parameter 1, and fills the blocks of `h` copies between the scales
`α_h = h a + 2w - 2p` and `ζ_h = h a + (h - 2) w + 2p`. A member `y` of the last stretch with
`m y` plus a block member equal to the target would put the target in the submonoid, so the
stretch avoids `[(1 - ζ_h)/m, (1 - α_h)/m]` for `(h, m) = (11, 3), (13, 1), (9, 3)`. The four
gaps left by these intervals, with the mass `p`, are at most `1/72` on the whole window. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- Naturals whose ratios to `n` lie in `[lo, hi]` number at most `n max(hi - lo, 0) + 1`. -/
private theorem card_div_le_of_ratio_mem {X : Finset ℕ} {n : ℕ} (hn : 0 < n) {lo hi : ℝ}
    (h : ∀ y ∈ X, lo ≤ (y : ℝ) / n ∧ (y : ℝ) / n ≤ hi) :
    (X.card : ℝ) / n ≤ max (hi - lo) 0 + 1 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases X.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  have hsub : X ⊆ Finset.Icc (X.min' hne) (X.max' hne) := fun y hy =>
    Finset.mem_Icc.mpr ⟨X.min'_le y hy, X.le_max' y hy⟩
  have hc : X.card + X.min' hne ≤ X.max' hne + 1 := by
    have := (Finset.card_le_card hsub).trans (Nat.card_Icc _ _).le
    have := X.min'_le _ (X.max'_mem hne)
    omega
  have hcR : (X.card : ℝ) ≤ X.max' hne - X.min' hne + 1 := by
    have : (X.card : ℝ) + X.min' hne ≤ X.max' hne + 1 := by exact_mod_cast hc
    linarith
  have hlo := (h _ (X.min'_mem hne)).1
  have hhi := (h _ (X.max'_mem hne)).2
  calc (X.card : ℝ) / n ≤ (X.max' hne - X.min' hne + 1) / n :=
        div_le_div_of_nonneg_right hcR hnR.le
    _ = (X.max' hne : ℝ) / n - (X.min' hne : ℝ) / n + 1 / n := by ring
    _ ≤ max (hi - lo) 0 + 1 / n := by linarith [le_max_left (hi - lo) 0]

/-- Naturals whose ratios to `n` lie in `[l, r]` and avoid the three closed intervals
`[c₁, e₁]`, `[c₂, e₂]` and `[c₃, e₃]` number at most `n` times the four gaps `c₁ - l`,
`c₂ - e₁`, `c₃ - e₂` and `r - e₃`, plus 4. -/
private theorem card_div_le_of_avoids {X : Finset ℕ} {n : ℕ} (hn : 0 < n)
    {l r c₁ e₁ c₂ e₂ c₃ e₃ : ℝ} (hX : ∀ y ∈ X, l ≤ (y : ℝ) / n ∧ (y : ℝ) / n ≤ r)
    (h₁ : ∀ y ∈ X, ¬ (c₁ ≤ (y : ℝ) / n ∧ (y : ℝ) / n ≤ e₁))
    (h₂ : ∀ y ∈ X, ¬ (c₂ ≤ (y : ℝ) / n ∧ (y : ℝ) / n ≤ e₂))
    (h₃ : ∀ y ∈ X, ¬ (c₃ ≤ (y : ℝ) / n ∧ (y : ℝ) / n ≤ e₃)) :
    (X.card : ℝ) / n ≤
      max (c₁ - l) 0 + max (c₂ - e₁) 0 + max (c₃ - e₂) 0 + max (r - e₃) 0 + 4 / n := by
  classical
  set G₁ := X.filter fun y : ℕ => (y : ℝ) / n < c₁
  set G₂ := X.filter fun y : ℕ => e₁ < (y : ℝ) / n ∧ (y : ℝ) / n < c₂
  set G₃ := X.filter fun y : ℕ => e₂ < (y : ℝ) / n ∧ (y : ℝ) / n < c₃
  set G₄ := X.filter fun y : ℕ => e₃ < (y : ℝ) / n
  have hsub : X ⊆ G₁ ∪ G₂ ∪ G₃ ∪ G₄ := by
    intro y hy
    simp only [G₁, G₂, G₃, G₄, Finset.mem_union, Finset.mem_filter]
    by_cases g₁ : (y : ℝ) / n < c₁
    · exact Or.inl (Or.inl (Or.inl ⟨hy, g₁⟩))
    have f₁ : e₁ < (y : ℝ) / n := not_le.mp fun h => h₁ y hy ⟨not_lt.mp g₁, h⟩
    by_cases g₂ : (y : ℝ) / n < c₂
    · exact Or.inl (Or.inl (Or.inr ⟨hy, f₁, g₂⟩))
    have f₂ : e₂ < (y : ℝ) / n := not_le.mp fun h => h₂ y hy ⟨not_lt.mp g₂, h⟩
    by_cases g₃ : (y : ℝ) / n < c₃
    · exact Or.inl (Or.inr ⟨hy, f₂, g₃⟩)
    exact Or.inr ⟨hy, not_le.mp fun h => h₃ y hy ⟨not_lt.mp g₃, h⟩⟩
  have hcard : X.card ≤ G₁.card + G₂.card + G₃.card + G₄.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have k₁ := card_div_le_of_ratio_mem hn (lo := l) (hi := c₁) (X := G₁) fun y hy => by
    obtain ⟨hy, hc⟩ := Finset.mem_filter.mp hy
    exact ⟨(hX y hy).1, hc.le⟩
  have k₂ := card_div_le_of_ratio_mem hn (lo := e₁) (hi := c₂) (X := G₂) fun y hy => by
    obtain ⟨-, he, hc⟩ := Finset.mem_filter.mp hy
    exact ⟨he.le, hc.le⟩
  have k₃ := card_div_le_of_ratio_mem hn (lo := e₂) (hi := c₃) (X := G₃) fun y hy => by
    obtain ⟨-, he, hc⟩ := Finset.mem_filter.mp hy
    exact ⟨he.le, hc.le⟩
  have k₄ := card_div_le_of_ratio_mem hn (lo := e₃) (hi := r) (X := G₄) fun y hy => by
    obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
    exact ⟨he.le, (hX y hy).2⟩
  have hcR : (X.card : ℝ) / n ≤ G₁.card / n + G₂.card / n + G₃.card / n + G₄.card / n := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hnR.le
  have h4 : (4 : ℝ) / n = 1 / n + 1 / n + 1 / n + 1 / n := by ring
  linarith

/-- A member `y` with `n - m y` in a block `[A, Z]` of members, where `A > 0`, would put the
target `n` in the submonoid, so the ratio `y/n` avoids `[(1 - Z/n)/m, (1 - A/n)/m]`. -/
private theorem not_ratio_mem_of_block {S : AddSubmonoid ℕ} {n m y : ℕ} {A Z : ℝ} (hn : 0 < n)
    (hm : 0 < m) (hmiss : n ∉ S) (hy : y ∈ S) (hA : 0 < A / n)
    (hblock : ∀ z : ℕ, A ≤ z → (z : ℝ) ≤ Z → z ∈ S) :
    ¬ ((1 - Z / n) / m ≤ (y : ℝ) / n ∧ (y : ℝ) / n ≤ (1 - A / n) / m) := by
  rintro ⟨h₁, h₂⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hA' : 0 < A := by
    have := mul_pos hA hnR
    rwa [div_mul_cancel₀ _ hnR.ne'] at this
  rw [div_le_div_iff₀ hmR hnR, sub_mul, one_mul, div_mul_cancel₀ _ hnR.ne'] at h₁
  rw [div_le_div_iff₀ hnR hmR, sub_mul, one_mul, div_mul_cancel₀ _ hnR.ne'] at h₂
  have hlt : m * y < n := by exact_mod_cast (show (m : ℝ) * y < n by linarith)
  have hzR : ((n - m * y : ℕ) : ℝ) = n - m * y := by rw [Nat.cast_sub hlt.le, Nat.cast_mul]
  have hz : n - m * y ∈ S := hblock _ (by rw [hzR]; linarith) (by rw [hzR]; linarith)
  have hsum := add_mem (nsmul_mem hy m) hz
  rw [smul_eq_mul, Nat.add_sub_of_le hlt.le] at hsum
  exact hmiss hsum

/-- **Top cap.** If for every bound `D` the row at a cutoff `s > a` eventually has a quotient of
order at least `D` dividing the least positive member and obeying the rank bound at arity `k`,
the profile gains at most `a/k` over `(s - a, s]`. The members through `s n` are the row modulo
`x_n` and the members through `s n - x_n`, and the row has at most `x_n (1/k + 1/d)` residues. -/
theorem profile_le_add_of_topCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) {k : ℕ} (hk : 0 < k) (has : a < s)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (htop : ∀ D : ℕ, ∀ᶠ n : ℕ in U, ∃ d, D ≤ d ∧ d ∣ leastPositive (S n) ∧
      k * ((rowResidues (S n) d ⌊s * n⌋₊).card - 1) + 2 ≤ d) :
    P s ≤ a / k + P (s - a) := by
  have hl := hP.le_atTop
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun n => by positivity)
  have hE : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hsub := hE.sub hP.scale
  have hgap : ∀ᶠ n : ℕ in U, leastPositive (S n) ≤ ⌊s * n⌋₊ := by
    filter_upwards [hsub.eventually (lt_mem_nhds (sub_pos.mpr has)),
      hl (eventually_gt_atTop 0)] with n hn hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [← sub_div, div_pos_iff_of_pos_right hnR, sub_pos] at hn
    exact_mod_cast hn.le
  have hrest : Tendsto (fun n : ℕ =>
      (semigroupPrefixCard (S n) (⌊s * n⌋₊ - leastPositive (S n)) : ℝ) / n) U
      (𝓝 (P (s - a))) := by
    refine profileAlongCutoffs (U : Filter ℕ) S P hP.toIsProfile _ _ (hsub.congr' ?_)
    filter_upwards [hgap] with n hn
    rw [Nat.cast_sub hn, sub_div]
  have hbound (D : ℕ) (hD : 1 ≤ D) : P s ≤ a / k + a / D + P (s - a) := by
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    refine le_of_tendsto_of_tendsto (hP.tendsto s)
      (((hP.scale.div_const k).add (hP.scale.div_const D)).add hrest) ?_
    filter_upwards [hl (eventually_gt_atTop 0), hx, htop D] with n hn0 hx0 ⟨d, hdD, hdx, hrank⟩
    set x := leastPositive (S n)
    set E := ⌊s * n⌋₊
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hxS : x ∈ S n := leastPositive_mem hx0
    have hd0 : 0 < d := by omega
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
    have hid := card_rowResidues_add (T := E) hxS hx0
    have hproj := row_card_mul_le_projectedBandRow (S := S n) (Y := E) hx0 hd0 hdx
    rw [projectedBandRow_eq_image, image_cast_rowResidues hdx] at hproj
    have hsub1 := Nat.mul_sub_one k (rowResidues (S n) d E).card
    have hrank' : k * (rowResidues (S n) d E).card ≤ d + k := by omega
    have hcount : semigroupPrefixCard (S n) E ≤
        (rowResidues (S n) x E).card + semigroupPrefixCard (S n) (E - x) := by
      split_ifs at hid <;> omega
    have e₁ : ((rowResidues (S n) x E).card : ℝ) * d ≤ (rowResidues (S n) d E).card * x := by
      exact_mod_cast hproj
    have e₂ : (k : ℝ) * (rowResidues (S n) d E).card ≤ d + k := by exact_mod_cast hrank'
    have e₃ := mul_le_mul_of_nonneg_right e₁ hkR.le
    have e₄ := mul_le_mul_of_nonneg_right e₂ hxR.le
    have hrow : ((rowResidues (S n) x E).card : ℝ) ≤ x / k + x / d := by
      rw [div_add_div _ _ hkR.ne' hdR.ne', le_div_iff₀ (by positivity)]
      linarith
    have hxd : (x : ℝ) / d ≤ x / D :=
      div_le_div_of_nonneg_left hxR.le hDR (by exact_mod_cast hdD)
    have hcR : (semigroupPrefixCard (S n) E : ℝ) ≤
        x / k + x / D + semigroupPrefixCard (S n) (E - x) := by
      have : (semigroupPrefixCard (S n) E : ℝ) ≤
          (rowResidues (S n) x E).card + semigroupPrefixCard (S n) (E - x) := by
        exact_mod_cast hcount
      linarith
    calc prefixDensity (S n) n s = (semigroupPrefixCard (S n) E : ℝ) / n := rfl
      _ ≤ (x / k + x / D + semigroupPrefixCard (S n) (E - x)) / n :=
        div_le_div_of_nonneg_right hcR hnR.le
      _ = (x : ℝ) / n / k + (x : ℝ) / n / D + (semigroupPrefixCard (S n) (E - x) : ℝ) / n := by
        ring
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨D, hD⟩ := exists_nat_gt (a / ε)
  have hDR : (0 : ℝ) < D := (div_nonneg ha hε.le).trans_lt hD
  have hD1 : 1 ≤ D := by exact_mod_cast hDR
  have hsmall : a / D < ε := by
    rw [div_lt_iff₀ hε] at hD
    rw [div_lt_iff₀ hDR]
    linarith
  linarith [hbound D hD1]

/-- On the polytope of the donor window the mass below the cutoff `5/36 - a` and the four gaps
left in the last stretch by the blocks of 11, 13 and 9 copies sum to at most `1/72`. Each of
the sixteen linear pieces of the gaps is bounded on the polytope. -/
private theorem band7_donor_gap {a w p α₉ ζ₉ α₁₁ ζ₁₁ α₁₃ ζ₁₃ : ℝ} (ha : 7 / 108 ≤ a)
    (hp : 1 / 72 - a / 7 ≤ p) (hpw : p ≤ w) (hw : w ≤ 2 * p) (hwa : w ≤ 5 / 36 - 2 * a)
    (h₉ : α₉ = 9 * a + 2 * w - 2 * p) (k₉ : ζ₉ = 9 * a + 7 * w + 2 * p)
    (h₁₁ : α₁₁ = 11 * a + 2 * w - 2 * p) (k₁₁ : ζ₁₁ = 11 * a + 9 * w + 2 * p)
    (h₁₃ : α₁₃ = 13 * a + 2 * w - 2 * p) (k₁₃ : ζ₁₃ = 13 * a + 11 * w + 2 * p) :
    p + (max ((1 - ζ₁₁) / 3 - (5 / 36 - a)) 0 + max (1 - ζ₁₃ - (1 - α₁₁) / 3) 0 +
      max ((1 - ζ₉) / 3 - (1 - α₁₃)) 0 + max (5 / 36 - (1 - α₉) / 3) 0) ≤ 1 / 72 := by
  subst h₉ k₉ h₁₁ k₁₁ h₁₃ k₁₃
  rcases max_choice ((1 - (11 * a + 9 * w + 2 * p)) / 3 - (5 / 36 - a)) 0 with e₁ | e₁ <;>
  rcases max_choice (1 - (13 * a + 11 * w + 2 * p) - (1 - (11 * a + 2 * w - 2 * p)) / 3) 0
    with e₂ | e₂ <;>
  rcases max_choice ((1 - (9 * a + 7 * w + 2 * p)) / 3 - (1 - (13 * a + 2 * w - 2 * p))) 0
    with e₃ | e₃ <;>
  rcases max_choice (5 / 36 - (1 - (9 * a + 2 * w - 2 * p)) / 3) 0 with e₄ | e₄ <;>
  · rw [e₁, e₂, e₃, e₄]
    linarith

/-- **The donor window of band seven.** With normalized minimum `7/108 ≤ a ≤ 1/12` and the top
cap `P(5/36) ≤ a/7 + P(5/36 - a)`, the profile at the join is at most the baseline `1/72`. -/
theorem band7_donor_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 7 / 108 ≤ a) (ha' : a ≤ 1 / 12)
    (htop : P (5 / 36) ≤ a / 7 + P (5 / 36 - a)) : P (5 / 36) ≤ 1 / 72 := by
  have hl := hP.le_atTop
  by_contra! hlt
  have hp0 : 0 < P (5 / 36 - a) := by linarith
  obtain ⟨w, d, j, ρ, hw0, hwt, hd1, hj1, hdj, hwd, -, hblock⟩ :=
    shortDonor_levBlock hP (t := 5 / 36 - a) (by linarith) hp0
  -- The mass exceeds half the span, so the difference step and the Lev parameter are 1.
  have hdj2 : (d : ℝ) * j < 2 := by
    by_contra! h2
    have : 2 * P (5 / 36 - a) ≤ w := (mul_le_mul_of_nonneg_right h2 hp0.le).trans hdj
    linarith
  have hdj1 : d * j = 1 := by
    have h2 : d * j < 2 := by exact_mod_cast hdj2
    have h0 := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < j)
    omega
  obtain rfl := Nat.eq_one_of_mul_eq_one_right hdj1
  obtain rfl := Nat.eq_one_of_mul_eq_one_left hdj1
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  simp only [Nat.cast_one, one_mul] at hdj hwd
  have hblk (h : ℕ) (hh : 2 ≤ h) : ∃ A Z : ℕ → ℝ,
      Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * w - 2 * P (5 / 36 - a))) ∧
      Tendsto (fun n => Z n / n) U (𝓝 (h * a + (h - 2) * w + 2 * P (5 / 36 - a))) ∧
      ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n := by
    obtain ⟨A, Z, hA, hZ, hmem⟩ := hblock h (by omega)
    refine ⟨A, Z, ?_, ?_, hmem.mono fun n hn z h₁ h₂ => hn z (Subsingleton.elim _ _) h₁ h₂⟩
    · convert hA using 2
      simp only [Nat.cast_one]
      ring
    · convert hZ using 2
      simp only [Nat.cast_one]
      ring
  obtain ⟨A₁₁, Z₁₁, hA₁₁, hZ₁₁, hm₁₁⟩ := hblk 11 (by norm_num)
  obtain ⟨A₁₃, Z₁₃, hA₁₃, hZ₁₃, hm₁₃⟩ := hblk 13 (by norm_num)
  obtain ⟨A₉, Z₉, hA₉, hZ₉, hm₉⟩ := hblk 9 (by norm_num)
  generalize hα₁₁ : ((11 : ℕ) : ℝ) * a + 2 * w - 2 * P (5 / 36 - a) = α₁₁ at hA₁₁
  generalize hζ₁₁ : ((11 : ℕ) : ℝ) * a + ((11 : ℕ) - 2) * w + 2 * P (5 / 36 - a) = ζ₁₁ at hZ₁₁
  generalize hα₁₃ : ((13 : ℕ) : ℝ) * a + 2 * w - 2 * P (5 / 36 - a) = α₁₃ at hA₁₃
  generalize hζ₁₃ : ((13 : ℕ) : ℝ) * a + ((13 : ℕ) - 2) * w + 2 * P (5 / 36 - a) = ζ₁₃ at hZ₁₃
  generalize hα₉ : ((9 : ℕ) : ℝ) * a + 2 * w - 2 * P (5 / 36 - a) = α₉ at hA₉
  generalize hζ₉ : ((9 : ℕ) : ℝ) * a + ((9 : ℕ) - 2) * w + 2 * P (5 / 36 - a) = ζ₉ at hZ₉
  push_cast at hα₁₁ hζ₁₁ hα₁₃ hζ₁₃ hα₉ hζ₉
  -- The lower ends of the blocks are eventually positive.
  have hpos (α : ℝ) (A : ℕ → ℝ) (hα : 9 * a + 2 * w - 2 * P (5 / 36 - a) ≤ α)
      (hA : Tendsto (fun n => A n / n) U (𝓝 α)) : ∀ᶠ n : ℕ in U, 0 < A n / n :=
    hA.eventually (lt_mem_nhds (by linarith))
  have hL : Tendsto (fun n : ℕ => (⌊(5 / 36 - a) * n⌋₊ : ℝ) / n) U (𝓝 (5 / 36 - a)) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hR : Tendsto (fun n : ℕ => (⌊(5 / 36 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (5 / 36)) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have h4 : Tendsto (fun n : ℕ => (4 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 4).mono_left hl
  have hG : Tendsto (fun n : ℕ =>
      max ((1 - Z₁₁ n / n) / 3 - (⌊(5 / 36 - a) * n⌋₊ : ℝ) / n) 0 +
        max (1 - Z₁₃ n / n - (1 - A₁₁ n / n) / 3) 0 +
        max ((1 - Z₉ n / n) / 3 - (1 - A₁₃ n / n)) 0 +
        max ((⌊(5 / 36 : ℝ) * n⌋₊ : ℝ) / n - (1 - A₉ n / n) / 3) 0 + 4 / n) U
      (𝓝 (max ((1 - ζ₁₁) / 3 - (5 / 36 - a)) 0 + max (1 - ζ₁₃ - (1 - α₁₁) / 3) 0 +
        max ((1 - ζ₉) / 3 - (1 - α₁₃)) 0 + max (5 / 36 - (1 - α₉) / 3) 0 + 0)) :=
    (((((((tendsto_const_nhds.sub hZ₁₁).div_const 3).sub hL).max tendsto_const_nhds).add
      (((tendsto_const_nhds.sub hZ₁₃).sub
        ((tendsto_const_nhds.sub hA₁₁).div_const 3)).max tendsto_const_nhds)).add
      ((((tendsto_const_nhds.sub hZ₉).div_const 3).sub
        (tendsto_const_nhds.sub hA₁₃)).max tendsto_const_nhds)).add
      ((hR.sub ((tendsto_const_nhds.sub hA₉).div_const 3)).max tendsto_const_nhds)).add h4
  -- The members of the last stretch avoid the three intervals.
  have hev : ∀ᶠ n : ℕ in U,
      prefixDensity (S n) n (5 / 36) - prefixDensity (S n) n (5 / 36 - a) ≤
      max ((1 - Z₁₁ n / n) / 3 - (⌊(5 / 36 - a) * n⌋₊ : ℝ) / n) 0 +
        max (1 - Z₁₃ n / n - (1 - A₁₁ n / n) / 3) 0 +
        max ((1 - Z₉ n / n) / 3 - (1 - A₁₃ n / n)) 0 +
        max ((⌊(5 / 36 : ℝ) * n⌋₊ : ℝ) / n - (1 - A₉ n / n) / 3) 0 + 4 / n := by
    filter_upwards [hP.omits, hl (eventually_gt_atTop 0), hm₁₁, hm₁₃, hm₉,
      hpos α₁₁ A₁₁ (by linarith) hA₁₁, hpos α₁₃ A₁₃ (by linarith) hA₁₃,
      hpos α₉ A₉ (by linarith) hA₉] with n hmiss hn0 hb₁₁ hb₁₃ hb₉ hp₁₁ hp₁₃ hp₉
    classical
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hLR : ⌊(5 / 36 - a) * n⌋₊ ≤ ⌊(5 / 36 : ℝ) * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) hnR.le)
    simp only [prefixDensity]
    rw [semigroupPrefixCard_eq_add (S n) hLR, Nat.cast_add, add_div, add_sub_cancel_left]
    refine card_div_le_of_avoids hn0 (fun y hy => ?_)
      (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
      exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hlo.le) hnR.le,
        div_le_div_of_nonneg_right (by exact_mod_cast hhi) hnR.le⟩
    · have := not_ratio_mem_of_block (m := 3) hn0 (by norm_num) hmiss
        (Finset.mem_filter.mp hy).2 hp₁₁ hb₁₁
      rwa [Nat.cast_ofNat] at this
    · have := not_ratio_mem_of_block (m := 1) hn0 (by norm_num) hmiss
        (Finset.mem_filter.mp hy).2 hp₁₃ hb₁₃
      rwa [Nat.cast_one, div_one, div_one] at this
    · have := not_ratio_mem_of_block (m := 3) hn0 (by norm_num) hmiss
        (Finset.mem_filter.mp hy).2 hp₉ hb₉
      rwa [Nat.cast_ofNat] at this
  have hlim := le_of_tendsto_of_tendsto
    ((hP.tendsto (5 / 36)).sub (hP.tendsto (5 / 36 - a))) hG hev
  have hgap := band7_donor_gap (p := P (5 / 36 - a)) (α₉ := α₉) (ζ₉ := ζ₉) (α₁₁ := α₁₁)
    (ζ₁₁ := ζ₁₁) (α₁₃ := α₁₃) (ζ₁₃ := ζ₁₃) ha (by linarith) hdj (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

end Erdos361
