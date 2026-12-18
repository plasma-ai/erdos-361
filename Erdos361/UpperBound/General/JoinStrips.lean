module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Three hosts and five strips at a join cutoff

Let a unit-step donor of parameter one or two have `β = a + π + g` with `π > 0`, `g ≥ 0`, and
words `A_h = h a + 2g`, `Z_h = h β - 2g` for `h ∈ {5, 6}`. The words leave no members at scales
in the gaps `(1 - Z_h, 1 - A_h)` and the shoulder `((1 - Z₅)/2, (1 - A₅)/2)`, and the donor
leaves none in `(β, q)`. So the members up to `σ` lie in three hosts `[a, β]`,
`[1 - A₆, 1 - Z₅]` and `[1 - A₅, σ]`. Strips around `k/8` and `k/7` cover their ends, and the
reciprocal strip bound bounds the strips by their radii. With the middle segments bounded by
their lengths, `P(σ) ≤ 3 (1/7 - 1/8) + σ - 3/8 = σ - 9/28`. -/

@[expose] public section

open Filter Topology Set

namespace Erdos361

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A profile is continuous, since it is `1`-Lipschitz. -/
theorem IsProfile.continuous {l : Filter ℕ} [l.NeBot] (hP : IsProfile l S P) : Continuous P := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with h | h
  · have h₁ := profile_sub_le hP h
    have h₂ := profile_monotone hP h
    rw [abs_lt] at hy ⊢
    constructor <;> linarith
  · have h₁ := profile_sub_le hP h
    have h₂ := profile_monotone hP h
    rw [abs_lt] at hy ⊢
    constructor <;> linarith

/-- A profile constant on an open interval is constant on its closure. -/
theorem IsProfile.eq_of_const {l : Filter ℕ} [l.NeBot] (hP : IsProfile l S P) {lo hi : ℝ}
    (hlt : lo < hi) (hc : ∀ z w : ℝ, lo < z → z < hi → lo < w → w < hi → P z = P w) {x y : ℝ}
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) : P x = P y := by
  have hm : (lo + hi) / 2 ∈ Ioo lo hi := ⟨by linarith, by linarith⟩
  have heq : EqOn P (fun _ => P ((lo + hi) / 2)) (Ioo lo hi) := fun z hz =>
    hc z _ hz.1 hz.2 hm.1 hm.2
  have hcl := heq.closure hP.continuous continuous_const
  rw [closure_Ioo hlt.ne] at hcl
  rw [hcl hx, hcl hy]

/-- A profile rises by at most the positive part of the step. -/
theorem IsProfile.sub_le_max {l : Filter ℕ} [l.NeBot] (hP : IsProfile l S P) (x y : ℝ) :
    P y - P x ≤ max 0 (y - x) := by
  rcases le_total x y with h | h
  · exact (profile_sub_le hP h).trans (le_max_right _ _)
  · have := profile_monotone hP h
    exact (sub_nonpos.mpr this).trans (le_max_left _ _)

/-- The least positive member lies in the submonoid once it is positive. -/
theorem leastPositive_mem_of_pos {T : AddSubmonoid ℕ} (h : 0 < leastPositive T) :
    leastPositive T ∈ T := by
  by_cases hne : {x : ℕ | 0 < x ∧ x ∈ T}.Nonempty
  · exact (Nat.sInf_mem hne).2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [leastPositive, hne] at h

/-- One reciprocal strip used `k` times: if members have a limiting scale within `R` of the
center `c = 1/k`, the profile rises by at most `R` across `[c - R, c + R]`. -/
theorem strip_le_of_copies (hP : StandingProfile U S P a) {k : ℕ} (hk : 2 ≤ k) {c R : ℝ}
    (hc : k * c = 1) (hR : 0 ≤ R) {z : ℕ → ℕ} {ζ : ℝ} (hz : ∀ᶠ n in U, z n ∈ S n)
    (hzζ : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ)) (hζ₁ : c - R ≤ ζ) (hζ₂ : ζ ≤ c + R) :
    P (c + R) - P (c - R) ≤ R := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h := reciprocalStrips U S P a k (fun _ => c) (fun _ => R) hP hk
    (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hc)
    (fun _ => hR) (fun _ => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith)
    (fun _ => ⟨z, ζ, hz, hzζ, hζ₁, hζ₂⟩)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by linarith)

/-- **Three hosts and five strips.** Let the donor have unit step, Lev parameter `j ≤ 2`,
positive mass and limiting maximum `β = a + π + g` with `π > 0`, `g ≥ 0`, and let its words have
`A_h = h a + 2 g`, `Z_h = h β - 2 g`. With `W = (1 - 7a)/3`, `δ₈ = a - 1/8` and `δ₇ = 1/7 - β`,
suppose (i) `8 a + 2 g ≥ 1` and `7 β - 2 g ≤ 1`; (ii) `5 π + 3 g > W` and `12 π + 6 g > 3 W`;
(iii) `(-δ₈)₊ + |δ₇| ≤ 1/56`, `6 δ₈ + 2 g + max(2 |δ₇|, 5 δ₇ + 2 g) ≤ 1/28` and
`5 δ₈ + 2 g ≤ σ - 3/8`. Then `P(σ) ≤ σ - 9/28`. -/
theorem profile_le_of_strips (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
    (hp : 0 < P ((1 - 4 * a) / 3)) {j : ℕ} (hj : j ≤ 2) (hType : DonorType U S 1 j) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) {π g : ℝ}
    (hπ : 0 < π) (hg : 0 ≤ g) (hβπ : β = a + π + g)
    (hA : ∀ h : ℝ, h * a + 2 * j * (β - a) - j * (j + 1) * 1 * P ((1 - 4 * a) / 3) =
      h * a + 2 * g)
    (hZ : ∀ h : ℝ, h * a + (h - 2 * j) * (β - a) + j * (j + 1) * 1 * P ((1 - 4 * a) / 3) =
      h * β - 2 * g)
    (hi₁ : 1 ≤ 8 * a + 2 * g) (hi₂ : 7 * β - 2 * g ≤ 1)
    (hii₁ : (1 - 7 * a) / 3 < 5 * π + 3 * g) (hii₂ : 1 - 7 * a < 12 * π + 6 * g) {σ : ℝ}
    (hiii₁ : max 0 (1 / 8 - a) + |1 / 7 - β| ≤ 1 / 56)
    (hiii₂ : 6 * (a - 1 / 8) + 2 * g + max (2 * |1 / 7 - β|) (5 * (1 / 7 - β) + 2 * g) ≤ 1 / 28)
    (hiii₃ : 5 * (a - 1 / 8) + 2 * g ≤ σ - 3 / 8) : P σ ≤ σ - 9 / 28 := by
  classical
  have hPr := hP.toIsProfile
  have hl := hP.le_atTop
  obtain ⟨-, -, -, -, hβq⟩ := donorType_bounds hP ha₀ ha hp hType hβ
  -- The words `h D_n + k z_n` leave gaps for members `z_n`.
  have hgap (h : ℕ) (hh : 2 * j ≤ h) (k : ℕ) (hk : 1 ≤ k) :
      ∀ z w : ℝ, (1 - (h * β - 2 * g)) / k < z → z < (1 - (h * a + 2 * g)) / k →
        (1 - (h * β - 2 * g)) / k < w → w < (1 - (h * a + 2 * g)) / k → P z = P w := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    refine (exclusion U S P _ _ hPr hP.omits fun z ζ hζ₁ hζ₂ hz hzζ => ?_).2
    exfalso
    have hw := donorWord_omitted hP ha₀ ha hp hType hβ hh (g := fun n => k * z n)
      (γ := k * ζ) (hz.mono fun n hn => by simpa using (S n).nsmul_mem hn k)
      ((hzζ.const_mul (k : ℝ)).congr fun n => by push_cast; ring)
      (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    rw [div_lt_iff₀ hk'] at hζ₁
    rw [lt_div_iff₀ hk'] at hζ₂
    have h₁ := hA h
    have h₂ := hZ h
    push_cast at hw
    rcases hw with hw | hw <;> linarith
  -- The donor leaves no members in `(β, q)`.
  have hdonorGap : ∀ z w : ℝ, β < z → z < (1 - 4 * a) / 3 → β < w → w < (1 - 4 * a) / 3 →
      P z = P w := by
    refine (exclusion U S P _ _ hPr hP.omits fun z ζ hζ₁ hζ₂ hz hzζ => ?_).2
    exfalso
    have hcut := donorUpperCutoff_tendsto hl hP.scale ha
    obtain ⟨n, hzn, hlo, hhi, hb⟩ := (hz.and ((hP.scale.eventually_lt hzζ (by
      linarith)).and ((hzζ.eventually_lt hcut hζ₂).and (hβ.eventually_lt hzζ hζ₁)))).exists
    have hn : (0 : ℝ) < n := by
      by_contra hn
      have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg n)
      rw [hn0, div_zero, div_zero] at hlo
      exact lt_irrefl _ hlo
    rw [div_lt_div_iff_of_pos_right hn] at hlo hhi hb
    have hzD : z n ∈ donor (S n) n := by
      unfold donor
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hzn⟩
      · exact_mod_cast hlo.le
      · exact_mod_cast hhi.le
    have := Finset.le_sup (f := id) hzD
    have : (z n : ℝ) ≤ ((donor (S n) n).sup id : ℕ) := by exact_mod_cast this
    linarith
  -- Step 1: radii and witnesses.
  have hR₁ : 0 ≤ max 0 (1 / 8 - a) := le_max_left _ _
  have hR₁a := le_max_right 0 (1 / 8 - a)
  have hR₁' : 0 ≤ |1 / 7 - β| := abs_nonneg _
  have hδ₇ := abs_le.mp (le_refl |1 / 7 - β|)
  have hR₂' : 2 * |1 / 7 - β| ≤ max (2 * |1 / 7 - β|) (5 * (1 / 7 - β) + 2 * g) := le_max_left _ _
  have hR₂'' : 5 * (1 / 7 - β) + 2 * g ≤ max (2 * |1 / 7 - β|) (5 * (1 / 7 - β) + 2 * g) :=
    le_max_right _ _
  set R₁ := max 0 (1 / 8 - a) with hR₁def
  set R₁' := |1 / 7 - β| with hR₁'def
  set R₂ := 6 * (a - 1 / 8) + 2 * g with hR₂def
  set R₃ := 5 * (a - 1 / 8) + 2 * g with hR₃def
  set R₂' := max (2 * |1 / 7 - β|) (5 * (1 / 7 - β) + 2 * g) with hR₂'def
  clear_value R₁ R₁' R₂ R₃ R₂'
  have h2a : |2 * a - 1 / 4| ≤ R₂ := by
    rw [abs_le]
    rcases le_total 0 (a - 1 / 8) with h | h <;> constructor <;>
      linarith only [hR₂def, hi₁, hg, h]
  have h3a : |3 * a - 3 / 8| ≤ R₃ := by
    rw [abs_le]
    rcases le_total 0 (a - 1 / 8) with h | h <;> constructor <;>
      linarith only [hR₃def, hi₁, hg, h]
  have hR₂ : 0 ≤ R₂ := (abs_nonneg _).trans h2a
  have hR₃ : 0 ≤ R₃ := (abs_nonneg _).trans h3a
  have hR₂₃ : R₂ ≤ 2 * R₃ := by
    rcases le_total 0 (a - 1 / 8) with h | h <;> linarith only [hR₂def, hR₃def, hi₁, hg, h]
  have hR₂'0 : 0 ≤ R₂' := by linarith only [hR₂', hR₁']
  -- The witnesses: multiples of `x_n` and of `b_n`.
  have hx (k : ℕ) : (∀ᶠ n in U, k * leastPositive (S n) ∈ S n) ∧
      Tendsto (fun n => ((k * leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (k * a)) := by
    refine ⟨?_, (hP.scale.const_mul (k : ℝ)).congr fun n => by push_cast; ring⟩
    filter_upwards [hP.scale.eventually (lt_mem_nhds ha₀)] with n hn
    have hpos : 0 < leastPositive (S n) := by
      have h := (div_pos_iff.mp hn).resolve_right fun h => (Nat.cast_nonneg n).not_gt h.2
      exact_mod_cast h.1
    simpa using (S n).nsmul_mem (leastPositive_mem_of_pos hpos) k
  have hbS : ∀ᶠ n in U, (donor (S n) n).sup id ∈ S n :=
    (donor_extrema (donorCard_tendsto hP ha₀ ha) hp).mono fun n h =>
      (Finset.mem_filter.mp h.2.1).2
  have hb (k : ℕ) : (∀ᶠ n in U, k * (donor (S n) n).sup id ∈ S n) ∧
      Tendsto (fun n => ((k * (donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 (k * β)) :=
    ⟨hbS.mono fun n h => by simpa using (S n).nsmul_mem h k,
      (hβ.const_mul (k : ℝ)).congr fun n => by push_cast; ring⟩
  -- Step 5: the five strip inequalities.
  have hS₁ : P (1 / 8 + R₁) - P (1 / 8 - R₁) ≤ R₁ := by
    rcases le_total (1 / 8) a with h | h
    · have : R₁ = 0 := by rw [hR₁def]; exact max_eq_left (by linarith only [h])
      rw [this]
      simp
    · have hR : R₁ = 1 / 8 - a := by rw [hR₁def]; exact max_eq_right (by linarith only [h])
      exact strip_le_of_copies hP (k := 8) (by norm_num) (by norm_num) hR₁ (hx 1).1 (hx 1).2
        (by push_cast; linarith only [hR]) (by push_cast; linarith only [hR, h])
  have hS₂ := strip_le_of_copies hP (k := 4) (c := 1 / 4) (by norm_num) (by norm_num) hR₂
    (hx 2).1 (hx 2).2 (by push_cast; linarith only [(abs_le.mp h2a).1])
    (by push_cast; linarith only [(abs_le.mp h2a).2])
  have hS₄ := strip_le_of_copies hP (k := 7) (c := 1 / 7) (by norm_num) (by norm_num) hR₁'
    (hb 1).1 (hb 1).2 (by push_cast; linarith only [hδ₇.2])
    (by push_cast; linarith only [hδ₇.1])
  have hS₃ : (P (1 / 4 + R₂) - P (1 / 4 - R₂)) + 2 * (P (3 / 8 + R₃) - P (3 / 8 - R₃)) ≤
      R₂ + 2 * R₃ := by
    have h := reciprocalStrips U S P a 3 ![1 / 4, 3 / 8, 3 / 8] ![R₂, R₃, R₃] hP (by norm_num)
      (by simp only [Fin.sum_univ_three]; norm_num)
      (fun i => by fin_cases i <;> simpa)
      (fun i => by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        fin_cases i <;> simp <;> linarith only [hR₂, hR₃, hR₂₃])
      (fun i => by
        fin_cases i
        · exact ⟨_, _, (hx 2).1, (hx 2).2, by push_cast; linarith only [(abs_le.mp h2a).1],
            by push_cast; linarith only [(abs_le.mp h2a).2]⟩
        all_goals exact ⟨_, _, (hx 3).1, (hx 3).2,
          by push_cast; linarith only [(abs_le.mp h3a).1],
          by push_cast; linarith only [(abs_le.mp h3a).2]⟩)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    linarith only [h]
  have hS₅ : (P (1 / 7 + R₁') - P (1 / 7 - R₁')) + 3 * (P (2 / 7 + R₂') - P (2 / 7 - R₂')) ≤
      R₁' + 3 * R₂' := by
    have h := reciprocalStrips U S P a 4 ![1 / 7, 2 / 7, 2 / 7, 2 / 7] ![R₁', R₂', R₂', R₂'] hP
      (by norm_num) (by simp only [Fin.sum_univ_four]; norm_num)
      (fun i => by fin_cases i <;> simpa)
      (fun i => by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        fin_cases i <;> simp <;> linarith only [hR₁', hR₂'0, hR₂'])
      (fun i => by
        fin_cases i
        · exact ⟨_, _, (hb 1).1, (hb 1).2, by push_cast; linarith only [hδ₇.2],
            by push_cast; linarith only [hδ₇.1]⟩
        all_goals exact ⟨_, _, (hb 2).1, (hb 2).2, by push_cast; linarith only [hδ₇.2, hR₂'],
            by push_cast; linarith only [hδ₇.1, hR₂']⟩)
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
    linarith only [h]
  -- Steps 2–3: the gaps are flat, so `P(q) = P(β)` and `P(1 - A₆) = P(q)`.
  have hmono := profile_monotone hPr
  have hPβq : P ((1 - 4 * a) / 3) = P β := by
    rcases hβq.lt_or_eq with h | h
    · exact hPr.eq_of_const h hdonorGap ⟨h.le, le_rfl⟩ ⟨le_rfl, h.le⟩
    · rw [h]
  have hG₆ := hgap 6 (by omega) 1 le_rfl
  have hG₅ := hgap 5 (by omega) 1 le_rfl
  have hSig := hgap 5 (by omega) 2 (by norm_num)
  push_cast at hG₆ hG₅ hSig
  simp only [div_one] at hG₆ hG₅
  have hZ₆ : 1 - (6 * β - 2 * g) < 1 - (6 * a + 2 * g) := by linarith only [hβπ, hπ, hg]
  have hZ₅ : 1 - (5 * β - 2 * g) < 1 - (5 * a + 2 * g) := by linarith only [hβπ, hπ, hg]
  have hSig₁ : (1 - (5 * β - 2 * g)) / 2 < (1 - 4 * a) / 3 := by linarith only [hβπ, hii₁]
  have hSig₂ : 1 - (6 * β - 2 * g) < (1 - (5 * a + 2 * g)) / 2 := by
    linarith only [hβπ, hii₂]
  have hq₆ : (1 - 4 * a) / 3 ≤ 1 - (6 * a + 2 * g) := by linarith only [hβπ, hi₂, hπ, hg]
  have hPq : P (1 - (6 * a + 2 * g)) = P ((1 - 4 * a) / 3) := by
    rcases le_or_gt ((1 - 4 * a) / 3) (1 - (6 * β - 2 * g)) with h | h
    · rw [← hPr.eq_of_const hZ₆ hG₆ ⟨le_rfl, hZ₆.le⟩ ⟨hZ₆.le, le_rfl⟩]
      rcases h.lt_or_eq with h' | h'
      · exact hSig _ _ (by linarith only [hSig₁, h']) hSig₂ hSig₁
          (by linarith only [hSig₂, h'])
      · rw [h']
    · exact hPr.eq_of_const hZ₆ hG₆ ⟨hZ₆.le, le_rfl⟩ ⟨h.le, hq₆⟩
  -- Step 4: the three hosts.
  have hK₁ : P β - P a ≤ (P (1 / 8 + R₁) - P (1 / 8 - R₁)) +
      (P (1 / 7 + R₁') - P (1 / 7 - R₁')) + (1 / 56 - R₁ - R₁') := by
    have h₁ : P β ≤ P (1 / 7 + R₁') := hmono (by linarith only [hδ₇.1])
    have h₂ : P (1 / 8 - R₁) ≤ P a := hmono (by linarith only [hR₁a])
    have h₃ := hPr.sub_le_max (1 / 8 + R₁) (1 / 7 - R₁')
    rw [max_eq_right (by linarith only [hiii₁])] at h₃
    linarith only [h₁, h₂, h₃]
  have hK₂ : P (1 - (5 * a + 2 * g)) - P (1 - (6 * a + 2 * g)) ≤
      (P (1 / 4 + R₂) - P (1 / 4 - R₂)) + (P (2 / 7 + R₂') - P (2 / 7 - R₂')) +
        (1 / 28 - R₂ - R₂') := by
    have hI₂ : 0 ≤ P (1 / 4 + R₂) - P (1 / 4 - R₂) :=
      sub_nonneg.mpr (hmono (by linarith only [hR₂]))
    have hI₂' : 0 ≤ P (2 / 7 + R₂') - P (2 / 7 - R₂') :=
      sub_nonneg.mpr (hmono (by linarith only [hR₂'0]))
    rcases le_or_gt (1 - (6 * a + 2 * g)) (1 - (5 * β - 2 * g)) with h | h
    · rw [← hPr.eq_of_const hZ₅ hG₅ ⟨le_rfl, hZ₅.le⟩ ⟨hZ₅.le, le_rfl⟩]
      have h₁ : P (1 - (5 * β - 2 * g)) ≤ P (2 / 7 + R₂') := hmono (by linarith only [hR₂''])
      have h₂ : P (1 - (6 * a + 2 * g)) = P (1 / 4 - R₂) := by
        congr 1
        rw [hR₂def]
        ring
      have h₃ := hPr.sub_le_max (1 / 4 + R₂) (2 / 7 - R₂')
      rw [max_eq_right (by linarith only [hiii₂])] at h₃
      linarith only [h₁, h₂, h₃]
    · rw [hPr.eq_of_const hZ₅ hG₅ ⟨hZ₅.le, le_rfl⟩ ⟨h.le, by linarith only [ha₀]⟩]
      linarith only [hI₂, hI₂', hiii₂]
  have hK₃ : P σ - P (1 - (5 * a + 2 * g)) ≤ (P (3 / 8 + R₃) - P (3 / 8 - R₃)) +
      (σ - 3 / 8 - R₃) := by
    have h₁ : P (1 - (5 * a + 2 * g)) = P (3 / 8 - R₃) := by
      congr 1
      rw [hR₃def]
      ring
    have h₂ := profile_sub_le hPr (show 3 / 8 + R₃ ≤ σ by linarith only [hiii₃])
    linarith only [h₁, h₂]
  have hPa := profileZeroBelowScale U S P a hPr hP.scale a le_rfl
  linarith only [hK₁, hK₂, hK₃, hPa, hPβq, hPq, hS₁, hS₂, hS₃, hS₄, hS₅]

/-- The first separation gate from its four sign cases. -/
theorem strips_gate_one {x y c : ℝ} (h₀ : y ≤ c) (h₁ : -y ≤ c) (h₂ : x + y ≤ c)
    (h₃ : x - y ≤ c) : max 0 x + |y| ≤ c := by
  have hm₁ : max 0 x ≤ c - y := max_le (by linarith) (by linarith)
  have hm₂ : max 0 x ≤ c + y := max_le (by linarith) (by linarith)
  have hy : |y| ≤ c - max 0 x := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- The second separation gate from its three cases. -/
theorem strips_gate_two {s y g c : ℝ} (h₁ : s + 2 * y ≤ c) (h₂ : s - 2 * y ≤ c)
    (h₃ : s + (5 * y + 2 * g) ≤ c) : s + max (2 * |y|) (5 * y + 2 * g) ≤ c := by
  have hy : 2 * |y| ≤ c - s := by
    have := abs_le.mpr (⟨by linarith, by linarith⟩ : -((c - s) / 2) ≤ y ∧ y ≤ (c - s) / 2)
    linarith
  have := max_le hy (show 5 * y + 2 * g ≤ c - s by linarith)
  linarith

/-- **Reciprocal strips at the join.** At `σ = 59/140`, `B = 1/10` on eventual multiples of 420
with excess, the donor is not of type `(1,1)` for `19/156 ≤ a ≤ 25/196`, and not of type `(1,2)`
for `5/42 ≤ a ≤ 6/49`. -/
theorem not_donorType_strips_join (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    (19 / 156 ≤ a → a ≤ 25 / 196 → ¬ DonorType U S 1 1) ∧
      (5 / 42 ≤ a → a ≤ 6 / 49 → ¬ DonorType U S 1 2) := by
  have hsetup (ha₁ : 5 / 42 ≤ a) (ha₂ : a ≤ 25 / 196) :=
    joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  refine ⟨fun ha₁ ha₂ hType => ?_, fun ha₁ ha₂ hType => ?_⟩
  · obtain ⟨-, hL, hp⟩ := hsetup (by linarith) ha₂
    have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
    obtain ⟨-, -, hlo, hhi, hq⟩ :=
      donorType_bounds hP (by linarith) (by linarith) hp₀ hType hβ
    have hw (h : ℕ) (hh : 2 ≤ h) := donorWord_omitted hP (by linarith) (by linarith) hp₀
      hType hβ (h := h) (γ := 0) (by omega) (Eventually.of_forall fun n => (S n).zero_mem)
      (tendsto_const_nhds.congr fun n => by simp)
      (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h8 := hw 8 (by norm_num)
    have h7 := hw 7 (by norm_num)
    push_cast at h8 h7 hlo hhi
    set p := P ((1 - 4 * a) / 3)
    have hA8 : 1 ≤ 8 * a + 2 * (β - a - p) := by rcases h8 with h8 | h8 <;> linarith
    have hZ7 : 7 * β - 2 * (β - a - p) ≤ 1 := by rcases h7 with h7 | h7 <;> linarith
    have hmain := profile_le_of_strips hP (by linarith) (by linarith) hp₀ (j := 1)
      (by norm_num) hType hβ (π := p) (g := β - a - p) (σ := 59 / 140) (by linarith)
      (by linarith) (by ring) (fun h => by push_cast; ring) (fun h => by push_cast; ring) hA8
      hZ7 (by linarith) (by linarith)
      (strips_gate_one (by linarith) (by linarith) (by linarith) (by linarith))
      (strips_gate_two (by linarith) (by linarith) (by linarith)) (by linarith)
    linarith
  · obtain ⟨-, hL, hp⟩ := hsetup ha₁ (by linarith)
    have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
    obtain ⟨-, -, hlo, hhi, hq⟩ :=
      donorType_bounds hP (by linarith) (by linarith) hp₀ hType hβ
    have hw (h : ℕ) (hh : 4 ≤ h) := donorWord_omitted hP (by linarith) (by linarith) hp₀
      hType hβ (h := h) (γ := 0) (by omega) (Eventually.of_forall fun n => (S n).zero_mem)
      (tendsto_const_nhds.congr fun n => by simp)
      (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h8 := hw 8 (by norm_num)
    have h7 := hw 7 (by norm_num)
    push_cast at h8 h7 hlo hhi
    set p := P ((1 - 4 * a) / 3)
    have hA8 : 1 ≤ 8 * a + 2 * (2 * (β - a) - 3 * p) := by
      rcases h8 with h8 | h8 <;> linarith
    have hZ7 : 7 * β - 2 * (2 * (β - a) - 3 * p) ≤ 1 := by
      rcases h7 with h7 | h7 <;> linarith
    have hmain := profile_le_of_strips hP (by linarith) (by linarith) hp₀ (j := 2)
      (by norm_num) hType hβ (π := 3 * p - (β - a)) (g := 2 * (β - a) - 3 * p)
      (σ := 59 / 140) (by linarith) (by linarith) (by ring) (fun h => by push_cast; ring)
      (fun h => by push_cast; ring) hA8 hZ7 (by linarith) (by linarith)
      (strips_gate_one (by linarith) (by linarith) (by linarith) (by linarith))
      (strips_gate_two (by linarith) (by linarith) (by linarith)) (by linarith)
    linarith

end Erdos361
