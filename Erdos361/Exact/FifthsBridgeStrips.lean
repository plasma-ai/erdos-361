module

public import Erdos361.UpperBound.General.JoinStrips
import all Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Equality in the five reciprocal strip bounds -/

@[expose] public section

open Filter Topology Set

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem fifths_bridge_join_entry (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : P (59 / 140) = 1 / 10) (ha₁ : 1 / 9 ≤ a) (ha₂ : a ≤ 1 / 4)
    (ht : (1 + 2 * a) / 3 ≤ 59 / 140) :
    P ((1 + 2 * a) / 3) - P ((1 - 4 * a) / 3) ≤ 2 * a / 3 ∧
    0 ≤ shellVacancy P (59 / 140) a ∧
    1 / 84 + shellVacancy P (59 / 140) a ≤ P ((1 - 4 * a) / 3) := by
  have h := joinDonorEntry hP h420 (show 0 < P (59 / 140) by linarith) ha₁ ha₂ ht
  refine ⟨h.1, h.2.1, ?_⟩
  unfold shellVacancy
  linarith [h.1]

set_option maxHeartbeats 1300000 in
private theorem fifths_bridge_strip_mass (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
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
    (hiii₃ : 5 * (a - 1 / 8) + 2 * g ≤ σ - 3 / 8)
    (heq : P σ = σ - 9 / 28) : P β - P a = 1 / 56 ∧ P β = P ((1 - 4 * a) / 3) := by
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
  refine ⟨?_, hPβq.symm⟩
  apply le_antisymm <;>
    linarith only [heq, hK₁, hK₂, hK₃, hPa, hPβq, hPq, hS₁, hS₂, hS₃, hS₄, hS₅]

theorem fifths_bridge_strips (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : P (59 / 140) = 1 / 10) (ha₁ : 7 / 60 ≤ a) (ha₂ : a ≤ 37 / 280) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β))
    (hType : DonorType U S 1 1) :
    P (1 / 7) - P (1 / 8) = 1 / 56 := by
  obtain ⟨-, hL, hp⟩ := fifths_bridge_join_entry hP h420 hB (by linarith) (by linarith) (by linarith)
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
  have hmain := fifths_bridge_strip_mass hP (by linarith) (by linarith) hp₀ (j := 1)
    (by norm_num) hType hβ (π := p) (g := β - a - p) (σ := 59 / 140) (by linarith)
    (by linarith) (by ring) (fun h => by push_cast; ring) (fun h => by push_cast; ring) hA8
    hZ7 (by linarith) (by linarith)
    (strips_gate_one (by linarith) (by linarith) (by linarith) (by linarith))
    (strips_gate_two (by linarith) (by linarith) (by linarith)) (by linarith) (by linarith)
  obtain ⟨hmain, hβp⟩ := hmain
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have ha : a = 1 / 8 := by linarith
  have hb : β = 1 / 7 := by linarith
  rwa [ha, hb] at hmain

end Erdos361.Reciprocal
