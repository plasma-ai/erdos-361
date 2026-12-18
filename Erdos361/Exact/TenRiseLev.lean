module

public import Erdos361.Exact.TenRiseData
import Erdos361.Exact.TenRiseLevBounds
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The three clusters on the rising order-ten interval

The dense tail rules out any open Lev interval containing its reflected
left endpoint. Once the first cluster has step one, repeated copies of
a member translate its sums and force the two gaps above the cluster.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private def TenRiseWords (a p w z : ℝ) : Prop :=
  ∀ r h : ℕ, 2 ≤ h →
    1 - r * z ≤ h * a + 2 * (w - p) ∨ h * (a + w) - 2 * (w - p) ≤ 1 - r * z

/-- Assign weight two to each member of the second cluster. Words of
weight eleven bound the lower end and words of weight ten the upper end. -/
private theorem ten_rise_second {p w z : ℝ}
    (h : TenRiseBlock a p w) (hword : TenRiseWords a p w z)
    (hl : 921 / 3080 - 2 * a ≤ z) (hu : z ≤ 921 / 3080 - a) :
    1983 / 11000 ≤ z ∧ z ≤ 2207 / 11000 := by
  obtain ⟨hp, hpack, h₁₀, h₁₁⟩ := h
  constructor
  · have h₁ := hword 1 9 (by decide)
    have h₂ := hword 2 7 (by decide)
    have h₃ := hword 3 5 (by decide)
    have h₄ := hword 4 3 (by decide)
    norm_num at h₁ h₂ h₃ h₄
    have h₁' := h₁.resolve_right (by linarith)
    have h₂' := h₂.resolve_right (by linarith)
    have h₃' := h₃.resolve_right (by linarith)
    linarith [h₄.resolve_right (by linarith)]
  · have h₂ := hword 2 6 (by decide)
    have h₄ := hword 4 2 (by decide)
    norm_num at h₂ h₄
    have h₂' := h₂.resolve_left (by linarith)
    linarith [h₄.resolve_left (by linarith)]

/-- With weight three for each member of the third cluster, words of
weight eleven give its lower end. -/
private theorem ten_rise_third {p w z : ℝ}
    (h : TenRiseBlock a p w) (hword : TenRiseWords a p w z)
    (hl : 921 / 3080 - a ≤ z) : 2985 / 11000 ≤ z := by
  obtain ⟨hp, hpack, h₁₀, h₁₁⟩ := h
  have h₁ := hword 1 8 (by decide)
  have h₂ := hword 2 5 (by decide)
  have h₃ := hword 3 2 (by decide)
  norm_num at h₁ h₂ h₃
  have h₁' := h₁.resolve_right (by linarith)
  have h₂' := h₂.resolve_right (by linarith)
  linarith [h₃.resolve_right (by linarith)]

private theorem ten_rise_reflected {d h : ℕ} {ρ : ZMod d} {L R : ℝ}
    (hP : StandingProfile U S P a) (hl : 921 / 3080 < s) (hu : s < 3 / 10)
    (htail : P s - P (921 / 3080) = s - 921 / 3080) (hd : 1 ≤ d)
    (hfill : ∀ lo hi : ℝ, L < lo → hi < R →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → lo * n ≤ z →
        (z : ℝ) ≤ hi * n → z ∈ S n)
    (hlo : L < 1 - 921 / 3080) : R ≤ 1 - 921 / 3080 := by
  by_contra! hhi
  have : NeZero d := ⟨by omega⟩
  obtain ⟨t, ht, htc⟩ := exists_between
    (show 921 / 3080 < min s (1 - L) from lt_min hl (by linarith))
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp htc
  have hfloor (w : ℝ) (hw : 0 ≤ w) :
      Tendsto (fun n : ℕ => (⌊w * n⌋₊ : ℝ) / n) U (𝓝 w) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hw))
  have hL : t - 921 / 3080 - P t + P (921 / 3080) < (t - 921 / 3080) / d := by
    have hpos := div_pos (sub_pos.mpr ht) (show (0 : ℝ) < d by exact_mod_cast hd)
    linarith [Shared.profile_sub_le hP.toIsProfile ht₁.le]
  obtain ⟨y, η, hy, hlim, hη, hη'⟩ :=
    exists_shell_residue hP (hfloor (921 / 3080) (by norm_num)) (hfloor t (by linarith)) ht
      (fun n => (n : ZMod d) - (h : ZMod d) * ρ) hL
  have hm : ∀ᶠ n in U, y n ∈ S n ∧ (n : ZMod d) = h * ρ + y n := by
    filter_upwards [hy] with n hn
    exact ⟨hn.1, by rw [hn.2, add_comm, sub_add_cancel]⟩
  rcases T3.word_le hP hfill hm hlim (by linarith) with h | h <;> linarith

private theorem ten_rise_prefix {t : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 921 / 3080 < s) (hu : s < 3 / 10)
    (htail : P s - P (921 / 3080) = s - 921 / 3080) (ha : 0 < a) (ht : 0 < P t) :
    ∃ (d j : ℕ) (b : ℝ) (y : ℕ → ℕ), 1 ≤ d ∧ 1 ≤ j ∧ b ≤ t ∧ P b = P t ∧
      IsActualPeriod U S y b ∧ d * j * P t ≤ b - a ∧ b - a ≤ d * (j + 1) * P t ∧
      TenRiseLev d j a (P t) (b - a) ∧
      (d = 1 → j = 1 → ∀ {x : ℕ → ℕ} {z : ℝ}, IsActualPeriod U S x z →
        TenRiseWords a (P t) (b - a) z) := by
  have ht₀ : 0 ≤ t := by
    by_contra! h
    exact ht.ne' (Shared.profile_of_nonpos hP.toIsProfile h.le)
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbt, hPb, hpack, hwidth, hlim, hy, hfill⟩ :=
    T3.prefixLevBlock hP ht₀ ht
  refine ⟨d, j, b, y, hd, hj, hbt, hPb, ⟨hy.mono fun _ h => h.1, hlim, ha.trans_le hab⟩,
    hpack, hwidth, ?_, ?_⟩
  · intro h hh
    refine ⟨?_, ten_rise_reflected hP hl hu htail hd (hfill h hh)⟩
    intro hdh hdv hlo
    by_contra! hhi
    obtain ⟨n, hmem, hn, hns⟩ := ((hfill h hh 1 1 hlo hhi).and (hS.and hP.omits)).exists
    have hres : (n : ZMod d) = h * ρ := by
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdv.trans hn.1),
        (ZMod.natCast_eq_zero_iff h d).mpr hdh, zero_mul]
    exact hns (hmem n hres (by simp) (by simp))
  · rintro rfl rfl x z hx r h hh
    norm_num at hpack
    rcases lt_or_ge ((r : ℝ) * z) 1 with hr | hr
    · have hm : ∀ᶠ n in U, r * x n ∈ S n ∧ (n : ZMod 1) = h * ρ + ↑(r * x n) := by
        filter_upwards [hx.mem] with n hn
        exact ⟨by simpa only [smul_eq_mul] using (S n).nsmul_mem hn r, Subsingleton.elim _ _⟩
      have hM : Tendsto (fun n => ((r * x n : ℕ) : ℝ) / n) U (𝓝 (r * z)) := by
        simpa only [Nat.cast_mul, mul_div_assoc] using hx.tendsto.const_mul (r : ℝ)
      have hw := T3.word_le (m := fun n => r * x n) hP (hfill h (by omega)) hm hM hr
      norm_num at hw
      rcases hw with hw | hw
      · left
        linarith
      · right
        linarith
    · left
      linarith [mul_nonneg (Nat.cast_nonneg h) ha.le]

/-- A positive profile increment would give an actual period strictly
inside the gap after removing a third of the increment at both ends. -/
private theorem ten_rise_gap {l u : ℝ} (hP : StandingProfile U S P a)
    (hl : 0 ≤ l) (hu : l ≤ u)
    (hgap : ∀ {x : ℕ → ℕ} {z : ℝ}, IsActualPeriod U S x z → l < z → z < u → False) :
    P l = P u := by
  apply (Shared.profile_monotone hP.toIsProfile hu).antisymm
  by_contra! h
  let δ := (P u - P l) / 3
  have hδ : 0 < δ := by unfold δ; linarith
  have he : δ * 3 = P u - P l := by unfold δ; ring
  have h₀ := Shared.profile_sub_le hP.toIsProfile hu
  have h₁ := Shared.profile_sub_le hP.toIsProfile (show l ≤ l + δ by linarith)
  have h₂ := Shared.profile_sub_le hP.toIsProfile (show u - δ ≤ u by linarith)
  obtain ⟨x, z, hz, hz', hx, hlim⟩ := T3.exists_member_of_lt hP
    (by linarith : 0 ≤ l + δ) (by linarith : l + δ ≤ u - δ) (by linarith)
  exact hgap (x := x) (z := z) ⟨hx, hlim, by linarith⟩ (by linarith) (by linarith)

/-- Two windows are impossible. At three windows the maximal member
of the lowest prefix gives the first cluster's right endpoint. -/
theorem ten_rise_clusters (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 921 / 3080 < s) (hu : s < 3 / 10)
    (htail : P s - P (921 / 3080) = s - 921 / 3080)
    (hm : P (921 / 3080) = 3 / 56) (hproj : TenRiseProjection P a)
    (ha : 5 / 56 ≤ a) (hb : a < (1 - 921 / 3080) / 5) : TenRiseClusters U S P a := by
  rcases le_total (921 / 3080 / 3) a with h | h
  · have hzero := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
      (921 / 3080 - a - a) (by linarith)
    have h₁ := hproj [921 / 3080, 921 / 3080, 921 / 3080 - a]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro z (rfl | rfl | rfl) <;> constructor <;> linarith)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
    have h₂ := hproj [921 / 3080 - a, 921 / 3080 - a, 921 / 3080 - a, 921 / 3080 - a]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, or_self]
          rintro z rfl
          constructor <;> linarith)
      (by simp only [List.sum_cons, List.sum_nil]; linarith)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hm, hzero] at h₁ h₂
    have hp : (3 * (3 / 56) - a) / 2 ≤ P (921 / 3080 - a) := by linarith
    obtain ⟨d, j, b, _, hd, hj, hbt, _, _, hpack, hwidth, hlev, _⟩ :=
      ten_rise_prefix hP hS hl hu htail (by linarith) (by linarith : 0 < P (921 / 3080 - a))
    exact (ten_rise_lev_two (by linarith) hb hp (by linarith) hd hj hpack hwidth hlev).elim
  have h₁ := hproj [921 / 3080, 921 / 3080 - a, 921 / 3080 - a]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro z (rfl | rfl | rfl) <;> constructor <;> linarith)
    (by simp only [List.sum_cons, List.sum_nil]; linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hm,
    show 921 / 3080 - a - a = 921 / 3080 - 2 * a by ring] at h₁
  have hp : 3 / 56 - a / 2 ≤ P (921 / 3080 - 2 * a) := by linarith
  obtain ⟨d, j, b, y, hd, hj, hbt, hPb, hy, hpack, hwidth, hlev, hwords⟩ :=
    ten_rise_prefix hP hS hl hu htail (by linarith) (by linarith : 0 < P (921 / 3080 - 2 * a))
  obtain ⟨rfl, rfl, hblock⟩ := ten_rise_lev_three ha h hp (by linarith) hd hj hpack hwidth hlev
  obtain ⟨ha₀, ha₁, hb₀, hb₁⟩ := ten_rise_block_bounds hblock
  refine ⟨b, y, hy, ha₀, ha₁, by linarith, by linarith, ?_, ?_⟩
  · rw [hPb]
    apply ten_rise_gap hP (by linarith) (by linarith)
    intro x z hx hz hz'
    exact hz'.not_ge (ten_rise_second hblock (hwords rfl rfl hx) hz.le (by linarith)).1
  · apply ten_rise_gap hP (by norm_num) (by norm_num)
    intro x z hx hz hz'
    rcases le_total z (921 / 3080 - a) with hz₁ | hz₁
    · exact hz.not_ge (ten_rise_second hblock (hwords rfl rfl hx) (by linarith) hz₁).2
    · exact hz'.not_ge (ten_rise_third hblock (hwords rfl rfl hx) hz₁)

end Erdos361.Reciprocal
