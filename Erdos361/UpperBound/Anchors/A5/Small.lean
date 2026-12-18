module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Terminal
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Anchor A5 at the terminal scales: the light donor

With `W = (1 - 7a)/3`, `r = s - (1 - a)/2` and the shell vacancy `L = r + e`, a donor mass
`L < p = P(a + W) ≤ W/4` exceeds `2e` when `W ≤ 8r`. The shell gaps of `[t, s]` and
`[t, 1 - a - s]` leave the donor in its end intervals `[a, a + 2e]` and `[a + W - 2e, a + W]`,
each of positive mass. The denser tail has Lev type `(1,1)`, so its triple fills an interval
wider than every gap of the other tail; translating it three times by the other tail and once by
`x_n` covers the target. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A5

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Translating an interval by a set with short gaps.** If every integer of `[α, β]` is a
member, and the points of `C ⊆ S` with extremes `l, h` satisfy `h + 1 ≤ l + |C| + (β - α)`, so
that consecutive points are at most `β - α + 1` apart, then every integer of `[α + l, β + h]` is a
member. -/
theorem Icc_add_mem {S : AddSubmonoid ℕ} {C : Finset ℕ} {α β l h : ℕ}
    (hI : ∀ z, α ≤ z → z ≤ β → z ∈ S) (hαβ : α ≤ β) (hl : l ∈ C) (hh : h ∈ C)
    (hC : C ⊆ Finset.Icc l h) (hCS : ∀ c ∈ C, c ∈ S) (hgap : h + 1 ≤ l + C.card + (β - α)) :
    ∀ z, α + l ≤ z → z ≤ β + h → z ∈ S := by
  classical
  intro z hzl hzh
  -- The last point `c` of `C` with `c + α ≤ z`.
  have hDne : (C.filter fun c => c + α ≤ z).Nonempty := ⟨l, Finset.mem_filter.mpr ⟨hl, by omega⟩⟩
  have hcD := Finset.mem_filter.mp ((C.filter fun c => c + α ≤ z).max'_mem hDne)
  set c := (C.filter fun c => c + α ≤ z).max' hDne with hcdef
  have hlc := (Finset.mem_Icc.mp (hC hcD.1)).1
  have hcz : z - c ≤ β := by
    rcases (Finset.mem_Icc.mp (hC hcD.1)).2.eq_or_lt with hch | hch
    · omega
    -- The next point `c'` lies beyond `z - α`, at most `β - α + 1` past `c`.
    have hEne : (C.filter fun c' => c < c').Nonempty := ⟨h, Finset.mem_filter.mpr ⟨hh, hch⟩⟩
    have hc'E := Finset.mem_filter.mp ((C.filter fun c' => c < c').min'_mem hEne)
    set c' := (C.filter fun c' => c < c').min' hEne with hc'def
    have hc'z : z < c' + α := by
      by_contra! hle
      have := (C.filter fun c => c + α ≤ z).le_max' c' (Finset.mem_filter.mpr ⟨hc'E.1, hle⟩)
      omega
    have hsub : C ⊆ Finset.Icc l c ∪ Finset.Icc c' h := by
      intro w hw
      obtain ⟨hlw, hwh⟩ := Finset.mem_Icc.mp (hC hw)
      rcases le_or_gt w c with hwc | hwc
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hlw, hwc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr
          ⟨(C.filter fun c' => c < c').min'_le w (Finset.mem_filter.mpr ⟨hw, hwc⟩), hwh⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc, Nat.card_Icc] at hcard
    have hc'h := (Finset.mem_Icc.mp (hC hc'E.1)).2
    omega
  have h1 := S.add_mem (hI (z - c) (by omega) hcz) (hCS c hcD.1)
  rwa [Nat.sub_add_cancel (by omega)] at h1

/-- Three translates of an interval by a set with short gaps. -/
theorem Icc_add_three_mem {S : AddSubmonoid ℕ} {C : Finset ℕ} {α β l h : ℕ}
    (hI : ∀ z, α ≤ z → z ≤ β → z ∈ S) (hαβ : α ≤ β) (hl : l ∈ C) (hh : h ∈ C)
    (hC : C ⊆ Finset.Icc l h) (hCS : ∀ c ∈ C, c ∈ S) (hgap : h + 1 ≤ l + C.card + (β - α)) :
    ∀ z, α + 3 * l ≤ z → z ≤ β + 3 * h → z ∈ S := by
  have hlh := (Finset.mem_Icc.mp (hC hh)).1
  have h₁ := Icc_add_mem hI hαβ hl hh hC hCS hgap
  have h₂ := Icc_add_mem h₁ (by omega) hl hh hC hCS (by omega)
  have h₃ := Icc_add_mem h₂ (by omega) hl hh hC hCS (by omega)
  intro z hz₁ hz₂
  exact h₃ z (by omega) (by omega)

/-- **Translates of a filled interval.** Let every site between `A n` and `Z n` be a member,
with scales `0 < α < ζ`, and let `C n ⊆ S n` have extremes `l n, h n` of scales `ξ, η` and mass
`κ` with `η - ξ - κ < ζ - α`. Then `x_n` plus the interval plus three points of `C n` covers the
target unless `a + α + 3ξ ≥ 1` or `a + ζ + 3η ≤ 1`. -/
theorem translates_false (hP : StandingProfile U S P a) (ha : 0 < a) {A Z : ℕ → ℝ} {α ζ : ℝ}
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    {C : ℕ → Finset ℕ} {l h : ℕ → ℕ} {κ ξ η : ℝ}
    (hC : ∀ᶠ n in U, l n ∈ C n ∧ h n ∈ C n ∧ C n ⊆ Finset.Icc (l n) (h n) ∧ ∀ c ∈ C n, c ∈ S n)
    (hκ : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 κ))
    (hl : Tendsto (fun n => (l n : ℝ) / n) U (𝓝 ξ))
    (hh : Tendsto (fun n => (h n : ℝ) / n) U (𝓝 η))
    (hα : 0 < α) (hgap : η - ξ - κ < ζ - α) (hlo : a + α + 3 * ξ < 1)
    (hhi : 1 < a + ζ + 3 * η) : False := by
  classical
  have hU := hP.le_atTop
  have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hU (eventually_gt_atTop 0)
  have hG : Tendsto (fun n => (Z n - A n - h n + l n + (C n).card - 3) / n) U
      (𝓝 (ζ - α - η + ξ + κ - 3 * 0)) :=
    ((((hZ.sub hA).sub hh).add hl).add hκ).sub (h1n.const_mul 3) |>.congr fun n => by ring
  have hLo : Tendsto (fun n => (A n + 1 + 3 * l n + leastPositive (S n)) / n) U
      (𝓝 (α + 0 + 3 * ξ + a)) :=
    (((hA.add h1n).add (hl.const_mul 3)).add hP.scale).congr fun n => by ring
  have hHi : Tendsto (fun n => (Z n - 1 + 3 * h n + leastPositive (S n)) / n) U
      (𝓝 (ζ - 0 + 3 * η + a)) :=
    (((hZ.sub h1n).add (hh.const_mul 3)).add hP.scale).congr fun n => by ring
  obtain ⟨n, hGn, hLon, hHin, hAn, hfn, hCn, hn, hxS, ho⟩ :=
    ((hG.eventually (lt_mem_nhds (show (0 : ℝ) < ζ - α - η + ξ + κ - 3 * 0 by linarith))).and
      ((hLo.eventually (gt_mem_nhds (show α + 0 + 3 * ξ + a < 1 by linarith))).and
      ((hHi.eventually (lt_mem_nhds (show 1 < ζ - 0 + 3 * η + a by linarith))).and
      ((hA.eventually (lt_mem_nhds hα)).and (hfill.and (hC.and (hpos.and
        ((leastPositive_actualPeriod hP ha).mem.and hP.omits)))))))).exists
  obtain ⟨hlC, hhC, hCsub, hCS⟩ := hCn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn', zero_mul] at hGn hAn
  rw [div_lt_iff₀ hn', one_mul] at hLon
  rw [lt_div_iff₀ hn', one_mul] at hHin
  have hcardC : ((C n).card : ℝ) ≤ h n + 1 - l n := by
    have h₁ := Finset.card_le_card hCsub
    rw [Nat.card_Icc] at h₁
    have h₂ := (Finset.mem_Icc.mp (hCsub hhC)).1
    have h₃ : (((C n).card : ℕ) : ℝ) ≤ ((h n + 1 - l n : ℕ) : ℝ) := by exact_mod_cast h₁
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h₃
  have hαn : (⌈A n⌉₊ : ℝ) < A n + 1 := Nat.ceil_lt_add_one hAn.le
  have hβn : Z n < ⌊Z n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hZ0 : 0 ≤ Z n := by linarith
  have hI : ∀ z, ⌈A n⌉₊ ≤ z → z ≤ ⌊Z n⌋₊ → z ∈ S n := fun z h₁ h₂ =>
    hfn z (Nat.ceil_le.mp h₁) ((Nat.le_floor_iff hZ0).mp h₂)
  have hαβ : ⌈A n⌉₊ ≤ ⌊Z n⌋₊ := by
    have : (⌈A n⌉₊ : ℝ) < ⌊Z n⌋₊ := by linarith
    exact_mod_cast this.le
  have hgapn : h n + 1 ≤ l n + (C n).card + (⌊Z n⌋₊ - ⌈A n⌉₊) := by
    have : ((h n + 1 : ℕ) : ℝ) < ((l n + (C n).card + (⌊Z n⌋₊ - ⌈A n⌉₊) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hαβ]
      push_cast
      linarith
    exact_mod_cast this.le
  have h3 := Icc_add_three_mem hI hαβ hlC hhC hCsub hCS hgapn
  have hlo' : ⌈A n⌉₊ + 3 * l n + leastPositive (S n) ≤ n := by
    have : ((⌈A n⌉₊ + 3 * l n + leastPositive (S n) : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast this.le
  have hhi' : n ≤ ⌊Z n⌋₊ + 3 * h n + leastPositive (S n) := by
    have : (n : ℝ) < ((⌊Z n⌋₊ + 3 * h n + leastPositive (S n) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this.le
  have hmem := (S n).add_mem (h3 (n - leastPositive (S n)) (by omega) (by omega)) hxS
  rw [Nat.sub_add_cancel (by omega)] at hmem
  exact ho hmem

set_option maxHeartbeats 1000000 in
/-- **The light donor.** If `W/8 ≤ r ≤ W/2`, then the shell vacancy cannot be less than the
donor mass `p = P(a + W) ≤ W/4`. -/
theorem lightDonor_of_shell (hP : StandingProfile U S P a) {s : ℝ} (ha : 0 < a)
    (ha₂ : a ≤ 19 / 140) (hr₂ : s - (1 - a) / 2 ≤ (1 - 7 * a) / 6)
    (hr₈ : (1 - 7 * a) / 3 ≤ 8 * (s - (1 - a) / 2))
    (hL : s - (1 + 2 * a) / 3 - P s + P ((1 + 2 * a) / 3) < P (a + (1 - 7 * a) / 3))
    (hp : P (a + (1 - 7 * a) / 3) ≤ (1 - 7 * a) / 12) : False := by
  classical
  have hl := hP.le_atTop
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hrefl := reflectedShell_minimum hP ha 1 (t := (1 + 2 * a) / 3) (s := s)
    (by linarith) (by linarith)
  have hrefl₀ := reflectedShell_minimum hP ha 1 (t := 1 - a - s) (s := s)
    (by linarith) (by linarith)
  push_cast at hrefl hrefl₀
  have hr : P s - P ((1 + 2 * a) / 3) ≤ (1 - 7 * a) / 6 :=
    hrefl.trans (max_le (by linarith) (by linarith))
  have hr₀ : P s - P (1 - a - s) ≤ s - (1 - a) / 2 :=
    hrefl₀.trans (max_le (by linarith) (by linarith))
  set W := (1 - 7 * a) / 3 with hW
  set p := P (a + W) with hpdef
  -- The shell vacancy is `L = r + e` with `0 ≤ e < p/2`.
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = s - (1 + 2 * a) / 3 - P s +
      P ((1 + 2 * a) / 3) - (s - (1 - a) / 2) := ⟨_, rfl⟩
  have hfloor (c : ℝ) (hc : 0 ≤ c) : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) U (𝓝 c) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hc))
  -- The shell gaps of `[t, s]` and `[t, 1 - a - s]` leave the donor in its end intervals.
  have hgap₁ := (shellGap U S P a _ _ ((1 + 2 * a) / 3) s hP (hfloor _ (by linarith))
    (hfloor _ (by linarith)) (by linarith)).2
  have hgap₂ := (shellGap U S P a _ _ ((1 + 2 * a) / 3) (1 - a - s) hP
    (hfloor _ (by linarith)) (hfloor _ (by linarith)) (by linarith)).2
  have hforb (z : ℕ → ℕ) (ζ : ℝ) (hz : ∀ᶠ n in U, z n ∈ S n)
      (hzl : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ)) (h₁ : a + 2 * e < ζ)
      (h₂ : ζ < a + W - 2 * e) : False := by
    rcases lt_or_ge ζ (a + W - 2 * (s - (1 - a) / 2) - 2 * e) with h | h
    · exact hgap₁ z ζ hz hzl ⟨by linarith, by linarith⟩
    · exact hgap₂ z ζ hz hzl ⟨by linarith, by linarith⟩
  -- The profile is flat between the end intervals; each tail holds mass in `(0, 2e]`.
  have hflat := (exclusion U S P (a + 2 * e) (a + W - 2 * e) hP.toIsProfile hP.omits
    fun z ζ h₁ h₂ hz hzl => (hforb z ζ hz hzl h₁ h₂).elim).2
  have hmid := profile_le_of_flat hP.toIsProfile (c := a + W / 2) (by linarith) hflat
    (by linarith)
  have hend := profile_le_of_flat hP.toIsProfile (c := a + W - 2 * e) (by linarith) hflat
    (by linarith)
  rw [max_eq_left (by linarith)] at hmid hend
  have hlip₁ := profile_sub_le hP.toIsProfile (show a ≤ a + 2 * e by linarith)
  have hlip₂ := profile_sub_le hP.toIsProfile (show a + W - 2 * e ≤ a + W by linarith)
  have hmono := profile_monotone hP.toIsProfile (show a + 2 * e ≤ a + W / 2 by linarith)
  set β₀ := P (a + W / 2) with hβ₀
  have hβpos : 0 < β₀ := by linarith
  have hγpos : 0 < p - β₀ := by linarith
  -- The lower tail: the prefix through `a + W/2`, with top `y₁` of scale `ξ ≤ a + 2e`.
  obtain ⟨y₁, ξ, haξ, hξW, hPξ, hy₁lim, -, hy₁mem⟩ :=
    exists_prefixTop hP (s := a + W / 2) (by linarith) hβpos
  have hy₁S : ∀ᶠ n in U, y₁ n ∈ S n := hy₁mem.mono fun n hn => (mem_prefixMembers.mp hn.2.1).2
  have hξe : ξ ≤ a + 2 * e := by
    by_contra! h
    exact hforb y₁ ξ hy₁S hy₁lim h (by linarith)
  have hβξ := profile_sub_le hP.toIsProfile haξ
  -- The upper tail `Hi n = S n ∩ (⌊(a + W/2) n⌋, ⌊(a + W) n⌋]`, with top `y n`.
  obtain ⟨y, b, -, hbW, -, hylim, -, hymem⟩ :=
    exists_prefixTop hP (s := a + W) (by linarith) (by linarith)
  obtain ⟨Hi, hHi⟩ : ∃ Hi : ℕ → Finset ℕ, ∀ n, Hi n =
      (Finset.Ioc ⌊(a + W / 2) * n⌋₊ ⌊(a + W) * n⌋₊).filter (· ∈ S n) := ⟨_, fun _ => rfl⟩
  have hHiS (n : ℕ) {z : ℕ} (hz : z ∈ Hi n) :
      ⌊(a + W / 2) * n⌋₊ < z ∧ z ≤ ⌊(a + W) * n⌋₊ ∧ z ∈ S n := by
    rw [hHi n, Finset.mem_filter, Finset.mem_Ioc] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hHicard : Tendsto (fun n => ((Hi n).card : ℝ) / n) U (𝓝 (p - β₀)) := by
    refine ((hP.tendsto (a + W)).sub (hP.tendsto (a + W / 2))).congr fun n => ?_
    have hle : ⌊(a + W / 2) * n⌋₊ ≤ ⌊(a + W) * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    have h := congrArg (fun k : ℕ => (k : ℝ)) (semigroupPrefixCard_eq_add (S n) hle)
    push_cast at h
    change (semigroupPrefixCard (S n) ⌊(a + W) * n⌋₊ : ℝ) / n -
      (semigroupPrefixCard (S n) ⌊(a + W / 2) * n⌋₊ : ℝ) / n = _
    rw [h, hHi n]
    ring
  have hHine : ∀ᶠ n in U, (Hi n).Nonempty := by
    filter_upwards [hHicard.eventually (lt_mem_nhds hγpos)] with n hn
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero, zero_div] at hn
    exact lt_irrefl _ hn
  -- Its least point `μ n` has a scale `μ ≥ a + W - 2e`.
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℕ → ℕ, ∀ n, μ n = if hn : (Hi n).Nonempty then (Hi n).min' hn else 0 :=
    ⟨_, fun _ => rfl⟩
  have hμmem : ∀ᶠ n in U, μ n ∈ Hi n ∧ ∀ z ∈ Hi n, μ n ≤ z := by
    filter_upwards [hHine] with n hn
    simp only [hμdef n, dite_eq_left hn]
    exact ⟨(Hi n).min'_mem hn, fun z hz => (Hi n).min'_le z hz⟩
  obtain ⟨μ₀, -, -, hμlim⟩ := boundedTendsto U (fun n => (μ n : ℝ) / n) 0 1 (by
    filter_upwards [hμmem, hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    obtain ⟨-, hμW, -⟩ := hHiS n hn.1
    have hWn : ⌊(a + W) * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
    have : (μ n : ℝ) ≤ n := by exact_mod_cast hμW.trans hWn
    exact ⟨by positivity, (div_le_one hn').mpr this⟩)
  have hμS : ∀ᶠ n in U, μ n ∈ S n := hμmem.mono fun n hn => (hHiS n hn.1).2.2
  have hμW2 : a + W / 2 ≤ μ₀ := by
    refine le_of_tendsto_of_tendsto (hfloor _ (by linarith)) hμlim ?_
    filter_upwards [hμmem, hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have : (⌊(a + W / 2) * n⌋₊ : ℝ) ≤ μ n := by exact_mod_cast (hHiS n hn.1).1.le
    exact div_le_div_of_nonneg_right this hn'.le
  have hμe : a + W - 2 * e ≤ μ₀ := by
    by_contra! h
    exact hforb μ μ₀ hμS hμlim (by linarith) h
  have hHiC : ∀ᶠ n in U, μ n ∈ Hi n ∧ y n ∈ Hi n ∧ Hi n ⊆ Finset.Icc (μ n) (y n) ∧
      ∀ c ∈ Hi n, c ∈ S n := by
    filter_upwards [hμmem, hymem] with n hμn hyn
    have hle (z : ℕ) (hz : z ∈ Hi n) : z ≤ y n := by
      obtain ⟨hz₁, hz₂, hz₃⟩ := hHiS n hz
      exact (Finset.mem_Icc.mp (hyn.2.2 (mem_prefixMembers.mpr ⟨⟨by omega, hz₂⟩, hz₃⟩))).2
    have hyH : y n ∈ Hi n := by
      obtain ⟨⟨-, hyW⟩, hyS⟩ := mem_prefixMembers.mp hyn.2.1
      rw [hHi n, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨((hHiS n hμn.1).1.trans_le (hle _ hμn.1)), hyW⟩, hyS⟩
    exact ⟨hμn.1, hyH, fun z hz => Finset.mem_Icc.mpr ⟨hμn.2 z hz, hle z hz⟩,
      fun z hz => (hHiS n hz).2.2⟩
  have hspan : Tendsto (fun n => ((y n - μ n : ℕ) : ℝ) / n) U (𝓝 (b - μ₀)) := by
    refine (hylim.sub hμlim).congr' ?_
    filter_upwards [hHiC] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2.1 hn.1)).2, sub_div]
  -- The upper tail's mass is at most its span.
  have hγb : p - β₀ ≤ b - μ₀ := by
    have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
    have hlim := hspan.add h1n
    rw [add_zero] at hlim
    refine le_of_tendsto_of_tendsto hHicard hlim ?_
    filter_upwards [hHiC, hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have h₁ := Finset.card_le_card hn.2.2.1
    rw [Nat.card_Icc] at h₁
    have hμy := (Finset.mem_Icc.mp (hn.2.2.1 hn.1)).2
    have h₂ : ((Hi n).card : ℝ) ≤ ((y n - μ n : ℕ) : ℝ) + 1 := by
      have : (((Hi n).card : ℕ) : ℝ) ≤ ((y n - μ n + 1 : ℕ) : ℝ) := by
        exact_mod_cast h₁.trans_eq (by omega)
      push_cast at this ⊢
      linarith
    rw [← add_div]
    exact div_le_div_of_nonneg_right h₂ hn'.le
  -- The affine facts used below.
  have hpe : 2 * e < p := by linarith only [he, hL, hp, hW, hr₈]
  have hβe : β₀ ≤ 2 * e := by linarith only [hmid, hlip₁, hzero]
  have hγe : b - μ₀ ≤ 2 * e := by linarith only [hbW, hμe]
  have hξa : β₀ ≤ ξ - a := by linarith only [hβξ, hPξ, hzero, hβ₀]
  have hone : 7 * a + 3 * W = 1 := by linarith only [hW]
  rcases le_total (p - β₀) β₀ with hden | hden
  · -- The lower tail is denser: its triple fills an interval, translated by the upper tail.
    obtain ⟨y', b', d, j, ρ, -, hb'W, -, hd, hj, hlo', hhi', hb'lim, hy'S, -, -, hblock'⟩ :=
      prefixLevBlock hP (t := a + W / 2) (by linarith) hβpos
    have hb'e : b' ≤ a + 2 * e := by
      by_contra! h
      exact hforb y' b' hy'S hb'lim h (by linarith)
    have hdj : d * j < 2 := by
      by_contra! h
      have h' : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right h' hβpos.le]
    obtain rfl : d = 1 := by have := Nat.le_mul_of_pos_right d hj; omega
    obtain rfl : j = 1 := by have := Nat.le_mul_of_pos_left j hd; omega
    push_cast at hlo' hhi'
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock' 3 (by norm_num)
    push_cast at hA hZ
    refine translates_false hP ha hA hZ (hfill.mono fun n hn z => hn z (Subsingleton.elim _ _))
      hHiC hHicard hμlim hylim ?_ ?_ ?_ ?_
    · linarith only [hlo', ha]
    · linarith only [hγe, hb'e, hden, hpe, hγpos, hβ₀]
    · linarith only [hγb, hbW, hb'e, hβe, hpe, hone, hβ₀]
    · linarith only [hlo', hγb, hμe, hpe, hone, hβ₀]
  · -- The upper tail is denser: its triple fills an interval, translated by the lower tail.
    obtain ⟨d, j, ρ, hd, hj, hdw, hjw, -, -, -, hfill, hlim⟩ :=
      levLimitingBlock U Hi μ y (p - β₀) μ₀ (b - μ₀) hl
        (hHiC.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩) hHicard hγpos hμlim hspan
    have hw2 : (b - μ₀) / (p - β₀) < 2 := by
      rw [div_lt_iff₀ hγpos]
      linarith only [hγe, hpe, hden]
    have hd1 : d = 1 := by
      rcases Nat.lt_or_ge d 2 with h | h
      · omega
      · have h' : (2 : ℝ) ≤ d := by exact_mod_cast h
        linarith only [h', hdw, hw2]
    have hj1 : j = 1 := by
      rcases Nat.lt_or_ge j 2 with h | h
      · omega
      · have h' : (2 : ℝ) ≤ j := by exact_mod_cast h
        linarith only [h', hjw, hw2]
    subst hd1
    subst hj1
    have hA := (hlim 3).1
    have hZ := (hlim 3).2.congr fun n => (sub_div _ _ _).symm
    push_cast at hA hZ
    refine translates_false hP ha hA hZ ?_
      (C := fun n => prefixMembers (S n) ⌊(a + W / 2) * n⌋₊) (l := fun n => leastPositive (S n))
      (h := y₁) (hy₁mem.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2,
        fun c hc => (mem_prefixMembers.mp hc).2⟩) (hP.tendsto (a + W / 2)) hP.scale hy₁lim
      ?_ ?_ ?_ ?_
    rotate_left
    · linarith only [hγb, hμW2, hW, ha, ha₂]
    · linarith only [hξe, hγe, hden, hpe, hβpos, hβ₀]
    · linarith only [hγb, hbW, hγpos, hone]
    · linarith only [hξa, hμe, hγb, hpe, hone, hβ₀]
    filter_upwards [hfill 3 (by norm_num), hHiC] with n hn hHn z hA' hZ'
    have hA'' : 3 * μ n + 1 * levEndpoint ((y n - μ n) / 1) (Hi n).card ≤ z := by
      exact_mod_cast hA'
    have hZ'' : z + 1 * levEndpoint ((y n - μ n) / 1) (Hi n).card ≤ 3 * y n := by
      have : ((z + 1 * levEndpoint ((y n - μ n) / 1) (Hi n).card : ℕ) : ℝ) ≤
          ((3 * y n : ℕ) : ℝ) := by
        push_cast at hZ' ⊢
        linarith
      exact_mod_cast this
    exact mem_of_mem_nsmul hHn.2.2.2 (hn z (Subsingleton.elim _ _) hA'' hZ'')

/-- The light-donor exclusion at the cutoff of anchor A5. -/
theorem lightDonor (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 17 / 133 ≤ a) (ha₂ : a ≤ 19 / 140) (hm : 3 / 28 < P (37 / 84))
    (hp : P (a + (1 - 7 * a) / 3) ≤ (1 - 7 * a) / 12) : False :=
  lightDonor_of_shell hP (s := 37 / 84) (by linarith) ha₂ (by linarith) (by linarith)
    (shell_lt hP h420 (by linarith) (by linarith) hm) hp

end Erdos361.A5
