module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The greatest member of a positive prefix

A standing profile with positive mass at a cutoff `s` has, at each large target, a positive
prefix `S ∩ [1, s n]` whose least member is the least positive member of `S`. Along an
ultrafilter its greatest member has a limiting scale `b ≤ s`, and the profile is constant
between `b` and `s`. The physical terminals of rows 14 and 18 and anchors A7 and A8 argue from
this top scale. -/

@[expose] public section

open Filter Topology

namespace Erdos361

/-- Every member of the positive prefix is at least the least positive member. -/
theorem leastPositive_le_of_mem_prefixMembers {S : AddSubmonoid ℕ} {E z : ℕ}
    (hz : z ∈ prefixMembers S E) : leastPositive S ≤ z :=
  Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S} from
    ⟨(mem_prefixMembers.mp hz).1.1, (mem_prefixMembers.mp hz).2⟩)

/-- Every member of a nonempty positive prefix lies between the least positive member of the
submonoid and the greatest member of the prefix. -/
theorem prefixMembers_extremes {S : AddSubmonoid ℕ} {E : ℕ} (hX : (prefixMembers S E).Nonempty) :
    leastPositive S ∈ prefixMembers S E ∧ (prefixMembers S E).max' hX ∈ prefixMembers S E ∧
      prefixMembers S E ⊆ Finset.Icc (leastPositive S) ((prefixMembers S E).max' hX) := by
  classical
  have hmem (z : ℕ) : z ∈ prefixMembers S E ↔ (1 ≤ z ∧ z ≤ E) ∧ z ∈ S := mem_prefixMembers
  have hminS : leastPositive S ∈ {z | 0 < z ∧ z ∈ S} := by
    apply Nat.sInf_mem
    obtain ⟨z, hz⟩ := hX
    obtain ⟨⟨hz1, -⟩, hzS⟩ := (hmem z).mp hz
    exact ⟨z, hz1, hzS⟩
  have hlo (z : ℕ) (hz : z ∈ prefixMembers S E) : leastPositive S ≤ z := by
    obtain ⟨⟨hz1, -⟩, hzS⟩ := (hmem z).mp hz
    exact Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S} from ⟨hz1, hzS⟩)
  have hyX := (prefixMembers S E).max'_mem hX
  have hyE := ((hmem _).mp hyX).1.2
  refine ⟨(hmem _).mpr ⟨⟨hminS.1, (hlo _ hyX).trans hyE⟩, hminS.2⟩, hyX, fun z hz =>
    Finset.mem_Icc.mpr ⟨hlo _ hz, (prefixMembers S E).le_max' z hz⟩⟩

/-- **The top scale of a positive prefix.** If a standing profile has positive mass at
`s ≥ 0`, the greatest members `y n` of the prefixes `S n ∩ [1, s n]` have a limiting scale `b`
with `a ≤ b ≤ s` along the ultrafilter, the profile takes the same value at `b` and `s`, and the
widths `y n - x n` have limiting scale `b - a`. -/
theorem exists_prefixTop {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hpos : 0 < P s) :
    ∃ (y : ℕ → ℕ) (b : ℝ), a ≤ b ∧ b ≤ s ∧ P b = P s ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
      Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)) ∧
      ∀ᶠ n in U, leastPositive (S n) ∈ prefixMembers (S n) ⌊s * n⌋₊ ∧
        y n ∈ prefixMembers (S n) ⌊s * n⌋₊ ∧
        prefixMembers (S n) ⌊s * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n) := by
  classical
  let E (n : ℕ) := ⌊s * n⌋₊
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let x (n : ℕ) := leastPositive (S n)
  let y (n : ℕ) := if hn : (X n).Nonempty then (X n).max' hn else 0
  have hXcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have hXne : ∀ᶠ n in U, (X n).Nonempty := by
    filter_upwards [hXcard.eventually (lt_mem_nhds hpos)] with n hn
    by_contra h
    have he : (X n).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    simp [he] at hn
  have hXmin (n : ℕ) (hXn : (X n).Nonempty) :
      x n ∈ X n ∧ y n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n) := by
    simpa only [y, dite_eq_left hXn] using prefixMembers_extremes hXn
  have hyE (n : ℕ) (hXn : (X n).Nonempty) : y n ≤ E n := by
    have h := (hXmin n hXn).2.1
    simp only [X, prefixMembers, Finset.mem_filter, Finset.mem_Icc] at h
    exact h.1.2
  have hEn (n : ℕ) : (E n : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))
  have hnpos := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨b, -, hb, hbLim⟩ := Shared.boundedTendsto U (fun n => (y n : ℝ) / n) 0 s (by
    filter_upwards [hnpos, hXne] with n hn hXn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by positivity, (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr (hyE n hXn)).trans (hEn n))⟩)
  have hPb : P b = P s := by
    have hplim := Shared.profileAlongCutoffs U S P hP.toIsProfile y b hbLim
    refine tendsto_nhds_unique (hplim.congr' ?_) (hP.tendsto s)
    filter_upwards [hXne] with n hn
    have hX := hXmin n hn
    have hcount : semigroupPrefixCard (S n) (y n) = semigroupPrefixCard (S n) (E n) := by
      rw [← card_prefixMembers, ← card_prefixMembers]
      congr 1
      ext z
      simp only [prefixMembers, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun hz => ⟨⟨hz.1.1, hz.1.2.trans (hyE n hn)⟩, hz.2⟩, fun hz => ⟨⟨hz.1.1, ?_⟩, hz.2⟩⟩
      have hzX : z ∈ X n := by
        simp only [X, prefixMembers, Finset.mem_filter, Finset.mem_Icc]
        exact hz
      exact (Finset.mem_Icc.mp (hX.2.2 hzX)).2
    change (semigroupPrefixCard (S n) (y n) : ℝ) / n = (semigroupPrefixCard (S n) (E n) : ℝ) / n
    rw [hcount]
  have hxy : ∀ᶠ n in U, x n ≤ y n := by
    filter_upwards [hXne] with n hn
    have hX := hXmin n hn
    exact (Finset.mem_Icc.mp (hX.2.2 hX.2.1)).1
  have hab : a ≤ b := le_of_tendsto_of_tendsto hP.scale hbLim (by
    filter_upwards [hxy] with n hn
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg n))
  have hwLim : Tendsto (fun n => (((y n - x n : ℕ) : ℝ) / n)) U (𝓝 (b - a)) := by
    refine (hbLim.sub hP.scale).congr' ?_
    filter_upwards [hxy] with n hn
    rw [Nat.cast_sub hn, sub_div]
  exact ⟨y, b, hab, hb, hPb, hbLim, hwLim, hXne.mono fun n hn => hXmin n hn⟩

end Erdos361
