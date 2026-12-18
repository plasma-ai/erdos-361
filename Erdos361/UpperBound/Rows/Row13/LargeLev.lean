module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.T1.Anchor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The translated Lev intervals above the three-window scale -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

/-- Repeated sums of members of a submonoid remain in the submonoid. -/
private theorem row13_mem_of_block {S : AddSubmonoid ℕ} {X : Finset ℕ} (hX : ∀ w ∈ X, w ∈ S)
    {k w : ℕ} (hw : w ∈ k • X) : w ∈ S := by
  induction k generalizing w with
  | zero =>
    have hw0 : w = 0 := by simpa using hw
    simp [hw0]
  | succ k ih =>
    rw [succ_nsmul] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hw
    exact S.add_mem (ih hx) (hX y hy)

/-- An excessive profile at minimum scale at least `s / 3` must fall into one of the
two ranges left by the translated Lev intervals. -/
theorem row13_largeScale_ranges {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 1 / 3 < s) (hs1 : s < 2 / 5) (ha : s / 3 ≤ a) (hexcess : s / 4 < P s) :
    (1 / 2 - 3 * s / 4 ≤ a ∧ a ≤ 1 / 3 - s / 4) ∨ a ≤ 1 / 4 - 3 * s / 8 := by
  classical
  let E (n : ℕ) := ⌊s * n⌋₊
  let X (n : ℕ) := (Finset.Icc 1 (E n)).filter (· ∈ S n)
  let x (n : ℕ) := leastPositive (S n)
  let y (n : ℕ) := if hn : (X n).Nonempty then (X n).max' hn else 0
  have hXcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have hXpos : 0 < P s := by linarith
  have hXne : ∀ᶠ n in U, (X n).Nonempty := by
    filter_upwards [hXcard.eventually (lt_mem_nhds hXpos)] with n hn
    by_contra h
    have he : (X n).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    simp [he] at hn
  have hXmin (n : ℕ) (hXn : (X n).Nonempty) :
      x n ∈ X n ∧ y n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n) := by
    have hminS : x n ∈ {z | 0 < z ∧ z ∈ S n} := by
      apply Nat.sInf_mem
      obtain ⟨z, hz⟩ := hXn
      obtain ⟨hzB, hzS⟩ := Finset.mem_filter.mp hz
      exact ⟨z, (Finset.mem_Icc.mp hzB).1, hzS⟩
    have hlo (z : ℕ) (hz : z ∈ X n) : x n ≤ z :=
      Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S n} from
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩)
    have hyX : y n ∈ X n := by simpa only [y, dite_eq_left hXn] using (X n).max'_mem hXn
    have hyE := (Finset.mem_Icc.mp (Finset.mem_filter.mp hyX).1).2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hminS.1, (hlo _ hyX).trans hyE⟩, hminS.2⟩,
      hyX, fun z hz => Finset.mem_Icc.mpr ⟨hlo _ hz, ?_⟩⟩
    simpa only [y, dite_eq_left hXn] using (X n).le_max' z hz
  have hEn (n : ℕ) : (E n : ℝ) ≤ s * n :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  obtain ⟨b, -, hb, hbLim⟩ := Shared.boundedTendsto U (fun n => (y n : ℝ) / n) 0 s (by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hXne] with n hn hXn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hyE := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hXmin n hXn).2.1).1).2
    exact ⟨by positivity, (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr hyE).trans (hEn n))⟩)
  have hPb : P b = P s := by
    have hplim := Shared.profileAlongCutoffs U S P hP.toIsProfile y b hbLim
    refine tendsto_nhds_unique (hplim.congr' ?_) (hP.tendsto s)
    filter_upwards [hXne] with n hn
    have hX := hXmin n hn
    have hcount : semigroupPrefixCard (S n) (y n) = semigroupPrefixCard (S n) (E n) := by
      unfold semigroupPrefixCard
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hyE := (Finset.mem_Icc.mp (Finset.mem_filter.mp hX.2.1).1).2
      refine ⟨fun hz => ⟨⟨hz.1.1, hz.1.2.trans hyE⟩, hz.2⟩, fun hz => ⟨⟨hz.1.1, ?_⟩, hz.2⟩⟩
      exact (Finset.mem_Icc.mp (hX.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hz.1, hz.2⟩))).2
    change (semigroupPrefixCard (S n) (y n) : ℝ) / n = (semigroupPrefixCard (S n) (E n) : ℝ) / n
    rw [hcount]
  have hbThird : 1 / 3 < b := by
    by_contra! h
    have h₀ := Shared.profile_monotone hP.toIsProfile h
    have h₁ := T1.profile_le_third hP
      (hS.mono fun _ hn => ⟨(by decide : 6 ∣ 30).trans hn.1, hn.2⟩)
    rw [hPb] at h₀
    linarith
  have hwLim : Tendsto (fun n => (((y n - x n : ℕ) : ℝ) / n)) U (𝓝 (b - a)) := by
    refine (hbLim.sub hP.scale).congr' ?_
    filter_upwards [hXne] with n hn
    have hX := hXmin n hn
    have hxy := (Finset.mem_Icc.mp (hX.2.2 hX.2.1)).1
    rw [Nat.cast_sub hxy, sub_div]
  obtain ⟨d, j, ρ, hd, hj, -, -, -, hwLo, hwHi, hblock, hends⟩ :=
    Shared.levLimitingBlock U X x y (P s) a (b - a) hP.le_atTop
      (hXne.mono fun n hn => hXmin n hn) hXcard hXpos hP.scale hwLim
  have hjd : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hXpos.le]
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj2 : j ≤ 2 := (Nat.le_mul_of_pos_left j hd).trans hjd
  have hhit (k : ℕ) (hk : 2 * j ≤ k) (hρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hlo : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s < 1)
      (hhi : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P s) :
      False := by
    let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hLo := (hends k).1.eventually (gt_mem_nhds hlo)
    have hHi := (hends k).2.eventually (lt_mem_nhds hhi)
    have hnpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
    have hEv := ((((hnpos.and hP.omits).and hρ).and
      (hblock k hk)).and hLo).and hHi
    obtain ⟨n, ⟨⟨⟨⟨⟨hn, hnS⟩, hnr⟩, hnb⟩, hnlower⟩, hnupper⟩⟩ := hEv.exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((k * x n + Γ n : ℕ) : ℝ) / n < 1 := hnlower
    have hZ : 1 < ((k * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n := hnupper
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [← sub_div, lt_div_iff₀ hn', one_mul] at hZ
    have hL' : k * x n + Γ n ≤ n := by exact_mod_cast hL.le
    have hZ' : n + Γ n ≤ k * y n := by
      exact_mod_cast (show (n : ℝ) + Γ n ≤ ((k * y n : ℕ) : ℝ) by linarith)
    exact hnS (row13_mem_of_block (fun w hw => (Finset.mem_filter.mp hw).2)
      (hnb n hnr hL' hZ'))
  interval_cases d <;> interval_cases j
  · have hρ (k : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    have hL₃ : (3 : ℝ) * a + 2 * (b - a) - 2 * P s < 1 := by
      norm_num at hwLo
      linarith
    have hZ₄ : 1 < (4 : ℝ) * a + 2 * (b - a) + 2 * P s := by
      norm_num at hwHi
      linarith
    have h₃ : b + 2 * a + 2 * P s ≤ 1 := by
      by_contra! h
      exact hhit 3 (by decide) (hρ 3) (by norm_num; linarith) (by norm_num; linarith)
    have h₄ : 1 ≤ 2 * a + 2 * b - 2 * P s := by
      by_contra! h
      exact hhit 4 (by decide) (hρ 4) (by norm_num; linarith) (by norm_num; linarith)
    left
    norm_num at hwLo
    constructor <;> linarith
  · have hρ : ∀ᶠ n : ℕ in U, (n : ZMod 1) = 4 * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    right
    by_contra! h
    exact hhit 4 (by decide) hρ (by norm_num; linarith) (by norm_num; linarith)
  · have hρ : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 4 * ρ := by
      filter_upwards [hS] with n hn
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 30).trans hn.1)]
      have h4 : (4 : ZMod 2) = 0 := by decide
      rw [h4, zero_mul]
    exfalso
    norm_num at hwLo hwHi
    exact hhit 4 (by decide) hρ (by norm_num; linarith) (by norm_num; linarith)
  · omega

end Erdos361
