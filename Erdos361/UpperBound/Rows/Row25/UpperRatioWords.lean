module

public import Erdos361.UpperBound.Rows.Row25.HighWords
import Erdos361.UpperBound.Anchors.A11.Floor
import Erdos361.UpperBound.Anchors.A11.Row25
import Erdos361.UpperBound.Rows.Row25.TopQuotients
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # The order floor for four full slots at the upper ratio -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row25

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- An excess at a moving cutoff leaves an excess at the fixed cutoff `7/30`. -/
theorem upperRatio_fixedCutoff_excess (hP : StandingProfile U S P a)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (hexcess : bound s < P s) : 1 / 30 < P (7 / 30) := by
  unfold bound at hexcess
  rcases le_total s (7 / 30) with h | h
  · linarith only [hs, hexcess, profile_monotone hP.toIsProfile h]
  · linarith only [hs', hexcess, profile_sub_le hP.toIsProfile h]

/-- The two window counts in the upper ratio band. At the common edge,
the additional window has zero width above the minimum. -/
theorem upperRatio_windowCounts (hs : 0 ≤ s)
    (ha : 1593 / 8000 * s ≤ a) (ha' : a ≤ s / 4) :
    (4 * a ≤ s ∧ s ≤ 5 * a) ∨ (5 * a ≤ s ∧ s ≤ 6 * a) := by
  rcases le_total s (5 * a) with h | h
  · exact Or.inl ⟨by linarith, h⟩
  · exact Or.inr ⟨h, by linarith⟩

/-- A word with four intact top slots in its own aperiodic quotient
has order at least 64. The remaining slots can be any finite sumset. -/
theorem upperRatio_fourFull_orderFloor (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 4620 ∣ n) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1 / 40 ≤ a) (has : a ≤ s) (hexcess : bound s < P s)
    {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y) (hY : Y ≤ 4 * a)
    {e : ℕ → ℕ} {R : (n : ℕ) → Finset (ZMod (e n))}
    (hword : ∀ᶠ n in U, 0 < e n ∧ e n ∣ y n ∧ (0 : ZMod (e n)) ∈ R n ∧
      let A := rowResidues (S n) (e n) ⌊s * n⌋₊
      (n : ZMod (e n)) ∉ ((A + A) + (A + A)) + R n ∧
      Aperiodic (((A + A) + (A + A)) + R n)) :
    ∀ᶠ n in U, 64 ≤ e n := by
  have hfour : ∀ᶠ n in U, 0 < e n ∧ e n ∣ y n ∧
      let A := rowResidues (S n) (e n) ⌊s * n⌋₊
      (n : ZMod (e n)) ∉ (A + A) + (A + A) ∧ Aperiodic ((A + A) + (A + A)) := by
    filter_upwards [hword] with n hn
    obtain ⟨he, hed, h0, hmiss, haper⟩ := hn
    refine ⟨he, hed, ?_, Aperiodic.of_add haper⟩
    intro h
    exact hmiss (by simpa only [add_zero] using Finset.add_mem_add h h0)
  exact A11.fourFull_order_floor_eventually (A11.fourFullWidthBound_row25 hs hs') hP hdiv
    ha has hy hY (by simpa [bound] using hexcess) hfour

/-- The fixed-order floor applies to the actual stabilizer quotient of
a strict word of four top slots and any prescribed shorter slots at
a period of scale at most four times the minimum. -/
theorem upperRatio_exists_wordOrder (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 4620 ∣ n) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1 / 40 ≤ a) (has : a ≤ s) (hexcess : bound s < P s)
    {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y) (hY : Y ≤ 4 * a)
    {h : ℕ} (ts : Fin h → ℝ) (ht : ∀ i, 0 ≤ ts i) (hbudget : 4 * s + ∑ i, ts i < 1 + Y) :
    let cutoffs : Fin (4 + h) → ℝ := Fin.append (fun _ => s) ts
    ∃ e : ℕ → ℕ, ∀ᶠ n in U, 64 ≤ e n ∧ e n ∣ y n ∧
      let A := fun i => rowResidues (S n) (e n) ⌊cutoffs i * n⌋₊
      (n : ZMod (e n)) ∉ sumFinset A ∧ Aperiodic (sumFinset A) ∧
      (∑ i, (A i).card) + 2 ≤ e n + (4 + h) ∧
      ∀ i, (rowResidues (S n) (y n) ⌊cutoffs i * n⌋₊).card * e n ≤ (A i).card * y n := by
  classical
  let cutoffs : Fin (4 + h) → ℝ := Fin.append (fun _ => s) ts
  let T (n : ℕ) (i : Fin (4 + h)) := ⌊cutoffs i * n⌋₊
  let B (n : ℕ) (i : Fin (4 + h)) := rowResidues (S n) (y n) (T n i)
  let C (n : ℕ) (e : ℕ) (i : Fin (4 + h)) := rowResidues (S n) e (T n i)
  have hcut (i : Fin (4 + h)) : 0 ≤ cutoffs i := by
    refine Fin.addCases (motive := fun j => 0 ≤ cutoffs j) (fun _ => ?_) (fun j => ?_) i
    · simpa [cutoffs] using (show 0 ≤ s by linarith)
    · simpa [cutoffs] using ht j
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hbud := high_floorBudget hP hy hone hcut
    (by simpa [cutoffs, Fin.sum_univ_add, nsmul_eq_mul] using hbudget)
  have hy₀ : ∀ᶠ n in U, 0 < y n := by
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn
    exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hn
  have hchoice (n : ℕ) : ∃ e : ℕ, 0 < y n → y n ∈ S n → n ∉ S n →
      (∑ i, T n i) + 1 ≤ n + y n →
      0 < e ∧ e ∣ y n ∧ (n : ZMod e) ∉ sumFinset (C n e) ∧ Aperiodic (sumFinset (C n e)) ∧
      (∑ i, (C n e i).card) + 2 ≤ e + (4 + h) ∧
      ∀ i, (B n i).card * e ≤ (C n e i).card * y n := by
    by_cases hzero : 0 < y n
    · let _ : NeZero (y n) := ⟨hzero.ne'⟩
      obtain ⟨e, hed, he, hpre, haper, -, hrank, hsize⟩ :=
        kneserZModQuotient (y n) (4 + h) (B n) (by omega)
          (fun i => ⟨0, zero_mem_rowResidues (S n) (y n) (T n i)⟩)
      refine ⟨e, fun _ hym hn hb => ?_⟩
      have hmiss : (n : ZMod (y n)) ∉ sumFinset (B n) :=
        wordOmission (S n) n (y n) (4 + h) (T n) hn hym hzero hb
      have hcast (i : Fin (4 + h)) :
          (B n i).image (ZMod.cast : ZMod (y n) → ZMod e) = C n e i :=
        image_cast_rowResidues hed (T n i)
      simp only [hcast] at hpre haper hrank hsize
      have hmiss' : (n : ZMod e) ∉ sumFinset (C n e) := by
        rw [← ZMod.cast_natCast hed n]
        exact mt (hpre (n : ZMod (y n))).mpr hmiss
      exact ⟨he, hed, hmiss', haper, hrank _ hmiss, hsize⟩
    · exact ⟨0, fun hz => False.elim (hzero hz)⟩
  choose e he using hchoice
  have hgood : ∀ᶠ n in U, 0 < e n ∧ e n ∣ y n ∧ (n : ZMod (e n)) ∉ sumFinset (C n (e n)) ∧
      Aperiodic (sumFinset (C n (e n))) ∧ (∑ i, (C n (e n) i).card) + 2 ≤ e n + (4 + h) ∧
      ∀ i, (B n i).card * e n ≤ (C n (e n) i).card * y n := by
    filter_upwards [hy₀, hy.mem, hP.omits, hbud] with n hy₀n hyn hnn hbn
    exact he n hy₀n hyn hnn hbn
  let R (n : ℕ) := sumFinset (fun i : Fin h => rowResidues (S n) (e n) ⌊ts i * n⌋₊)
  have hword : ∀ᶠ n in U, 0 < e n ∧ e n ∣ y n ∧ (0 : ZMod (e n)) ∈ R n ∧
      let A := rowResidues (S n) (e n) ⌊s * n⌋₊
      (n : ZMod (e n)) ∉ ((A + A) + (A + A)) + R n ∧ Aperiodic (((A + A) + (A + A)) + R n) := by
    filter_upwards [hgood] with n hn
    let A := rowResidues (S n) (e n) ⌊s * n⌋₊
    have hsum : sumFinset (C n (e n)) = ((A + A) + (A + A)) + R n := by
      rw [high_sumFinset_eq_sum, Fin.sum_univ_add]
      simp only [R, high_sumFinset_eq_sum]
      simp only [C, T, cutoffs, Fin.append_left, Fin.append_right, A, Fin.sum_univ_four]
      abel
    have h0 : (0 : ZMod (e n)) ∈ R n := (mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => zero_mem_rowResidues (S n) (e n) ⌊ts i * n⌋₊, by simp⟩
    refine ⟨hn.1, hn.2.1, h0, ?_⟩
    change (n : ZMod (e n)) ∉ ((A + A) + (A + A)) + R n ∧
      Aperiodic (((A + A) + (A + A)) + R n)
    rw [← hsum]
    exact ⟨hn.2.2.1, hn.2.2.2.1⟩
  have hfloor := upperRatio_fourFull_orderFloor hP hdiv hs hs' ha has hexcess hy hY hword
  exact ⟨e, (hfloor.and hgood).mono fun _ hn => ⟨hn.1, hn.2.2⟩⟩

/-- The basic rows of the remaining upper-ratio cover, for its four- or five-window count. -/
theorem upperRatio_windowRows (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1593 / 8000 * s ≤ a) (ha' : a ≤ s / 4) (hexcess : bound s < P s) :
    ∃ K : ℕ, (K = 4 ∨ K = 5) ∧
      let m := fun i : ℕ => windowMass P a (s - (i : ℝ) * a)
      P s = (∑ i ∈ Finset.range K, m i) ∧ m 0 ≤ a / 4 ∧
        (∀ i : ℕ, m (i + 1) ≤ m i) ∧
        ∀ i : ℕ, i < K → m i ≤ min a (s - (i : ℝ) * a - a) := by
  have ha₀ : 1 / 40 ≤ a := by linarith
  have ha₁ : a ≤ 1 / 10 := by linarith
  rcases upperRatio_windowCounts (by linarith) ha ha' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact ⟨4, Or.inl rfl, ratio_windowRows hP hdiv hs hs' ha₀ ha₁ hexcess
      (by simpa using h₀) (by norm_num; linarith)⟩
  · exact ⟨5, Or.inr rfl, ratio_windowRows hP hdiv hs hs' ha₀ ha₁ hexcess
      (by simpa using h₀) (by norm_num; linarith)⟩

end Erdos361.Row25
