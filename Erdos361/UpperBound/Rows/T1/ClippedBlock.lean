module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extract the endpoints and mass of a moving clipped prefix -/

@[expose] public section

open Filter Topology

namespace Erdos361.T1

/-- The members strictly above the lower cutoff and at most the upper cutoff. -/
noncomputable def clippedMembers (S : AddSubmonoid ℕ) (T E : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc T E).filter (· ∈ S)

/-- A clipped prefix of positive limiting mass has limiting endpoints and a finite donor block. -/
structure ClippedBlock (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (T E lo hi : ℕ → ℕ) (t c a b : ℝ) : Prop where
  /-- Along the ultrafilter, both endpoints belong to the block and enclose all of its points. -/
  members : ∀ᶠ n in U, lo n ∈ clippedMembers (S n) (T n) (E n) ∧
    hi n ∈ clippedMembers (S n) (T n) (E n) ∧
    clippedMembers (S n) (T n) (E n) ⊆ Finset.Icc (lo n) (hi n) ∧
    ∀ z ∈ clippedMembers (S n) (T n) (E n), z ∈ S n
  /-- The clipped mass is the difference of the two prefix masses. -/
  mass : Tendsto (fun n => ((clippedMembers (S n) (T n) (E n)).card : ℝ) / n) U (𝓝 (P c - P t))
  /-- The minimum and maximum converge after normalization. -/
  leastScale : Tendsto (fun n => (lo n : ℝ) / n) U (𝓝 a)
  greatestScale : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 b)
  /-- The limiting block stays inside the limiting clipping interval. -/
  lower : t ≤ a
  upper : b ≤ c
  /-- The entire block fits in the prefix at its greatest scale. -/
  mass_le_profile : P c - P t ≤ P b

/-- Moving cutoffs of a fixed profile extract a clipped block whenever the limiting mass is
positive. The block's greatest scale can be used in any prefix bound for the same profile. -/
theorem exists_clippedBlock {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {T E : ℕ → ℕ} {t c : ℝ} (hP : IsProfile U S P) (hTE : ∀ᶠ n in U, T n ≤ E n)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c)) (hm : 0 < P c - P t) :
    ∃ lo hi a b, ClippedBlock U S P T E lo hi t c a b := by
  classical
  let X (n : ℕ) := clippedMembers (S n) (T n) (E n)
  have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P c - P t)) := by
    refine ((Shared.profileAlongCutoffs U S P hP E c hE).sub
      (Shared.profileAlongCutoffs U S P hP T t hT)).congr' (hTE.mono fun n hn => ?_)
    rw [Shared.semigroupPrefixCard_eq_add (S n) hn]
    change (((semigroupPrefixCard (S n) (T n) : ℕ) + (X n).card : ℕ) : ℝ) / n - _ = _
    push_cast
    ring
  have hne : ∀ᶠ n in U, (X n).Nonempty := by
    filter_upwards [hmass.eventually (lt_mem_nhds hm)] with n hn
    by_contra! he
    rw [he] at hn
    simp at hn
  let lo (n : ℕ) := if hn : (X n).Nonempty then (X n).min' hn else 0
  let hi (n : ℕ) := (X n).sup id
  have hmem : ∀ᶠ n in U, lo n ∈ X n ∧ hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n) ∧
      ∀ z ∈ X n, z ∈ S n := by
    filter_upwards [hne] with n hn
    have hlo : lo n = (X n).min' hn := by simp [lo, hn]
    have hhi : hi n ∈ X n := by simpa [hi] using Finset.sup_mem_of_nonempty (f := id) hn
    refine ⟨hlo ▸ (X n).min'_mem hn, hhi,
      fun z hz => Finset.mem_Icc.mpr ⟨hlo ▸ (X n).min'_le z hz, Finset.le_sup (f := id) hz⟩,
      fun z hz => (Finset.mem_filter.mp hz).2⟩
  have hfin : ∀ᶠ n in U, (T n : ℝ) / n ≤ (lo n : ℝ) / n ∧ (lo n : ℝ) / n ≤ (hi n : ℝ) / n ∧
      (hi n : ℝ) / n ≤ (E n : ℝ) / n := by
    filter_upwards [hmem] with n hn
    have hl := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn.1).1).1.le
    have hhi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn.2.1).1).2
    have hlh := (Finset.mem_Icc.mp (hn.2.2.1 hn.1)).2
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity),
      div_le_div_of_nonneg_right (by exact_mod_cast hlh) (by positivity),
      div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by positivity)⟩
  obtain ⟨a, -, -, hlo⟩ := Shared.boundedTendsto U (fun n => (lo n : ℝ) / n) 0 (c + 1) (by
    filter_upwards [hfin, hE.eventually (gt_mem_nhds (lt_add_one c))] with n hn hEn
    exact ⟨by positivity, (hn.2.1.trans hn.2.2).trans hEn.le⟩)
  obtain ⟨b, -, -, hhi⟩ := Shared.boundedTendsto U (fun n => (hi n : ℝ) / n) 0 (c + 1) (by
    filter_upwards [hfin, hE.eventually (gt_mem_nhds (lt_add_one c))] with n hn hEn
    exact ⟨by positivity, hn.2.2.trans hEn.le⟩)
  have hbmass : P c - P t ≤ P b := by
    apply le_of_tendsto_of_tendsto hmass (Shared.profileAlongCutoffs U S P hP hi b hhi)
    filter_upwards [hmem] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show (X n).card ≤ semigroupPrefixCard (S n) (hi n) from Finset.card_le_card
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1).1; omega,
          (Finset.mem_Icc.mp (hn.2.2.1 hz)).2⟩, hn.2.2.2 z hz⟩))
  exact ⟨lo, hi, a, b, hmem, hmass, hlo, hhi,
    le_of_tendsto_of_tendsto hT hlo (hfin.mono fun _ hn => hn.1),
    le_of_tendsto_of_tendsto hhi hE (hfin.mono fun _ hn => hn.2.2), hbmass⟩

end Erdos361.T1
