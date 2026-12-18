module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Growth rows for the middle scale mesh of Row 3

The stabilizer of a shorter projected power lies in the stabilizer of a
longer power. Hence the latter's cardinality controls the Kneser loss in
every shorter power. When its index diverges, this loss vanishes after
normalization. A short physical donor also grows into an actual window.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (addStab sumFinset subFin mem_subFin mem_addStab_iff)

namespace Erdos361.Row3

open Shared

/-- The stabilizer of the projected power at the actual target. -/
noncomputable def projectedStabilizer (S : AddSubmonoid ℕ) (y T h : ℕ) : AddSubgroup (ZMod y) :=
  addStab (h • rowResidues S y T)

private theorem power_stabilizer_mono {G : Type} [AddCommGroup G] [DecidableEq G]
    (R : Finset G) {k h : ℕ} (hk : k ≤ h) : addStab (k • R) ≤ addStab (h • R) := by
  intro z hz
  rw [mem_addStab_iff] at hz ⊢
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_nsmul, ← vadd_add_assoc, hz]

private theorem power_projection_subset (S : AddSubmonoid ℕ) (y T k : ℕ) :
    k • rowResidues S y T ⊆ rowResidues S y (k * T) := by
  classical
  rw [← T2.constant_sumFinset]
  intro r hr
  obtain ⟨f, hf, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hr
  have hmember (i : Fin k) : ∃ m : ℕ, m ∈ S ∧ m ≤ T ∧ (m : ZMod y) = f i := by
    obtain ⟨m, hm, hcast⟩ := Finset.mem_image.mp (hf i)
    obtain ⟨hT, hS⟩ := Finset.mem_filter.mp hm
    exact ⟨m, hS, Nat.le_of_lt_succ (Finset.mem_range.mp hT), hcast⟩
  choose m hS hT hcast using hmember
  have hm : (∑ i, m i) ∈ S := S.sum_mem fun i _ => hS i
  have hb : ∑ i, m i ≤ k * T := by
    calc
      _ ≤ ∑ _i : Fin k, T := Finset.sum_le_sum fun i _ => hT i
      _ = _ := by simp
  simpa only [Nat.cast_sum, hcast] using natCast_mem_rowResidues (x := y) hm hb

private theorem projected_growth_count (S : AddSubmonoid ℕ) {y T k h : ℕ}
    (hy : 0 < y) (hk : 1 ≤ k) (hkh : k ≤ h) :
    k * (rowResidues S y T).card ≤ (rowResidues S y (k * T)).card +
      (k - 1) * Nat.card (projectedStabilizer S y T h) := by
  classical
  let _ : NeZero y := ⟨hy.ne'⟩
  let R := rowResidues S y T
  let H (j : ℕ) := addStab (j • R)
  have hK : (subFin (H k)).card ≤ (subFin (H h)).card := by
    apply Finset.card_le_card
    intro z hz
    rw [mem_subFin] at hz ⊢
    exact power_stabilizer_mono R hkh hz
  have hKcard : Nat.card (H h) = (subFin (H h)).card := by
    have e : H h ≃ ↥(subFin (H h)) := Equiv.subtypeEquivRight fun z => (mem_subFin (H h) z).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hg := OpenMathAgents.kneser_multi k hk (fun _ : Fin k => R)
    (fun _ => ⟨0, zero_mem_rowResidues S y T⟩)
  simp only [T2.constant_sumFinset, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hg
  have hR : R.card ≤ (R + subFin (H k)).card := by
    apply Finset.card_le_card
    intro z hz
    exact Finset.mem_add.mpr ⟨z, hz, 0, OpenMathAgents.zero_mem_subFin (H k), add_zero _⟩
  have hproj : (k • R).card ≤ (rowResidues S y (k * T)).card :=
    Finset.card_le_card (power_projection_subset S y T k)
  change k * R.card ≤ (rowResidues S y (k * T)).card + (k - 1) * Nat.card (H h)
  rw [hKcard]
  exact ((Nat.mul_le_mul_left k hR).trans hg).trans (add_le_add hproj (Nat.mul_le_mul_left _ hK))

/-- A normalized upper bound for the stabilizer size controls the loss in the shorter powers. -/
theorem projected_growth {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y T : ℕ → ℕ} {Y t δ : ℝ} {k h : ℕ}
    (hP : IsProfile l S P) (hy : IsActualPeriod l S y Y) (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hk : 1 ≤ k) (hkh : k ≤ h)
    (hH : Tendsto (fun n => (Nat.card (projectedStabilizer (S n) (y n) (T n) h) : ℝ) / n) l (𝓝 δ)) :
    (k : ℝ) * windowMass P Y t ≤ windowMass P Y (k * t) + (k - 1 : ℕ) * δ := by
  have ht := projectedPrefixLimit l S P y Y hP hy T t hT
  have hTk : Tendsto (fun n => ((k * T n : ℕ) : ℝ) / n) l (𝓝 ((k : ℝ) * t)) := by
    simpa only [Nat.cast_mul, mul_div_assoc] using hT.const_mul (k : ℝ)
  have htk := projectedPrefixLimit l S P y Y hP hy _ _ hTk
  refine le_of_tendsto_of_tendsto (ht.const_mul (k : ℝ)) (htk.add (hH.const_mul ((k - 1 : ℕ) : ℝ))) ?_
  filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn
  have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun hz => by simp [hz] at hn
  have hcount := (Nat.cast_le (α := ℝ)).mpr (projected_growth_count (S n) hy₀ hk hkh (T := T n))
  push_cast only [Nat.cast_mul, Nat.cast_add] at hcount
  simpa only [mul_div_assoc, add_div] using div_le_div_of_nonneg_right hcount (Nat.cast_nonneg n)

/-- A diverging stabilizer index leaves no Kneser loss in the shorter powers. -/
theorem projected_growth_of_diverging {l : Filter ℕ} [l.NeBot]
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {y T : ℕ → ℕ} {Y t : ℝ} {k h : ℕ}
    (hP : IsProfile l S P) (hy : IsActualPeriod l S y Y) (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hk : 1 ≤ k) (hkh : k ≤ h)
    (he : Tendsto (fun n => (projectedStabilizer (S n) (y n) (T n) h).index) l atTop) :
    (k : ℝ) * windowMass P Y t ≤ windowMass P Y (k * t) := by
  have hrate := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp he
  have hzero : Tendsto
      (fun n => (Nat.card (projectedStabilizer (S n) (y n) (T n) h) : ℝ) / n) l (𝓝 0) := by
    have hlim := hrate.mul hy.tendsto
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn
    have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun hz => by simp [hz] at hn
    let _ : NeZero (y n) := ⟨hy₀.ne'⟩
    let H := projectedStabilizer (S n) (y n) (T n) h
    have he₀ : (H.index : ℝ) ≠ 0 := by
      exact_mod_cast (show H.index ≠ 0 from AddSubgroup.index_ne_zero_of_finite)
    have hcard : Nat.card H * H.index = y n := by rw [AddSubgroup.card_mul_index, Nat.card_zmod]
    have hcard' : (Nat.card H : ℝ) * H.index = y n := by exact_mod_cast hcard
    change (1 / (H.index : ℝ)) * ((y n : ℝ) / n) = (Nat.card H : ℝ) / n
    rw [← mul_div_assoc, one_div_mul_eq_div, ← hcard', mul_div_cancel_right₀ _ he₀]
  simpa only [mul_zero, add_zero] using projected_growth hP hy hT hk hkh hzero

/-- Trim the actual equal slots within the omission budget. Along the ultrafilter their
power stabilizer has a fixed index, or its index diverges and every shorter power grows
without a normalized Kneser loss. -/
theorem mesh_growth_or_fixed_index {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} {h : ℕ} (hP : StandingProfile U S P a) (hy : IsActualPeriod U S y Y)
    (hh : 0 < h) (ht : 0 ≤ t) (hbudget : (h : ℝ) * t ≤ 1 + Y) :
    ∃ T : ℕ → ℕ, Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      (∀ᶠ n in U, h * T n + 1 ≤ n + y n) ∧
      ((∃ e : ℕ, 0 < e ∧ ∀ᶠ n in U, (projectedStabilizer (S n) (y n) (T n) h).index = e) ∨
        ((h : ℝ) * windowMass P Y t ≤ Y ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ h → (k : ℝ) * windowMass P Y t ≤ windowMass P Y (k * t))) := by
  classical
  obtain ⟨W, -, hlim, hbud, horder, -⟩ := inwardTrim U S P y Y (fun n => n) 1 h
    (fun _ => t) hP.toIsProfile hy (tendsto_natCast_div_self hP.le_atTop) (by linarith [hy.pos])
    (fun _ => ht) (by simpa [Finset.sum_const, mul_comm] using hbudget)
  let i : Fin h := ⟨0, hh⟩
  let T := W i
  have hsame (j : Fin h) (n : ℕ) : W j n = T n :=
    le_antisymm (horder j i le_rfl n) (horder i j le_rfl n)
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) := hlim i
  have hb : ∀ᶠ n in U, h * T n + 1 ≤ n + y n := by
    filter_upwards [hbud] with n hn
    simpa only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hn
  refine ⟨T, hT, hb, ?_⟩
  let order (n : ℕ) := (projectedStabilizer (S n) (y n) (T n) h).index
  by_cases hlarge : Tendsto order U atTop
  · have hgrow (k : ℕ) (hk : 1 ≤ k) (hkh : k ≤ h) :
        (k : ℝ) * windowMass P Y t ≤ windowMass P Y (k * t) :=
      projected_growth_of_diverging hP.toIsProfile hy hT hk hkh hlarge
    exact Or.inr ⟨(hgrow h hh le_rfl).trans
      ((windowMassBounds U S P y Y hP.toIsProfile hy).2.2 _).2, hgrow⟩
  obtain ⟨M, hM⟩ := not_forall.mp (mt tendsto_atTop.mpr hlarge)
  have hsmall : ∀ᶠ n in U, order n < M := (Ultrafilter.eventually_not.mpr hM).mono
    fun _ h => lt_of_not_ge h
  let clipped (n : ℕ) : Fin (M + 1) := ⟨min (order n) M, Nat.lt_succ_of_le (min_le_right _ _)⟩
  obtain ⟨e, he⟩ := exists_eventually_eq_of_finite U clipped
  have hfixed : ∀ᶠ n in U, order n = (e : ℕ) := by
    filter_upwards [hsmall, he] with n hn he
    have he' := congrArg Fin.val he
    change min (order n) M = (e : ℕ) at he'
    simpa only [min_eq_left hn.le] using he'
  obtain ⟨n, hn, horder⟩ := ((hy.tendsto.eventually (lt_mem_nhds hy.pos)).and hfixed).exists
  have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun hz => by simp [hz] at hn
  let _ : NeZero (y n) := ⟨hy₀.ne'⟩
  have hpos : 0 < order n := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  exact Or.inl ⟨e, horder ▸ hpos, hfixed⟩

/-- The sums of a physical donor that fit in one period are counted by the window at their top. -/
theorem mesh_donor_window {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {Y bot top : ℝ} {h : ℕ} (hP : IsProfile l S P) (hy : IsActualPeriod l S y Y)
    (hh : 1 ≤ h) (hb : 0 ≤ bot) (hbt : bot ≤ top) (hwidth : (h : ℝ) * (top - bot) ≤ Y) :
    (h : ℝ) * (P top - P bot) ≤ windowMass P Y (h * top) := by
  have hg := growthLimit hP hy hh 0 hb hbt
  simp only [Nat.cast_zero, zero_mul, add_zero] at hg
  exact hg.trans (sub_le_sub_left (profile_monotone hP (by linarith)) _)

end Erdos361.Row3
