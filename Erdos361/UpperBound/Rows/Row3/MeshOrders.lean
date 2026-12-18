module

public import Erdos361.UpperBound.Rows.Row3.MeshGrowth
public import Erdos361.UpperBound.Rows.Row3.PurePower
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The fixed-index branch of the middle mesh

At a fixed index the actual stabilizer quotient gives the normalized density
bound in every bin of the prefix. The omitted power also constrains its rank,
with the half-word correction at even arity.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The data needed from an actual fixed-index branch at a mesh cutoff. -/
structure FixedMeshDensity (P : ℝ → ℝ) (Y t : ℝ) (h e c : ℕ) : Prop where
  order_pos : 0 < e
  order_not_dvd : ¬ e ∣ 60060
  support_pos : 0 < c
  rank : h * c + 2 ≤ e + h
  rank_odd : Even h → Odd e → h * c + 3 ≤ e + h
  rank_even : Even h → Even e → h * c + 4 ≤ e + h
  pure_rank : 2 ≤ h → (c : ℝ) ≤ pureCap h * e
  density : ∀ l m : ℝ, 0 ≤ l → l ≤ m → m ≤ t → (P m - P l) * e ≤ c * (m - l)
  growth : ∀ k : ℕ, 1 ≤ k → k ≤ h →
    (k : ℝ) * windowMass P Y t ≤ windowMass P Y (k * t) + (k - 1 : ℕ) * (Y / e)

/-- A fixed actual index supplies its projected support and the layer bound. -/
theorem mesh_fixed_density {y T : ℕ → ℕ} {Y t : ℝ} {h e : ℕ} (hP : StandingProfile U S P a)
    (hy : IsActualPeriod U S y Y) (hclass : ∀ᶠ n in U, 60060 ∣ n) (hh : 0 < h) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (hbudget : ∀ᶠ n in U, h * T n + 1 ≤ n + y n)
    (hindex : ∀ᶠ n in U, (projectedStabilizer (S n) (y n) (T n) h).index = e) :
    ∃ c : ℕ, FixedMeshDensity P Y t h e c := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨B, hB⟩ := exists_eventually_eq_of_finite U (fun n =>
    (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e))
  have hQ : ∀ᶠ n in U, T2.PowerQuotient (S n) n (y n) (T n) h e B := by
    filter_upwards [hP.omits, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos),
      hbudget, hindex, hB] with n hnot hyn hpos hbud hind hproj
    have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
    have Q := T2.powerQuotient_at_index hyn hy₀ hnot hh hbud hind
    rwa [hproj] at Q
  have hlabels : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B := by
    filter_upwards [hQ] with n Q
    intro z hz hzt
    rw [← Q.projection]
    exact Finset.mem_image.mpr
      ⟨(z : ZMod (y n)), natCast_mem_rowResidues hz hzt, ZMod.cast_natCast Q.order_dvd z⟩
  obtain ⟨n, Q, hn⟩ := (hQ.and hclass).exists
  have hn₂ : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 60060).trans hn)
  have hD : ¬e ∣ 60060 := fun hd => Q.omits_order (hd.trans hn)
  have htarget : Nat.gcd 60060 e ∣ (n : ZMod e).val := by
    rw [ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hn)
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hH : Tendsto (fun n => (Nat.card (projectedStabilizer (S n) (y n) (T n) h) : ℝ) / n)
      U (𝓝 (Y / e)) := by
    refine (hy.tendsto.div_const (e : ℝ)).congr' ?_
    filter_upwards [hindex, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with i hi hpos
    have hy₀ : 0 < y i := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
    let _ : NeZero (y i) := ⟨hy₀.ne'⟩
    let H := projectedStabilizer (S i) (y i) (T i) h
    change H.index = e at hi
    have hcard : Nat.card H * e = y i := by
      rw [← hi, AddSubgroup.card_mul_index, Nat.card_zmod]
    have hcard' : (Nat.card H : ℝ) * e = y i := by exact_mod_cast hcard
    change (y i : ℝ) / i / e = (Nat.card H : ℝ) / i
    rw [div_right_comm, ← hcard', mul_div_cancel_right₀ _ he']
  refine ⟨B.card, he, hD, Finset.card_pos.mpr ⟨0, Q.zero⟩,
    Q.rank, (fun hev => (Q.even_rank hh hn₂ hev).1), (fun hev => (Q.even_rank hh hn₂ hev).2),
    ?_, (fun l m hl hlm hmt => window_layer hP hT hlabels hl hlm hmt),
    fun _ hk hkh => projected_growth hP.toIsProfile hy hT hk hkh hH⟩
  intro hh₂
  exact card_le_pureCap hh₂ hD Q.zero Q.omits htarget Q.rank
    (fun hev ho => (Q.even_rank hh hn₂ hev).1 (Nat.odd_iff.mpr ho))
    (fun hev heven => (Q.even_rank hh hn₂ hev).2 (Nat.even_iff.mpr heven))

/-- Split the actual budgeted power into the two mesh branches with their physical inequalities. -/
theorem mesh_power_cases {y : ℕ → ℕ} {Y t : ℝ} {h : ℕ} (hP : StandingProfile U S P a)
    (hy : IsActualPeriod U S y Y) (hclass : ∀ᶠ n in U, 60060 ∣ n) (hh : 0 < h) (ht : 0 ≤ t)
    (hbudget : (h : ℝ) * t ≤ 1 + Y) :
    (∃ e c : ℕ, FixedMeshDensity P Y t h e c) ∨
      ((h : ℝ) * windowMass P Y t ≤ Y ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ h → (k : ℝ) * windowMass P Y t ≤ windowMass P Y (k * t)) := by
  obtain ⟨T, hT, hb, hcase⟩ := mesh_growth_or_fixed_index hP hy hh ht hbudget
  rcases hcase with ⟨e, he, hfix⟩ | hlarge
  · obtain ⟨c, hdensity⟩ := mesh_fixed_density hP hy hclass hh he hT hb hfix
    exact Or.inl ⟨e, c, hdensity⟩
  · exact Or.inr hlarge

/-- The mesh can charge at most one eighth of the period for each Kneser loss. -/
theorem mesh_projected_growth_loss {y : ℕ → ℕ} {Y t : ℝ} {k h : ℕ}
    (hP : StandingProfile U S P a) (hy : IsActualPeriod U S y Y)
    (hclass : ∀ᶠ n in U, 60060 ∣ n) (ht : 0 ≤ t) (hbudget : (h : ℝ) * t ≤ 1 + Y)
    (hk : 1 ≤ k) (hkh : k ≤ h) :
    (k : ℝ) * windowMass P Y t ≤ windowMass P Y (k * t) + (k - 1 : ℕ) * (Y / 8) := by
  rcases mesh_power_cases hP hy hclass (by omega) ht hbudget with ⟨e, c, Q⟩ | ⟨-, hgrow⟩
  · have he : 8 ≤ e := by
      by_contra he
      have hlt : e < 8 := Nat.lt_of_not_ge he
      have hpos := Q.order_pos
      interval_cases e <;> exact Q.order_not_dvd (by decide)
    have he' : (8 : ℝ) ≤ e := by exact_mod_cast he
    have hdiv : Y / e ≤ Y / 8 := div_le_div_of_nonneg_left hy.pos.le (by norm_num) he'
    exact (Q.growth k hk hkh).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg (k - 1))) _)
  · exact (hgrow k hk hkh).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hy.pos.le (by norm_num))))

end Erdos361.Row3
