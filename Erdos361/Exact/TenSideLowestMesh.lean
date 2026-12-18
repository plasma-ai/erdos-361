module

public import Erdos361.Exact.TenSideLowestData
import Erdos361.Exact.TenSideLowestMeshChecks
import all Erdos361.UpperBound.Rows.Row3.LowerMesh
import Erdos361.UpperBound.Rows.Row3.Mesh
import Erdos361.UpperBound.Rows.Row3.PurePower
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lower mesh at the end of the order-ten plateau

The doubled and tripled inequalities apply at equality. The other
rows use only the profile and pure powers. Strict endpoint costs
exclude equality on each branch of each cell.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal.TenSideLowest

open Shared Row3 Certificates.Row3Lower

/-- Interpret the power splits and descending bins of a lower cell. -/
private theorem lower_cell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (hd : Doubled P a) (ht : Tripled P a) {L : Cell} {T : Tree}
    (hcell : cellOK L = true) (hcheck : treeOK L [] T = true)
    (hs : strictTree L T = true) (hlo : (L.lo : ℝ) ≤ a) (hhi : a ≤ (L.hi : ℝ)) :
    P (67 / 220) < 3 / 55 := by
  have h60060 := hclass.mono fun _ h => h.1
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hcell
  obtain ⟨⟨⟨⟨⟨⟨hmin, -⟩, -⟩, hmesh⟩, hsize⟩, hend⟩, hactive⟩ := hcell
  have hminimum : (11 / 500 : ℝ) ≤ a := by
    have h : ((11 / 500 : ℚ) : ℝ) ≤ (L.lo : ℝ) := Rat.cast_le.mpr hmin
    push_cast at h
    exact h.trans hlo
  have ha : 0 < a := by linarith
  have hm : (0 : ℝ) < L.mesh := Nat.cast_pos.mpr hmesh
  let τ := cutoff L a
  let G (i : ℕ) := P (τ i)
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hτanti : Antitone τ := cutoff_index_anti L ha.le
  have hτ_end : τ L.size ≤ a := by
    have h : (top L L.lo L.size : ℝ) ≤ (L.lo : ℝ) := Rat.cast_le.mpr hend
    rw [top_cast] at h
    exact ((cutoff_anti L L.size hlo).trans h).trans hlo
  have hτ_nonneg {i : ℕ} (hi : i < L.size) : 0 ≤ τ i := by
    have h : (0 : ℝ) ≤ (top L L.hi (L.size - 1) : ℝ) := by exact_mod_cast hactive
    rw [top_cast] at h
    exact (h.trans (cutoff_anti L (L.size - 1) hhi)).trans (hτanti (by omega))
  have hτ_cut (i : ℕ) : τ i ≤ 67 / 220 := by
    have hc : τ 0 = 67 / 220 := by norm_num [τ, cutoff, offset, cut]
    rw [← hc]
    exact hτanti (Nat.zero_le i)
  have hG_end : G L.size = 0 := hzero _ hτ_end
  have hmass_nonneg (i : ℕ) : 0 ≤ binMass G i :=
    sub_nonneg.mpr (profile_monotone hP.toIsProfile (hτanti (Nat.le_succ i)))
  have hτ_step (i p : ℕ) : τ (i + p * L.mesh) = τ i - p * a :=
    cutoff_step L a (Nat.ne_of_gt hmesh) i p
  have hτ_width (i : ℕ) : τ i - τ (i + 1) = a / L.mesh := by
    simp only [τ, cutoff, offset_cast, Nat.cast_add, Nat.cast_one, add_div]
    ring
  have hwin (i p : ℕ) :
      windowValue L G i p = windowMass P (p * a) (τ i) := by
    unfold windowValue windowMass
    change P (τ i) - P (τ (min L.size (i + p * L.mesh))) = P (τ i) - P (τ i - p * a)
    rcases le_total (i + p * L.mesh) L.size with h | h
    · rw [min_eq_right h, hτ_step]
    · rw [min_eq_left h, hzero _ hτ_end, ← hτ_step, hzero _ ((hτanti h).trans hτ_end)]
  have hsite (i : ℕ) : binMass G i ≤ max 0 (τ i - a) := by
    change P (τ i) - P (τ (i + 1)) ≤ max 0 (τ i - a)
    rcases le_total (τ i) a with h | h
    · rw [hzero _ h, hzero _ ((hτanti (Nat.le_succ i)).trans h), sub_self]
      exact le_max_left _ _
    · have hs := profile_sub_le hP.toIsProfile h
      rw [hzero _ le_rfl, sub_zero] at hs
      linarith only [hs, profile_nonneg hP.toIsProfile (τ (i + 1)), le_max_right 0 (τ i - a)]
  have hphysical_width (i : ℕ) : τ i - a ≤ (remaining L L.lo i : ℝ) := by
    rw [remaining_cast]
    linarith only [cutoff_anti L i hlo, hlo]
  have hpower {w : Power} (hw : powerOK L w = true) :
      w.index < L.size ∧ 0 < w.period ∧ 3 ≤ w.arity ∧ (w.arity : ℝ) * τ w.index ≤ 1 + w.period * a := by
    simp only [powerOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hi, hp⟩, hh⟩, hb⟩ := hw
    have hb' := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast [top_cast] at hb'
    have ht := mul_le_mul_of_nonneg_left (cutoff_anti L w.index hlo) (Nat.cast_nonneg (α := ℝ) w.arity)
    have hs := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) w.period)
    exact ⟨hi, hp, hh, by linarith only [hb', ht, hs]⟩
  have hpure {w : Power} (hw : powerOK L w = true) :
      windowValue L G w.index w.period ≤
        max ((w.period : ℝ) * a / w.arity)
          ((density w.arity : ℝ) * min (w.period * a) (max 0 (τ w.index - a))) := by
    obtain ⟨-, hp, hh, hb⟩ := hpower hw
    rw [hwin]
    rcases le_total a (τ w.index) with ht | ht
    · have h := pure_power_cap hP (mesh_period hP ha hp) h60060 (by omega) ht hb
      rw [density_eq, max_eq_right (sub_nonneg.mpr ht)]
      exact h
    · rw [windowMass, hzero _ ht, hzero _ (by linarith [mul_nonneg (Nat.cast_nonneg w.period) ha.le]),
        sub_zero]
      exact (by positivity : 0 ≤ (w.period : ℝ) * a / w.arity).trans (le_max_left _ _)
  have hfinite {w : Power} (hchoice : ChoiceHolds L P a (w, true)) {j : ℕ}
      (hj : w.index ≤ j) (hh : 3 ≤ w.arity) :
      binMass G j ≤ (density w.arity : ℝ) * (a / L.mesh) ∧
      binMass G j ≤ (density w.arity : ℝ) * max 0 (remaining L L.lo j : ℝ) := by
    simp only [ChoiceHolds] at hchoice
    have hρ := density_nonneg hh
    rcases le_total (τ j) a with h | h
    · have hz : binMass G j = 0 := by
        change P (τ j) - P (τ (j + 1)) = 0
        rw [hzero _ h, hzero _ ((hτanti (Nat.le_succ j)).trans h), sub_zero]
      rw [hz]
      exact ⟨mul_nonneg hρ (by positivity), mul_nonneg hρ (le_max_left _ _)⟩
    · let l := max a (τ (j + 1))
      have hl : l ≤ τ j := max_le h (hτanti (Nat.le_succ j))
      have hGl : P l = P (τ (j + 1)) := by
        rcases le_total a (τ (j + 1)) with hs | hs
        · rw [show l = τ (j + 1) from max_eq_right hs]
        · rw [show l = a from max_eq_left hs, hzero _ hs, hzero _ le_rfl]
      have hd := hchoice l (τ j) (ha.le.trans (le_max_left _ _)) hl (hτanti hj)
      rw [hGl] at hd
      refine ⟨hd.trans (mul_le_mul_of_nonneg_left ?_ hρ), hd.trans (mul_le_mul_of_nonneg_left ?_ hρ)⟩
      · rw [← hτ_width j]
        linarith only [le_max_right a (τ (j + 1))]
      · linarith only [le_max_left a (τ (j + 1)), hphysical_width j,
          le_max_right 0 (remaining L L.lo j : ℝ)]
  have hrow (choices : List (Power × Bool)) (hc : ∀ b ∈ choices, ChoiceHolds L P a b)
      (r : Row) (hr : rowOK L choices r = true) : rowValue L G r ≤ realBound L r a := by
    cases r with
    | width i =>
      unfold rowValue realBound constant slope
      have hs := profile_sub_le hP.toIsProfile (hτanti (Nat.le_succ i))
      rw [hτ_width] at hs
      exact hs.trans_eq (by push_cast; ring)
    | short i =>
      simp only [rowValue, realBound, constant, slope]
      split_ifs with hf
      · have h : (0 : ℝ) ≤ (remaining L L.hi i : ℝ) := by exact_mod_cast hf
        rw [remaining_cast] at h
        have hw : 0 ≤ τ i - a := by linarith only [h, cutoff_anti L i hhi, hhi]
        have hs := hsite i
        rw [max_eq_right hw] at hs
        exact hs.trans_eq (by push_cast; unfold τ cutoff; ring)
      · push_cast
        simpa only [zero_mul, add_zero] using
          (hsite i).trans (max_le_max le_rfl (hphysical_width i))
    | translate i =>
      simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
      have hshift (j : ℕ) (hj : L.mesh ≤ j) : τ j = τ (j - L.mesh) - a := by
        simpa only [Nat.cast_one, one_mul, Nat.sub_add_cancel hj] using hτ_step (j - L.mesh) 1
      have hZ := (windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)).1
        (hτanti (Nat.le_succ (i - L.mesh)))
      simp only [windowMass] at hZ
      have hnext : (i - L.mesh).succ = i + 1 - L.mesh := by omega
      rw [hnext, ← hshift i hr.1, ← hshift (i + 1) (by omega)] at hZ
      simp only [rowValue, binMass, G, realBound, constant, slope, Rat.cast_zero, zero_mul, add_zero]
      rw [show i - L.mesh + 1 = i + 1 - L.mesh from hnext]
      linarith only [hZ]
    | pair q p i j =>
      simp only [rowOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨hi, hj⟩, hpq⟩, hb⟩ := hr
      have hb' := (Rat.cast_le (K := ℝ)).mpr hb
      push_cast [top_cast] at hb'
      have hbudget : (q : ℝ) * (τ i + τ j) ≤ 1 + (p : ℝ) * a := by
        have ht := mul_le_mul_of_nonneg_left (add_le_add (cutoff_anti L i hlo) (cutoff_anti L j hlo))
          (Nat.cast_nonneg (α := ℝ) q)
        have hs := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) p)
        linarith only [hb', ht, hs]
      simp only [rowValue, hwin, realBound, constant, slope, Rat.cast_zero, zero_add]
      rcases hpq with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩
      · have h := hd hp (hτ_nonneg hi) (hτ_nonneg hj) (hτ_cut i) (hτ_cut j)
          (by simpa only [Nat.cast_ofNat] using hbudget)
        change _ ≤ (((p : ℚ) / 2 : ℚ) : ℝ) * a
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, div_mul_eq_mul_div]
        exact h
      · have h := ht (hτ_nonneg hi) (hτ_nonneg hj) (hτ_cut i) (hτ_cut j)
          (by simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul] using hbudget)
        norm_num
        exact h
    | pure w =>
      have hh := (hpower hr).2.2.1
      have h₁ : (w.period : ℝ) * a / w.arity ≤ (w.period : ℝ) * (density w.arity : ℝ) * a := by
        calc
          _ = ((w.period : ℝ) * a) * (1 / w.arity) := by ring
          _ ≤ ((w.period : ℝ) * a) * (density w.arity : ℝ) :=
            mul_le_mul_of_nonneg_left (reciprocal_le_density hh) (by positivity)
          _ = _ := by ring
      have h₂ : (density w.arity : ℝ) * min (w.period * a) (max 0 (τ w.index - a)) ≤
          (w.period : ℝ) * (density w.arity : ℝ) * a := by
        calc
          _ ≤ (density w.arity : ℝ) * (w.period * a) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (density_nonneg hh)
          _ = _ := by ring
      simpa only [rowValue, realBound, constant, slope, Rat.cast_zero, zero_add, Rat.cast_mul,
        Rat.cast_natCast] using (hpure hr).trans (max_le h₁ h₂)
    | physical w =>
      have hh := (hpower hr).2.2.1
      simp only [rowValue, realBound, constant, slope, Rat.cast_max, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_div, Rat.cast_zero, zero_mul, add_zero]
      refine (hpure hr).trans (max_le_max ?_ ?_)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg w.period))
          (Nat.cast_nonneg w.arity)
      · exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
          (max_le_max le_rfl (hphysical_width w.index))) (density_nonneg hh)
    | infinite w =>
      simp only [rowOK, Bool.and_eq_true, hasPower, decide_eq_true_eq] at hr
      have h := hc (w, false) hr.2
      simp only [ChoiceHolds, Bool.false_eq_true, ite_false] at h
      simp only [rowValue, hwin, realBound, constant, slope, Rat.cast_zero, Rat.cast_div, Rat.cast_natCast,
        zero_add]
      convert h using 1
      ring
    | finite w j =>
      simp only [rowOK, Bool.and_eq_true, hasPower, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq] at hr
      have h := (hfinite (hc (w, true) hr.1.1.2) hr.1.2 (hpower hr.1.1.1).2.2.1).1
      simp only [rowValue, realBound, constant, slope, Rat.cast_zero, Rat.cast_div, Rat.cast_natCast,
        zero_add]
      convert h using 1
      ring
    | finiteShort w j =>
      simp only [rowOK, Bool.and_eq_true, hasPower, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq] at hr
      have h := (hfinite (hc (w, true) hr.1.1.2) hr.1.2 (hpower hr.1.1.1).2.2.1).2
      simpa only [rowValue, realBound, constant, slope, Rat.cast_zero, Rat.cast_mul, Rat.cast_max,
        zero_mul, add_zero] using h
  have htree : ∀ T choices, treeOK L choices T = true → strictTree L T = true →
      (∀ c ∈ choices, ChoiceHolds L P a c) → G 0 < (goal : ℝ) := by
    intro T
    induction T with
    | leaf den rows =>
      intro choices hT hs hc
      exact strict_leaf hT hs hlo hhi hG_end (fun i _ => hmass_nonneg i)
        (fun r _ hr => hrow choices hc r.1 hr)
    | split w low high ihlow ihhigh =>
      intro choices hT hs hc
      simp only [treeOK, strictTree, Bool.and_eq_true] at hT hs
      obtain ⟨hi, hp, hh, hb⟩ := hpower hT.1.1
      have hd := pure_power_width_dichotomy hP (mesh_period hP ha hp) h60060 (by omega)
        (hτ_nonneg hi) hb
      rcases hd with hd | hd
      · refine ihlow _ hT.1.2 hs.1 fun c hc' => ?_
        rcases List.mem_cons.mp hc' with rfl | hc'
        · simpa only [ChoiceHolds, Prod.fst, Prod.snd, Bool.false_eq_true, ite_false] using hd
        · exact hc c hc'
      · refine ihhigh _ hT.2 hs.2 fun c hc' => ?_
        rcases List.mem_cons.mp hc' with rfl | hc'
        · simpa [ChoiceHolds, density_eq] using hd
        · exact hc c hc'
  have h := htree T [] hcheck hs (by simp)
  norm_num [G, τ, cutoff, offset, cut, goal] at h
  exact h

/-- The lower mesh excludes minima from 11/500 through 1/25. -/
theorem lower_mesh {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 11 / 500 ≤ a) (hb : a ≤ 1 / 25) (hm : P (67 / 220) = 3 / 55)
    (hd : Doubled P a) (ht : Tripled P a) : False := by
  obtain ⟨L, hL, h₁, h₂⟩ := chain_cover _ _ records_chain
    (by push_cast; exact ha) (by push_cast; exact hb) (by simp [records])
  obtain ⟨⟨L', T⟩, hmem, heq⟩ := List.mem_map.mp hL
  change L' = L at heq
  subst L'
  have h := List.all_eq_true.mp records_ok (L, T) hmem
  simp only [Bool.and_eq_true] at h
  have hs := List.all_eq_true.mp strict_records (L, T) hmem
  exact (lower_cell hP hclass hd ht h.1 h.2 hs h₁ h₂).ne hm

end Erdos361.Reciprocal.TenSideLowest
