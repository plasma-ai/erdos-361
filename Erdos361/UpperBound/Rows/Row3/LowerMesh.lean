module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row3Lower.Data
import Erdos361.Certificates.Row3Lower.Sound
import Erdos361.UpperBound.Rows.Row3.Mesh
import Erdos361.UpperBound.Rows.Row3.PurePower
import Erdos361.UpperBound.Rows.Row3.StepDoubled
import Erdos361.UpperBound.Rows.Row3.TripledWindow
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row 3: the descending mesh of range B

At each cell of `[11/500, 1/25]`, the doubled and tripled bounds control pairs
of windows. The pure-power bound controls individual windows and gives the
two alternatives at a branch. The checked weighted rows bound the total mass
of the descending bins.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row3

open Shared
open Certificates.Row3Lower

private noncomputable def cutoff (L : Cell) (a : ℝ) (i : ℕ) : ℝ :=
  (cut : ℝ) - (offset L i : ℝ) * a

private theorem offset_cast (L : Cell) (i : ℕ) : (offset L i : ℝ) = (i : ℝ) / L.mesh := by
  simp only [offset, Rat.cast_div, Rat.cast_natCast]

private theorem top_cast (L : Cell) (a : ℚ) (i : ℕ) : (top L a i : ℝ) = cutoff L a i := by
  simp only [top, cutoff, Rat.cast_sub, Rat.cast_mul]

private theorem remaining_cast (L : Cell) (a : ℚ) (i : ℕ) :
    (remaining L a i : ℝ) = cutoff L a i - a := by
  simp only [remaining, Rat.cast_sub, top_cast]

private theorem cutoff_anti (L : Cell) (i : ℕ) : Antitone (fun a : ℝ => cutoff L a i) := by
  intro a b hab
  simp only [cutoff, offset_cast]
  linarith only [mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ (i : ℝ) / L.mesh)]

private theorem cutoff_index_anti (L : Cell) {a : ℝ} (ha : 0 ≤ a) :
    Antitone (cutoff L a) := by
  intro i j hij
  simp only [cutoff, offset_cast]
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith only [mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg L.mesh)) ha]

private theorem cutoff_step (L : Cell) (a : ℝ) (hm : L.mesh ≠ 0) (i p : ℕ) :
    cutoff L a (i + p * L.mesh) = cutoff L a i - p * a := by
  have hm' : (L.mesh : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [cutoff, offset_cast, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

private theorem density_eq (h : ℕ) : (density h : ℝ) = (pureCap h : ℝ) := by
  rcases lt_or_ge h 11 with hh | hh
  · interval_cases h <;>
      norm_num [density, Certificates.Row3Grid.pureCap, pureCap, Certificates.NQ.val, Certificates.NQ.den]
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 11 := ⟨h - 11, by omega⟩
    rw [show density (k + 11) = (⟨1, 7⟩ : Certificates.NQ).val from rfl,
      show pureCap (k + 11) = 1 / 8 from rfl]
    norm_num [Certificates.NQ.val, Certificates.NQ.den]

private theorem reciprocal_le_density {h : ℕ} (hh : 3 ≤ h) :
    (1 : ℝ) / h ≤ (density h : ℝ) := by
  rw [density_eq]
  rcases lt_or_ge h 11 with hsmall | hlarge
  · interval_cases h <;> norm_num [pureCap]
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 11 := ⟨h - 11, by omega⟩
    rw [show pureCap (k + 11) = 1 / 8 from rfl]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem density_nonneg {h : ℕ} (hh : 3 ≤ h) : 0 ≤ (density h : ℝ) :=
  (by positivity : (0 : ℝ) ≤ 1 / h).trans (reciprocal_le_density hh)

/-- The two types of row available once a projected power has been split. -/
private def ChoiceHolds (L : Cell) (P : ℝ → ℝ) (a : ℝ) (choice : Power × Bool) : Prop :=
  let w := choice.1
  if choice.2 then
    ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ cutoff L a w.index →
      P u - P l ≤ (density w.arity : ℝ) * (u - l)
  else
    windowMass P (w.period * a) (cutoff L a w.index) ≤ (w.period : ℝ) * a / w.arity

/-- Interpret every row of a checked tree in the standing profile. -/
private theorem lower_cell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (hex : 3 / 55 < P (67 / 220)) {L : Cell} {T : Tree}
    (hcell : cellOK L = true) (hcheck : treeOK L [] T = true)
    (hlo : (L.lo : ℝ) ≤ a) (hhi : a ≤ (L.hi : ℝ)) : P (67 / 220) ≤ 3 / 55 := by
  have h60060 := hclass.mono fun _ h => h.1
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hcell
  obtain ⟨⟨⟨⟨⟨⟨hmin, -⟩, hmax⟩, hmesh⟩, hsize⟩, hend⟩, hactive⟩ := hcell
  have hminimum : (11 / 500 : ℝ) ≤ a := by
    have h : ((11 / 500 : ℚ) : ℝ) ≤ (L.lo : ℝ) := Rat.cast_le.mpr hmin
    push_cast at h
    exact h.trans hlo
  have hmaximum : a ≤ (1 / 25 : ℝ) := by
    have h : (L.hi : ℝ) ≤ ((1 / 25 : ℚ) : ℝ) := Rat.cast_le.mpr hmax
    push_cast at h
    exact hhi.trans h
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
      · have hp₀ : 0 < p := by omega
        have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
        have hpa : (11 / 500 : ℝ) ≤ p * a := hminimum.trans (le_mul_of_one_le_left ha.le hp₁)
        have hd := step_doubled_pair hP hminimum (mesh_period hP ha hp₀) hpa h60060 hex
          (hτ_nonneg hi) (hτ_nonneg hj) (by simpa only [Nat.cast_ofNat] using hbudget)
        change _ ≤ (((p : ℚ) / 2 : ℚ) : ℝ) * a
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, div_mul_eq_mul_div]
        exact hd
      · have ht := tripled_window hP hclass ha (by linarith) hex (hτ_nonneg hi) (hτ_nonneg hj)
          (hτ_cut i) (hτ_cut j) (by simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul] using hbudget)
        norm_num
        exact ht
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
  have htree : ∀ T choices, treeOK L choices T = true →
      (∀ c ∈ choices, ChoiceHolds L P a c) → G 0 ≤ (goal : ℝ) := by
    intro T
    induction T with
    | leaf den rows =>
      intro choices hT hc
      exact leaf_sound hT hlo hhi hG_end (fun i _ => hmass_nonneg i)
        (fun r _ hr => hrow choices hc r.1 hr)
    | split w low high ihlow ihhigh =>
      intro choices hT hc
      simp only [treeOK, Bool.and_eq_true] at hT
      obtain ⟨hi, hp, hh, hb⟩ := hpower hT.1.1
      have hd := pure_power_width_dichotomy hP (mesh_period hP ha hp) h60060 (by omega)
        (hτ_nonneg hi) hb
      rcases hd with hd | hd
      · refine ihlow _ hT.1.2 fun c hc' => ?_
        rcases List.mem_cons.mp hc' with rfl | hc'
        · simpa only [ChoiceHolds, Prod.fst, Prod.snd, Bool.false_eq_true, ite_false] using hd
        · exact hc c hc'
      · refine ihhigh _ hT.2 fun c hc' => ?_
        rcases List.mem_cons.mp hc' with rfl | hc'
        · simpa [ChoiceHolds, density_eq] using hd
        · exact hc c hc'
  have h := htree T [] hcheck (by simp)
  norm_num [G, τ, cutoff, offset, cut, goal] at h
  exact h

private theorem chain_cover {high : ℚ} (cells : List Cell) (prev : ℚ)
    (h : chainOK high prev cells = true) {a : ℝ} (hlo : (prev : ℝ) ≤ a)
    (hhi : a ≤ (high : ℝ)) (hne : cells ≠ []) :
    ∃ L ∈ cells, (L.lo : ℝ) ≤ a ∧ a ≤ (L.hi : ℝ) := by
  induction cells generalizing prev with
  | nil => exact (hne rfl).elim
  | cons L rest ih =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases ha : a ≤ (L.hi : ℝ)
    · exact ⟨L, List.mem_cons_self, (Rat.cast_le.mpr h.1.1).trans hlo, ha⟩
    · have hn : rest ≠ [] := by
        intro hz
        subst rest
        have hend : high ≤ L.hi := of_decide_eq_true h.2
        exact ha (hhi.trans (Rat.cast_le.mpr hend))
      obtain ⟨K, hK, hk⟩ := ih L.hi h.2 (le_of_not_ge ha) hn
      exact ⟨K, List.mem_cons_of_mem _ hK, hk⟩

/-- The lower certificate supplies the closed range B of middle row 3. -/
theorem lowerMesh : ScaledPrefixBound 60060 (67 / 220) (3 / 55) (11 / 500) (1 / 25) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hclass _ hlo hhi hex
  obtain ⟨L, hL, h₁, h₂⟩ := chain_cover _ _ records_chain
    (by push_cast; exact hlo) (by push_cast; exact hhi) (by simp [records])
  obtain ⟨⟨L', T⟩, hmem, heq⟩ := List.mem_map.mp hL
  change L' = L at heq
  subst L'
  have h := List.all_eq_true.mp records_ok (L, T) hmem
  simp only [Bool.and_eq_true] at h
  exact hex.not_ge (lower_cell hP hclass hex h.1 h.2 h₁ h₂)

end Erdos361.Row3
