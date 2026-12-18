module

public import Erdos361.Exact.FourthProfileThirteenShallowReceivers
public import Erdos361.UpperBound.Rows.Row25.Shallow
import all Erdos361.UpperBound.Rows.Row25.G22
import all Erdos361.UpperBound.Rows.Row25.Shallow
import Erdos361.UpperBound.Rows.Row19.Deletion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Small minima on the order-thirteen ramp

At a positive scale through one two-hundredth the shallow envelope
has a fixed gap. Deleting a shorter initial segment handles scale
zero. Above one two-hundredth all six paired caps leave strict
slack, including the two bands with exceptional receivers.
-/

@[expose] public section

open Filter Set

namespace Erdos361.Reciprocal

open Row25
open Row19 (quarterBudget)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Compare the integral envelope with the benchmark at equality. -/
private theorem fourth_thirteen_cap (D : FourthThirteenData U S P a s)
    (ha : 1 / 200 ≤ a) (ha' : a ≤ 1 / 40) (hg : G22Guards U S) {θ : ℝ}
    (hgap : max 0 (quarterBudget a - s - a) / 16 + θ * (s - quarterBudget a / 2) +
      7 * a / 32 < bound s)
    (hpair : ∀ t ∈ Icc (quarterBudget a - s) (quarterBudget a / 2),
      windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * θ) : False :=
  hgap.not_ge (D.hm.symm.le.trans (profile_le_envelope D.hP (D.hS.mono fun _ h => h.1)
    ha ha' D.hl D.hr hg hpair))

private theorem fourth_thirteen_band₁ (D : FourthThirteenData U S P a s)
    (ha : 1 / 200 ≤ a) (ha' : a ≤ 203 / 20000) (hguard : G22Guards U S) : False := by
  refine fourth_thirteen_cap (θ := 8 / 27) D (by linarith) (by linarith) hguard ?_ ?_
  · unfold bound quarterBudget
    rw [max_def]
    split <;> linarith [D.hl, D.hr]
  intro t ht
  have hd := D.hS.mono fun _ h => h.1
  have h := windowMass_le_filledBand (c := 8) (d := 27) (E := {8}) (F := {9, 13, 19, 23})
    (p := fun e => 27 * g22Rank e - 8 * e) D.hP hd (by norm_num : (0 : ℝ) < 1 / 200) ha
    (by unfold quarterBudget at ht; linarith [ht.1, D.hr]) ht.2 (by norm_num) (by norm_num)
    (by unfold BandCases; decide +kernel) (by decide)
    (fun e he => by fin_cases he; norm_num [G22Guarded])
    (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard
  push_cast at h
  exact h

private theorem fourth_thirteen_band₂ (D : FourthThirteenData U S P a s)
    (ha : 203 / 20000 ≤ a) (ha' : a ≤ 3 / 250) (hguard : G22Guards U S) : False := by
  refine fourth_thirteen_cap (θ := 117 / 400) D (by linarith) (by linarith) hguard ?_ ?_
  · unfold bound quarterBudget
    rw [max_def]
    split <;> linarith [D.hl, D.hr]
  intro t ht
  have hd := D.hS.mono fun _ h => h.1
  have h := windowMass_le_filledBand (c := 117) (d := 400) (E := {8})
    (F := {9, 13, 17, 19, 23, 27})
    (p := fun e => 400 * g22Rank e - 117 * e) D.hP hd (by norm_num : (0 : ℝ) < 203 / 20000) ha
    (by unfold quarterBudget at ht; linarith [ht.1, D.hr]) ht.2 (by norm_num) (by norm_num)
    (by unfold BandCases; decide +kernel) (by decide)
    (fun e he => by fin_cases he; norm_num [G22Guarded])
    (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard
  push_cast at h
  exact h

private theorem fourth_thirteen_band₃ (D : FourthThirteenData U S P a s)
    (ha : 3 / 250 ≤ a) (ha' : a ≤ 7 / 400) (hguard : G22Guards U S) : False := by
  refine fourth_thirteen_cap (θ := 2 / 7) D (by linarith) (by linarith) hguard ?_ ?_
  · unfold bound quarterBudget
    rw [max_def]
    split <;> linarith [D.hl, D.hr]
  intro t ht
  have hd := D.hS.mono fun _ h => h.1
  have h := windowMass_le_filledBand (c := 2) (d := 7) (E := {8, 19})
    (F := {9, 13, 17, 23, 27, 31})
    (p := fun e => 7 * g22Rank e - 2 * e) D.hP hd (by norm_num : (0 : ℝ) < 3 / 250) ha
    (by unfold quarterBudget at ht; linarith [ht.1, D.hr]) ht.2 (by norm_num) (by norm_num)
    (by unfold BandCases; decide +kernel) (by decide)
    (fun e he => by fin_cases he <;> norm_num [G22Guarded])
    (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard
  push_cast at h
  exact h

private theorem fourth_thirteen_band₄ (D : FourthThirteenData U S P a s)
    (ha : 7 / 400 ≤ a) (ha' : a ≤ 1 / 50) (hguard : G22Guards U S) : False := by
  refine fourth_thirteen_cap (θ := 11 / 39) D (by linarith) (by linarith) hguard ?_ ?_
  · unfold bound quarterBudget
    rw [max_def]
    split <;> linarith [D.hl, D.hr]
  intro t ht
  have hd := D.hS.mono fun _ h => h.1
  have h := windowMass_le_filledBand (c := 11) (d := 39) (E := {8, 19, 23})
    (F := {9, 13, 17, 27, 31})
    (p := fun e => 39 * g22Rank e - 11 * e) D.hP hd (by norm_num : (0 : ℝ) < 7 / 400) ha
    (by unfold quarterBudget at ht; linarith [ht.1, D.hr]) ht.2 (by norm_num) (by norm_num)
    (by unfold BandCases; decide +kernel) (by decide)
    (fun e he => by fin_cases he <;> norm_num [G22Guarded])
    (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard
  push_cast at h
  exact h

private theorem fourth_thirteen_band₅ (D : FourthThirteenData U S P a s)
    (ha : 1 / 50 ≤ a) (ha' : a ≤ 1 / 45) (hguard : G22Guards U S) : False := by
  refine fourth_thirteen_cap (θ := 7 / 25) D (by linarith) (by linarith) hguard ?_ ?_
  · unfold bound quarterBudget
    rw [max_def]
    split <;> linarith [D.hl, D.hr]
  intro t ht
  have h := fourth_thirteen_receiver_band (c := 7) (d := 25) (E := {8, 19, 23})
    (F := {9, 13, 17, 27, 31}) (R := {39}) (p := fun e => 25 * g22Rank e - 7 * e) D
    (by norm_num : (1 : ℝ) / 50 ≤ 1 / 50) ha (by linarith) ht.1 ht.2 (by norm_num)
    (by norm_num) (by unfold BandCases; decide +kernel) (by decide) (by decide)
    (fun e he => by fin_cases he <;> norm_num [G22Guarded])
    (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard
  push_cast at h
  exact h

private theorem fourth_thirteen_band₆ (D : FourthThirteenData U S P a s)
    (ha : 1 / 45 ≤ a) (ha' : a ≤ 1 / 40) (hguard : G22Guards U S) : False := by
  refine fourth_thirteen_cap (θ := 3 / 11) D (by linarith) (by linarith) hguard ?_ ?_
  · unfold bound quarterBudget
    rw [max_def]
    split <;> linarith [D.hl, D.hr]
  intro t ht
  have h := fourth_thirteen_receiver_band (c := 3) (d := 11) (E := {8, 9, 19, 23, 27, 31})
    (F := {13, 17, 18, 25, 29, 43, 47}) (R := {39, 51})
    (p := fun e => 11 * g22Rank e - 3 * e) D
    (by norm_num : (1 : ℝ) / 50 ≤ 1 / 45) ha (by linarith) ht.1 ht.2 (by norm_num)
    (by norm_num) (by unfold BandCases; decide +kernel) (by decide) (by decide)
    (fun e he => by fin_cases he <;> norm_num [G22Guarded])
    (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard
  push_cast at h
  exact h

/-- The guarded tail alternatives exclude equality through scale 1/40. -/
theorem fourth_thirteen_shallow (D : FourthThirteenData U S P a s)
    (ha : a ≤ 1 / 40) (hs : a ≤ 1 / 200 → ShallowGuards U S)
    (hg : 1 / 200 ≤ a → G22Guards U S) : False := by
  rcases le_total a (1 / 200) with h | h
  · have hd := D.hS.mono fun _ h => h.1
    rcases D.ha.eq_or_lt with h₀ | h₀
    · subst a
      obtain ⟨S', P', hP', -, hsub, hmass⟩ := Row19.exists_deletedSubprofile D.hP
        (D.hS.mono fun _ h => h.2) (by norm_num : (0 : ℝ) < 1 / 10 ^ 5)
      have hb := profile_le_shallow hP' hd (by norm_num) (by norm_num) D.hl D.hr
        fun e C he htail => hs h e C he (Row19.labelTail_of_le hsub htail)
      linarith only [hb, hmass s, D.hm]
    · linarith only [profile_le_shallow D.hP hd h₀ h D.hl D.hr (hs h), D.hm]
  have hguard := hg h
  rcases le_total a (203 / 20000) with h₁ | h₁
  · exact fourth_thirteen_band₁ D h h₁ hguard
  rcases le_total a (3 / 250) with h₂ | h₂
  · exact fourth_thirteen_band₂ D h₁ h₂ hguard
  rcases le_total a (7 / 400) with h₃ | h₃
  · exact fourth_thirteen_band₃ D h₂ h₃ hguard
  rcases le_total a (1 / 50) with h₄ | h₄
  · exact fourth_thirteen_band₄ D h₃ h₄ hguard
  rcases le_total a (1 / 45) with h₅ | h₅
  · exact fourth_thirteen_band₅ D h₄ h₅ hguard
  · exact fourth_thirteen_band₆ D h₅ ha hguard

end Erdos361.Reciprocal
