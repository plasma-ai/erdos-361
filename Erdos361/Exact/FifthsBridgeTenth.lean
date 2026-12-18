module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The exceptional scale one tenth -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The full interval meets every class in a bounded quotient. -/
private theorem fifths_bridge_triple (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha : 0 < a)
    {b c : ℝ} (hb : 0 ≤ b) (hbc : b < c) (hfull : P c - P b = c - b)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : c + u + v ≤ 1 + a) :
    windowMass P a c + windowMass P a u + windowMass P a v ≤ a := by
  classical
  by_contra! hex
  have hx := leastPositive_actualPeriod hP ha
  let t : Fin 3 → ℝ := ![c, u, v]
  obtain ⟨T, -, hlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 t
    hP.toIsProfile hx (tendsto_natCast_div_self hP.le_atTop) (by linarith)
    (fun i => by fin_cases i <;> simp [t] <;> linarith)
    (by simpa [Fin.sum_univ_three, t] using hbud)
  obtain ⟨e, β, Γ, he, -, hev, hz, hmiss, -⟩ :=
    surplusWord hP hd hx (by decide : 2 ≤ 3) hlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by simpa [Fin.sum_univ_three, t] using hex)
  have : NeZero e := ⟨by omega⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  let r := (b + c) / 2
  have hr : b < r := by unfold r; linarith
  have hr' : r < c := by unfold r; linarith
  obtain ⟨z, ζ, hzS, hzlim, -, hζ⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop hb)
    (tendsto_floor_mul_div hP.le_atTop (hb.trans hr.le)) hr (fun _ => β)
    (by linarith [profile_sub_le hP.toIsProfile hr'.le, div_pos (sub_pos.mpr hr) he'])
  have hβ : β ∈ Γ 0 := by
    have hlt : ζ < t 0 := hζ.trans_lt hr'
    obtain ⟨n, hn, ⟨hmem, hcast⟩, hle⟩ :=
      (hev.and (hzS.and (hzlim.eventually_lt (hlim 0) hlt))).exists
    have hle' : z n ≤ T 0 n := by
      by_contra! h
      exact hle.not_ge (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr h.le) (Nat.cast_nonneg n))
    rw [← hn.2.2 0, ← hcast, ← ZMod.cast_natCast hn.1]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hmem hle')
  apply hmiss
  refine (OpenMathAgents.mem_sumFinset_iff Γ β).mpr ⟨![β, 0, 0], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hβ
    · exact hz 1
    · exact hz 2
  · simp [Fin.sum_univ_three]



set_option maxHeartbeats 3000000 in
theorem fifths_bridge_tenth (hP : StandingProfile U S P (1 / 10))
    (hd : ∀ᶠ n : ℕ in U, 420 ∣ n) (hm : P (59 / 140) = 1 / 10)
    (hcap : WindowPairCap P (1 / 10)) : False := by
  have ha : (0 : ℝ) < 1 / 10 := by norm_num
  have hx := leastPositive_actualPeriod hP ha
  have ht := windowBound hP ha.le hcap (3 / 8) 3
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at ht
  have hz := (windowMassBounds U S P _ _ hP.toIsProfile hx).1
  have hfill := profile_sub_le hP.toIsProfile (show (3 / 8 : ℝ) ≤ 53 / 140 by norm_num)
  have hs := reflectedShell_minimum hP ha 2 (t := 53 / 140) (s := 59 / 140)
    (by norm_num) (by norm_num)
  norm_num [max_def] at hs
  have hfull : P (53 / 140) - P (3 / 8) = 53 / 140 - 3 / 8 := by linarith
  have htr := fifths_bridge_triple hP hd ha (by norm_num) (by norm_num) hfull
  have r0 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (1 / 35) (by norm_num)
  have r1 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (1 / 14) (by norm_num)
  have r2 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (11 / 140) (by norm_num)
  have r3 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (13 / 140) (by norm_num)
  have r4 := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (1 / 10) (by norm_num)
  have r5 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 3 / 28) (top := 4 / 35) (by norm_num) (by norm_num)
  have r6 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 4 / 35) (top := 17 / 140) (by norm_num) (by norm_num)
  have r7 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 6 / 35) (top := 5 / 28) (by norm_num) (by norm_num)
  have r8 := profile_monotone hP.toIsProfile (show (13 / 70 : ℝ) ≤ 27 / 140 by norm_num)
  have r9 := hcap (39 / 140) (19 / 70) (by norm_num) (by norm_num) (by norm_num)
  have r10 := hcap (2 / 7) (37 / 140) (by norm_num) (by norm_num) (by norm_num)
  have r11 := hcap (43 / 140) (17 / 70) (by norm_num) (by norm_num) (by norm_num)
  have r12 := hcap (9 / 28) (8 / 35) (by norm_num) (by norm_num) (by norm_num)
  have r13 := profile_monotone hP.toIsProfile (show (9 / 28 : ℝ) ≤ 23 / 70 by norm_num)
  have r14 := hcap (23 / 70) (31 / 140) (by norm_num) (by norm_num) (by norm_num)
  have r15 := hcap (5 / 14) (27 / 140) (by norm_num) (by norm_num) (by norm_num)
  have r16 := hcap (13 / 35) (5 / 28) (by norm_num) (by norm_num) (by norm_num)
  have r17 := profile_sub_le hP.toIsProfile (show (13 / 35 : ℝ) ≤ 53 / 140 by norm_num)
  have r18 := hcap (53 / 140) (6 / 35) (by norm_num) (by norm_num) (by norm_num)
  have r19 := hcap (59 / 140) (9 / 70) (by norm_num) (by norm_num) (by norm_num)
  have r20 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 9 / 70) (top := 1 / 7) (by norm_num) (by norm_num)
  have r21 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 9 / 70) (top := 5 / 28) (by norm_num) (by norm_num)
  have r22 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 11 / 70) (top := 5 / 28) (by norm_num) (by norm_num)
  have r23 := hz (show (17 / 70 : ℝ) ≤ 9 / 35 by norm_num)
  have r24 := hz (show (17 / 70 : ℝ) ≤ 37 / 140 by norm_num)
  have r25 := hz (show (39 / 140 : ℝ) ≤ 3 / 10 by norm_num)
  have r26 := profile_monotone hP.toIsProfile (show (39 / 140 : ℝ) ≤ 3 / 10 by norm_num)
  have r27 := hz (show (39 / 140 : ℝ) ≤ 43 / 140 by norm_num)
  have r28 := hz (show (39 / 140 : ℝ) ≤ 11 / 35 by norm_num)
  have r29 := profile_monotone hP.toIsProfile (show (2 / 7 : ℝ) ≤ 3 / 10 by norm_num)
  have r30 := hz (show (9 / 28 : ℝ) ≤ 12 / 35 by norm_num)
  have r31 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 1 / 10) (top := 3 / 28) (by norm_num) (by norm_num)
  have r32 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 1 / 10) (top := 17 / 140) (by norm_num) (by norm_num)
  have r33 := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 3) 0
    (bot := 1 / 10) (top := 4 / 35) (by norm_num) (by norm_num)
  have r34 := htr (59 / 140) (3 / 10) (by norm_num) (by norm_num) (by norm_num)
  norm_num [windowMass] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
  norm_num [windowMass] at r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23
  norm_num [windowMass] at r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34
  linarith

end Erdos361.Reciprocal
