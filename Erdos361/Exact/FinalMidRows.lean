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

/-! # Windows with a full interval at the second switch -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The full interval meets every class in a bounded quotient. -/
theorem final_mid_triple (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 0 < a)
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
  have h420 := hd.mono fun _ h => (by decide : 420 ∣ 4620).trans h
  obtain ⟨e, β, Γ, he, -, hev, hz, hmiss, -⟩ :=
    surplusWord hP h420 hx (by decide : 2 ≤ 3) hlim hbudget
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


end Erdos361.Reciprocal
