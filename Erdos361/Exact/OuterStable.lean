module

public import Erdos361.Exact.OuterStableData
import Erdos361.Exact.OuterStableRates
import Erdos361.Exact.OuterStableMass
import Erdos361.Exact.OuterStableHoles
import Erdos361.Exact.CoreProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Stability on an open outer band with moving integer cutoffs -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

open Shared

/-- For every positive tolerance and every sequence of cutoffs with the
specified limit, competitive avoiding sets miss at most that fraction
of the required sites of one row or of the odd progression at a join. -/
theorem outer_moving {k : ℕ} {s : ℝ} (hk : 6 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s)
    (hu : s < 1 / (k : ℝ)) (hc : OuterClassification k s) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, OuterTarget k n → ∀ A ⊆ Icc 1 (N n), Avoids A n →
      OuterCompetitive k s (N n) n A.card → OuterClose k s (N n) n A ε := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | OuterTarget k n ∧ ∃ A ⊆ Icc 1 (N n), Avoids A n ∧
    OuterCompetitive k s (N n) n A.card ∧ ¬ OuterClose k s (N n) n A ε}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    push Not at h
    exact h
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hU (eventually_gt_atTop 0)
  have hlim := hN.mono_left hU
  have hs₁ : s < 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact hu.trans_le (by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hk')
  have hgood : ∀ᶠ n in U, N n ≤ n ∧ A n ⊆ Icc 1 (N n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds hs₁)] with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  obtain ⟨m, -, -, hm⟩ := boundedTendsto U (fun n => ((A n).card : ℝ) / n) 0 1 (by
    filter_upwards [hgood, hpos] with n hg hn
    have hsize := card_le_card hg.2.1
    rw [Nat.card_Icc] at hsize
    exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hn)).mpr
      (by exact_mod_cast (show (A n).card ≤ n by have := hg.1; omega))⟩)
  have hr := outer_stable_rates (x := fun n => (A n).card) hk hl hu hU hlim hm
    (hG.mono fun n h => ⟨h.1, hs n h⟩)
  have hm₀ : 0 < m :=
    (show 0 < bandBaseline k by unfold bandBaseline; positivity).trans_le
      ((le_max_left _ _).trans hr.hm)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim hm₀ hm (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨D, hshape, he⟩ := outer_stable_mass hk hl hu hc hP (hG.mono fun _ h => h.1) hx ha hr hlo
  rw [he] at hm
  have H : OuterStableData U S P a s k N A B := ⟨D, hlim, hm, hG.mono hA, hB, hloss⟩
  obtain ⟨n, hg, hclose⟩ := (hG.and (outer_stable_holes H hshape hε)).exists
  exact hbad n hg hclose

end Erdos361.Reciprocal
