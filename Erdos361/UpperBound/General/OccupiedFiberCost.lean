module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Window
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Least costs of half-full fibers -/

@[expose] public section

open Filter Topology

namespace Erdos361

/-- A half-full fiber has a member at most `T - y / 2 + e / 2`. -/
theorem exists_mem_windowFiber_of_halfFull {S : AddSubmonoid ℕ} {y e T : ℕ} {c : ZMod e}
    (he : 0 < e) (hey : e ∣ y) (hcard : y / e < 2 * (windowFiber S y e T c).card) :
    ∃ z ∈ windowFiber S y e T c, 2 * z + y ≤ 2 * T + e := by
  classical
  let F := windowFiber S y e T c
  have hFc : 0 < F.card := Nat.pos_of_ne_zero fun hzero => by
    change y / e < 2 * F.card at hcard
    rw [hzero, Nat.mul_zero] at hcard
    exact Nat.not_lt_zero _ hcard
  have hF : F.Nonempty := Finset.card_pos.mp hFc
  let z := F.min' hF
  have hz : z ∈ F := F.min'_mem hF
  have hpos {w : ℕ} (hw : w ∈ F) : w ≤ T ∧ (w : ZMod e) = c := by
    obtain ⟨hwW, hwlabel, -⟩ := Finset.mem_filter.mp hw
    exact ⟨(Shared.mem_lastWindow.mp hwW).1, hwlabel⟩
  have hcap := card_mul_le_of_same_label he F c (lo := z) (hi := T)
    (fun w hw => ⟨F.min'_le w hw, hpos hw⟩)
  have heφ : e * (y / e) = y := by rw [Nat.mul_comm, Nat.div_mul_cancel hey]
  have hmul : e * (y / e + 1) ≤ e * (2 * F.card) := Nat.mul_le_mul_left e (Nat.succ_le_of_lt hcard)
  rw [Nat.mul_add, heφ, Nat.mul_one, show e * (2 * F.card) = 2 * (e * F.card) by ring] at hmul
  have hztop := (hpos hz).1
  exact ⟨z, hz, by omega⟩

/-- **One slot.** Along a profile, a label in a half-full window has a representative at
limiting cost at most the cutoff minus half the period. -/
theorem labelCost_of_halfFullWindow {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {y T : ℕ → ℕ}
    {Y t : ℝ} {e : ℕ} {c : ZMod e} (hl : l ≤ atTop) (he : 0 < e)
    (hy : Tendsto (fun n => (y n : ℝ) / n) l (𝓝 Y))
    (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hhalf : ∀ᶠ n in l, e ∣ y n ∧ y n / e < 2 * (windowFiber (S n) (y n) e (T n) c).card) :
    LabelCost l S e c (t - Y / 2) := by
  classical
  have hchoose (n : ℕ) : e ∣ y n ∧ y n / e < 2 * (windowFiber (S n) (y n) e (T n) c).card →
      ∃ z, z ∈ S n ∧ (z : ZMod e) = c ∧ 2 * z + y n ≤ 2 * T n + e := by
    intro hn
    obtain ⟨z, hz, hzle⟩ := exists_mem_windowFiber_of_halfFull he hn.1 hn.2
    obtain ⟨_, hzlabel, hzS⟩ := Finset.mem_filter.mp hz
    exact ⟨z, hzS, hzlabel, hzle⟩
  choose! z hz using hchoose
  refine ⟨z, hhalf.mono fun n hn => ⟨(hz n hn).1, (hz n hn).2.1⟩, ?_⟩
  intro ε hε
  have herr : Tendsto (fun n : ℕ => ((e : ℝ) / 2) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat ((e : ℝ) / 2)).mono_left hl
  have hlim := (hT.sub (hy.div_const 2)).add herr
  rw [add_zero] at hlim
  filter_upwards [hhalf, hlim.eventually (gt_mem_nhds (show t - Y / 2 < t - Y / 2 + ε by linarith)),
    hl (eventually_gt_atTop 0)] with n hn hcut hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcut' : ((T n : ℝ) - (y n : ℝ) / 2 + (e : ℝ) / 2) / n < t - Y / 2 + ε := by
    rw [add_div, sub_div, div_right_comm (y n : ℝ) 2]
    exact hcut
  have hcost : 2 * (z n : ℝ) + y n ≤ 2 * (T n : ℝ) + e := by exact_mod_cast (hz n hn).2.2
  have hbound := (div_lt_iff₀ hn').mp hcut'
  linarith

end Erdos361
