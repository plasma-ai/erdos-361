module

public import Erdos361.UpperBound.General.OccupiedFiberCost
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Least costs from a quantitative fiber deficit -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row1

/-- If a fiber has at most `δ/d` of its places missing, its least member is at
most the cutoff minus `1-δ/d` periods in the limit. -/
theorem labelCost_of_sharp_windowHoles {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T : ℕ → ℕ} {Y t : ℝ} {e δ d : ℕ} {c : ZMod e}
    (hl : l ≤ atTop) (he : 0 < e) (hd : 0 < d)
    (hy : Tendsto (fun n => (y n : ℝ) / n) l (𝓝 Y))
    (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hfilled : ∀ᶠ n in l, e ∣ y n ∧ y n / e < 2 * (windowFiber (S n) (y n) e (T n) c).card ∧
      d * windowHoles (S n) (y n) e (T n) c ≤ δ * (y n / e)) :
    LabelCost l S e c (t - (1 - (δ : ℝ) / d) * Y) := by
  classical
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hchoose (n : ℕ) :
      e ∣ y n ∧ y n / e < 2 * (windowFiber (S n) (y n) e (T n) c).card ∧
        d * windowHoles (S n) (y n) e (T n) c ≤ δ * (y n / e) →
      ∃ z, z ∈ S n ∧ (z : ZMod e) = c ∧
        (z : ℝ) ≤ T n - (1 - (δ : ℝ) / d) * y n + e := by
    rintro ⟨hdiv, hhalf, hholes⟩
    let F := windowFiber (S n) (y n) e (T n) c
    obtain ⟨w, hw, _⟩ := exists_mem_windowFiber_of_halfFull he hdiv hhalf
    have hF : F.Nonempty := ⟨w, hw⟩
    let z := F.min' hF
    have hz : z ∈ F := F.min'_mem hF
    have hcap := card_mul_le_of_same_label he F c (lo := z) (hi := T n)
      (fun w hw => by
        obtain ⟨hW, hlabel, _⟩ := Finset.mem_filter.mp hw
        exact ⟨F.min'_le w hw, (Shared.mem_lastWindow.mp hW).1, hlabel⟩)
    obtain ⟨hzW, hzlabel, hzS⟩ := Finset.mem_filter.mp hz
    have hspan : e * F.card + z ≤ T n + e := by
      have hzT := (Shared.mem_lastWindow.mp hzW).1
      omega
    have hcount : windowHoles (S n) (y n) e (T n) c + F.card = y n / e :=
      Nat.sub_add_cancel (Shared.card_windowFiber_le_div (S := S n) he hdiv (T n) c)
    have hydiv : y n / e * e = y n := Nat.div_mul_cancel hdiv
    have hholes' := Nat.mul_le_mul_right e hholes
    have hmul : d * (windowHoles (S n) (y n) e (T n) c * e) ≤ δ * y n := by
      simpa only [Nat.mul_assoc, hydiv] using hholes'
    have hholesR : (windowHoles (S n) (y n) e (T n) c : ℝ) * e ≤ (δ : ℝ) / d * y n := by
      have hf : (δ : ℝ) / d * y n * d = δ * y n := by
        field_simp [hdR.ne']
      apply (mul_le_mul_iff_of_pos_right hdR).mp
      rw [hf]
      exact_mod_cast (by simpa only [Nat.mul_comm d] using hmul :
        windowHoles (S n) (y n) e (T n) c * e * d ≤ δ * y n)
    have hfill : (windowHoles (S n) (y n) e (T n) c : ℝ) * e + e * F.card = y n := by
      exact_mod_cast (by
        rw [Nat.mul_comm e F.card, ← Nat.add_mul, hcount, hydiv] :
        windowHoles (S n) (y n) e (T n) c * e + e * F.card = y n)
    refine ⟨z, hzS, hzlabel, ?_⟩
    have hspanR : (e : ℝ) * F.card + z ≤ T n + e := by exact_mod_cast hspan
    nlinarith only [hfill, hspanR, hholesR]
  choose! z hz using hchoose
  refine ⟨z, hfilled.mono fun n hn => ⟨(hz n hn).1, (hz n hn).2.1⟩, ?_⟩
  intro ε hε
  let c₀ := 1 - (δ : ℝ) / d
  have herr : Tendsto (fun n : ℕ => (e : ℝ) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have hlim := (hT.sub (hy.const_mul c₀)).add herr
  rw [add_zero] at hlim
  filter_upwards [hfilled, hlim.eventually (gt_mem_nhds (show t - c₀ * Y < t - c₀ * Y + ε by linarith)),
    hl (eventually_gt_atTop 0)] with n hn hcut hn₀
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hcut' : ((T n : ℝ) - c₀ * y n + e) / n < t - c₀ * Y + ε := by
    simpa only [add_div, sub_div, mul_div_assoc] using hcut
  exact ((hz n hn).2.2.trans ((div_lt_iff₀ hnR).mp hcut').le)

end Erdos361.Row1
