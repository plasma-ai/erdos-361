module

public import Erdos361.Exact.EighthJoinData
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Step-one intervals at the switch to the rise

A double crossing the cutoff extends equality into the rise.
Otherwise the sixth and seventh intervals force a gap in the top window.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t b : ℝ}

/-- A full interval crossing the cutoff gives equality to its right. -/
theorem eighth_join_large_double (D : EighthJoinData U S P a) (hs : s = 23 / 60)
    {L R : ℝ} (hl : L < s) (hu : s < R)
    (hfill : ∀ u v : ℝ, L < u → v < R →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, u * n ≤ z → (z : ℝ) ≤ v * n → z ∈ S n) :
    ∃ w : ℝ, 23 / 60 < w ∧ w < 2 / 5 ∧ P w = w - 3 / 10 := by
  have hB : s < 2 / 5 := by linarith
  obtain ⟨u, hlu, hus⟩ := exists_between hl
  obtain ⟨v, hsv, hvr⟩ := exists_between (lt_min hu hB)
  obtain ⟨w, hsw, hwv⟩ := exists_between hsv
  have hlim (x : ℝ) : Tendsto (fun n : ℕ => x * n / n) U (𝓝 x) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [D.hP.le_atTop (eventually_gt_atTop 0)] with n hn
    exact (mul_div_cancel_right₀ x (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)).symm
  have he := profile_eq_add_of_filled D.hP.toIsProfile (by linarith : 0 ≤ s)
    hsw.le (hlim u) (hlim v) hus hwv (hfill u v hlu (lt_min_iff.mp hvr).1)
  refine ⟨w, by linarith, hwv.trans (lt_min_iff.mp hvr).2, ?_⟩
  rw [hs, D.hm] at he
  linarith

/-- With step and parameter one, omission of the target from the
fifth and sixth intervals forces a gap below the top window.
Reflect the rest of the window about half of the target less
twice the minimum. -/
theorem eighth_join_large_first (D : EighthJoinData U S P a) (hs : s = 23 / 60)
    (ht : t = min s ((1 + a) / 3) - a)
    (ha : 2 / 15 ≤ a) (ha' : a ≤ 13 / 80) (hp : 7 / 240 ≤ P t)
    (hpa : 1 / 6 ≤ a + P t) (hmin : 1 / 12 - max (s - 1 / 3) (a / 3) ≤ P t)
    (hdouble : 2 * a + 2 * P t ≤ s) (hlo : P t ≤ b - a) (hhi : b - a ≤ 2 * P t)
    {ρ : ZMod 1}
    (hfill : ∀ k : ℕ, 2 ≤ k → ∀ u v : ℝ,
      k * a + 2 * (b - a) - 2 * P t < u → v < k * a + (k - 2 : ℝ) * (b - a) + 2 * P t →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 1) = k * ρ →
        u * n ≤ z → (z : ℝ) ≤ v * n → z ∈ S n) : False := by
  have hmiss (k : ℕ) (hk : 2 ≤ k) (h₁ : k * a + 2 * (b - a) - 2 * P t < 1)
      (h₂ : 1 < k * a + (k - 2 : ℝ) * (b - a) + 2 * P t) : False := by
    obtain ⟨n, hn, hnot⟩ := ((hfill k hk 1 1 h₁ h₂).and D.hP.omits).exists
    exact hnot (hn n (Subsingleton.elim _ _) (by simp) (by simp))
  have h₅ : 5 * a + 3 * (b - a) + 2 * P t ≤ 1 := by
    by_contra! h
    exact hmiss 5 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  have hu₆ : 1 < 6 * a + 4 * (b - a) + 2 * P t := by
    by_contra! h
    exact hmiss 7 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  have h₆ : 1 ≤ 6 * a + 2 * (b - a) - 2 * P t := by
    by_contra! h
    exact hmiss 6 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  have hscale : 11 / 68 ≤ a := by
    rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> linarith
  have ht' : t = s - a := by rw [ht, min_eq_left (by linarith)]
  have hgap := T3.gap_of_fill (h := 1) D.hP (by push_cast; linarith)
    (hfill 4 (by decide)) (Eventually.of_forall fun _ _ => Subsingleton.elim _ _)
  have he : P (1 - 2 * a - s) = P t := by
    apply T3.profile_eq_of_gap D.hP (by linarith) (by linarith)
    intro u v hu hv
    exact hgap u v (by norm_num; linarith) (by norm_num; linarith)
  have hr := reflectedShell_minimum D.hP (by linarith) 2 (by linarith : 0 ≤ 1 - 2 * a - s)
    (show 1 - 2 * a - s ≤ s by linarith)
  push_cast at hr
  rw [he, hs, D.hm] at hr
  rcases le_max_iff.mp hr with h | h <;> linarith

end Erdos361.Reciprocal
