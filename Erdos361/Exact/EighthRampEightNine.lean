module

public import Erdos361.Exact.EighthRampData
import Erdos361.UpperBound.Rows.Row22.CeilingDuals
import Erdos361.UpperBound.Rows.T7.Ceilings
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Orders eight and nine at equality on the ramp above three eighths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row22 Shared

private theorem top_rows_bound {e : ℕ} [NeZero e] {b : ZMod e}
    {μ : ZMod e → ℝ} (he : e = 8 ∨ e = 9) (hb0 : b ≠ 0)
    (hmul : ∀ d : ℕ, d ∣ 420 → ∃ x : ZMod e, b = d * x)
    (hnonneg : ∀ r, 0 ≤ μ r) (hrows : TopRows e b μ) : ∑ r, μ r ≤ e / 12 := by
  obtain ⟨u, u', huu, bn, hbn, hub⟩ := T7.exists_ceilingUnit (C := 7 / 20)
    (he.elim (fun h => Or.inl ⟨h, rfl⟩) (fun h => Or.inr (Or.inl ⟨h, rfl⟩)))
    hb0 (hmul 3 (by norm_num)) (hmul 4 (by norm_num))
  have hcancel (x : ZMod e) : u' * (u * x) = x := by
    rw [← mul_assoc, mul_comm u' u, huu, one_mul]
  have hword {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ≠ 0 ∧ 0 < μ (u' * w i)) (i : Fin k) :
      u' * w i ≠ 0 ∧ 0 < μ (u' * w i) :=
    ⟨fun h => (hw i).1 (by rw [← one_mul (w i), ← huu, mul_assoc, h, mul_zero]), (hw i).2⟩
  have hsum {k : ℕ} (w : Fin k → ZMod e) (hw : ∑ i, w i = u * b) : ∑ i, u' * w i = b := by
    rw [← Finset.mul_sum, hw, hcancel]
  have hunit : TopRows e (u * b) (fun x => μ (u' * x)) := by
    refine ⟨by simpa only [hcancel] using hrows.empty, fun r => hrows.pack _,
      fun k w hk hw hwb => hrows.tail k (fun i => u' * w i) hk (hword w hw) (hsum w hwb),
      fun k w hk hw hwb => ?_⟩
    simpa only [mul_zero] using hrows.zero k (fun i => u' * w i) hk (hword w hw) (hsum w hwb)
  rw [hub] at hunit
  have hcert : ∑ x, μ (u' * x) ≤ e / 12 := by
    rcases hbn with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact top_bound_eight (fun _ => hnonneg _) hunit
    · exact top_bound_nine (fun _ => hnonneg _) hunit
    · omega
    · omega
  have hperm : ∑ x, μ (u' * x) = ∑ r, μ r := by
    refine Fintype.sum_bijective (fun x => u' * x) ⟨fun x y h => ?_, fun y => ⟨u * y, hcancel y⟩⟩
      _ _ fun _ => rfl
    have h' := congrArg (u * ·) h
    simp only [← mul_assoc, huu, one_mul] at h'
    exact h'
  exact hperm ▸ hcert

/-- The packing and conductor rows still hold after adding the
distance to the upper cutoff to the zero-class mass. -/
theorem eighth_ramp_eight_nine_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 ≤ a) (hs₁ : 91 / 240 ≤ s)
    (hs₂ : s ≤ 27 / 70) (hm : 0 < P s) (he : e = 8 ∨ e = 9)
    (htail : LabelTail U S e 0 (7 / 20)) :
    (e : ℝ) * P s + (27 / 70 - s) ≤ e / 12 := by
  have he0 : 0 < e := by rcases he with rfl | rfl <;> norm_num
  let _ : NeZero e := ⟨he0.ne'⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  have hb0 : b ≠ 0 := by
    rintro rfl
    linarith [one_le_of_labelTail_target hP hb htail]
  have hmul (d : ℕ) (hd : d ∣ 420) : ∃ x : ZMod e, b = d * x := by
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    obtain ⟨m, rfl⟩ := hd.trans hn
    exact ⟨m, by rw [← hbn]; push_cast; ring⟩
  have has : a ≤ s := by
    by_contra! h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale s h.le
    linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) e
  have hrowsε (ε : ℝ) (hε : 0 < ε) (hεs : 7 / 20 + ε < s) := pairCapRows U S P a s
    (7 / 20 + ε) e b {0} (fun _ => 0) μ hP he0 (by linarith) (by linarith) (by linarith) has
    (Finset.mem_singleton_self 0) (by simp) hb
    ((htail ε hε).mono fun n hn z hz hzh => hn z (Finset.mem_singleton.mp hz) (by simpa using hzh))
    hL.mass
  let ν (r : ZMod e) := μ r + if r = 0 then 27 / 70 - s else 0
  have hν (r : ZMod e) (hr : r ≠ 0) : ν r = μ r := by simp [ν, hr]
  have hν₀ : ν 0 = μ 0 + (27 / 70 - s) := by simp [ν]
  have hnonneg (r : ZMod e) : 0 ≤ ν r := by
    unfold ν
    exact add_nonneg (labelMass_nonneg hL r) (by split <;> linarith)
  have hword {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ≠ 0 ∧ 0 < ν (w i)) :
      (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) ∧ ∑ i, ν (w i) = ∑ i, μ (w i) := by
    exact ⟨fun i => ⟨(hw i).1, (hw i).2.trans_eq (hν _ (hw i).1)⟩,
      Finset.sum_congr rfl fun i _ => hν _ (hw i).1⟩
  have hrows : TopRows e b ν := by
    obtain ⟨hempty, hpack, -, hzero, -⟩ := hrowsε ((s - 7 / 20) / 2) (by linarith) (by linarith)
    refine ⟨?_, ?_, fun k w hk hw hwb => ?_, fun k w hk hw hwb => ?_⟩
    · rw [hν b hb0]
      simpa using hempty 0 (Finset.mem_singleton_self 0)
    · intro r
      unfold ν
      split <;> linarith [hpack r]
    · obtain ⟨hw', hsum⟩ := hword w hw
      rw [hsum]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨-, -, htl, -, -⟩ := hrowsε (min ε ((s - 7 / 20) / 2)) (lt_min hε (by linarith))
        (by linarith [min_le_right ε ((s - 7 / 20) / 2)])
      have h := htl k w hk hw' (by rw [hwb, sub_self]; exact Finset.mem_singleton_self 0)
      have hks := mul_le_mul_of_nonneg_left hs₂ (show (0 : ℝ) ≤ k by positivity)
      linarith [min_le_left ε ((s - 7 / 20) / 2)]
    · obtain ⟨hw', hsum⟩ := hword w hw
      rw [hν₀, hsum]
      have h := hzero k w hk hw' hwb
      have hz : max 0 (7 / 20 + (s - 7 / 20) / 2 - s) = 0 := max_eq_left (by linarith)
      have hks := mul_le_mul_of_nonneg_left hs₂ (show (0 : ℝ) ≤ k by positivity)
      rw [hz, add_zero] at h
      linarith [max_le_max_left (0 : ℝ) (sub_le_sub_right hks 1)]
  have hcert := top_rows_bound he hb0 hmul hnonneg hrows
  have hsum : ∑ r, ν r = (e : ℝ) * P s + (27 / 70 - s) := by
    simp [ν, Finset.sum_add_distrib, sum_labelMass hP.toIsProfile hL]
  rwa [hsum] at hcert

/-- Increase the zero-class mass by the distance to the upper cutoff.
The conductor rows still hold, and the resulting gain excludes equality
even at the lower endpoint. -/
theorem eighth_ramp_eight_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} (D : EighthRampData U S P a s) (he : e = 8 ∨ e = 9) :
    ¬ LabelTail U S e 0 (7 / 20) := by
  intro htail
  have hcert := eighth_ramp_eight_nine_bound D.hP D.hD D.ha D.hl D.hu
    (by linarith [D.hm, D.hl]) he htail
  have hs₁ := D.hl
  have hm := D.hm
  rcases he with rfl | rfl <;> norm_num at hcert <;> linarith

end Erdos361.Reciprocal
