module

public import Erdos361.Exact.OuterStableData
import Erdos361.Exact.FifthStableLabel
import Erdos361.Exact.FinalTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Missing sites in the outer bands

The two interval rows and the two zero-label rows use the full
limiting mass of the corresponding sites. At an even join the
odd label fills the interval above the second reciprocal.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- A retained core with a classified profile leaves a vanishing
fraction of the target missing from one of the available rows. -/
theorem outer_stable_holes {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {k : ℕ} {N : ℕ → ℕ} {A B : ℕ → Finset ℕ}
    (H : OuterStableData U S P a s k N A B) (hc : OuterProfileShape U S P s k)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in U, OuterClose k s (N n) n (A n) ε := by
  have hP := H.D.hP
  have hU := hP.le_atTop
  have hs := H.D.ha.trans H.D.hs
  have hsize : ∀ᶠ n in U, ((A n).card : ℝ) / n ≤ ((A n).card : ℝ) / n :=
    Eventually.of_forall fun _ => le_rfl
  have hsmall {x : ℕ → ℕ} (h : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 0)) :
      ∀ᶠ n in U, (x n : ℝ) ≤ ε * n := by
    filter_upwards [hU (eventually_gt_atTop 0), h.eventually (gt_mem_nhds hε)] with n hn hx
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hx).le
  have h₁ : Tendsto (fun n : ℕ => ((n / (k + 1) : ℕ) : ℝ) / n) U
      (𝓝 (1 / ((k : ℝ) + 1))) := by
    simpa using (final_ratio_limit (i := 1) (j := k + 1) (by omega)).mono_left hU
  have h₂ : Tendsto (fun n : ℕ => ((n / (k + 2) : ℕ) : ℝ) / n) U
      (𝓝 (1 / ((k : ℝ) + 2))) := by
    simpa using (final_ratio_limit (i := 1) (j := k + 2) (by omega)).mono_left hU
  have htop : ∀ᶠ n in U, n / (k + 1) ≤ N n := by
    filter_upwards [hU (eventually_gt_atTop 0), h₁.eventually_lt H.hN H.D.hl] with n hn h
    rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
    exact Nat.cast_le.mp h.le
  rcases hc with ⟨hj, hm, he⟩ | ⟨hj, hd, _, he⟩ | ⟨q, hl, hu, hp, hd, _, _, _, hL, he⟩ |
    ⟨p, hp, hl, hu, hd, _, _, _, hL, he⟩ | ⟨hj, hk, hd, _, _, _, hL, he, ht⟩
  · have h := final_interval_transfer hP rfl H.hN H.hf hsize H.hA H.hB H.hloss h₁ H.hN
      (htop.mono fun _ h => ⟨h, le_rfl⟩) (by rw [hm, he, sub_zero])
    exact (hsmall h).mono fun _ h => Or.inl ⟨.active, hj, h⟩
  · have hfull : P (1 / ((k : ℝ) + 1)) - P (1 / ((k : ℝ) + 2)) =
        1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
      rw [he, bandBaseline]
      field_simp
      ring
    have h := final_interval_transfer hP rfl H.hN H.hf hsize H.hA H.hB H.hloss h₂ h₁
      (htop.mono fun _ h => ⟨Nat.div_le_div_left (by omega) (by omega), h⟩) hfull
    filter_upwards [hd, hsmall h] with n hn hh
    exact Or.inl ⟨.plateau, ⟨hj, hn⟩, hh⟩
  · have : NeZero q := ⟨by omega⟩
    have h := final_label_transfer hP rfl hs H.hN H.hf hsize H.hA H.hB H.hloss hL he
    filter_upwards [hd, hsmall h] with n hn hh
    exact Or.inl ⟨.power q, ⟨hl, hu, hp, hn⟩, hh⟩
  · have : NeZero p := ⟨hp.ne_zero⟩
    have h := final_label_transfer hP rfl hs H.hN H.hf hsize H.hA H.hB H.hloss hL he
    filter_upwards [hd, hsmall h] with n hn hh
    exact Or.inl ⟨.prime p, ⟨hp, hl, hu, hn⟩, hh⟩
  · let X (n : ℕ) := (Ioc (n / (k + 2)) (N n)).filter fun x => x % 2 = 1
    have hX : ∀ᶠ n in U, ∀ x ∈ X n, n / (k + 2) ≤ x ∧ x ≤ N n ∧ (x : ZMod 2) = 1 := by
      refine Eventually.of_forall fun n x hx => ?_
      obtain ⟨hi, hx'⟩ := mem_filter.mp hx
      exact ⟨(mem_Ioc.mp hi).1.le, (mem_Ioc.mp hi).2, by
        simpa using (ZMod.natCast_eq_natCast_iff x 1 2).mpr hx'⟩
    have hl : 1 / ((k : ℝ) + 2) < s :=
      (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans H.D.hl
    have hfull : _ = s - 1 / ((k : ℝ) + 2) := he.trans (by
      rw [hj, bandJoin, bandBaseline]
      field_simp
      ring)
    have h := fifth_label_transfer hP rfl hs H.hN H.hf hsize H.hA H.hB H.hloss
      h₂ hL hl hfull ht hX
    filter_upwards [hd, hsmall h] with n hn hh
    exact Or.inr ⟨hj, hk, hn, hh⟩

end Erdos361.Reciprocal
