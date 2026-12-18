module

public import Erdos361.Exact.ComplementMultiplesEdge
import Erdos361.Exact.ComplementMultiplesTerminal
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The multiples model at a complementary reciprocal

The critical bound on the prefix leaves fewer than k empty pairs.
This forces all exceptions into one short progression near its top,
where the terminal chains charge them to distinct missing sites.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- At the reflected endpoint the multiples model gives at most the
uncorrected interval count. -/
theorem complement_multiples {k : ℕ} (hk : 3 ≤ k) :
    ∃ K : ℕ, 0 < K ∧ ∀ {n D : ℕ} {A : Finset ℕ},
      n = k * D → k < leastNondivisor n → A ⊆ Finset.Icc 1 (n - D) → Avoids A n →
      K * ((multiplesInInterval D (k + 1) \ (A ∩ Finset.Icc 1 (D - 1))).card + 1) ≤ n →
      A.card ≤ n / 2 - D + 1 + D / (k + 1) := by
  have hk0 : 0 < k := by omega
  let K := k * (2 * k * (2 * k + 1)) * ((k + 1) * (100 * k * k))
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro n D A hn hq hA ha hh
  let C := A ∩ Finset.Icc 1 (D - 1)
  let P := multiplesInInterval D (k + 1)
  let H := (P \ C).card
  let m := (k + 1) * (100 * k * k * (H + 1))
  have hroom : 2 * k * ((2 * k + 1) * m) ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ hk0
    rw [← hn]
    exact le_trans (le_of_eq (show k * (2 * k * ((2 * k + 1) * m)) = K * (H + 1) by
      unfold K m
      ring)) hh
  have hm : m ≤ D := (Nat.le_mul_of_pos_left _ (show 0 < 2 * k + 1 by omega)).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 2 * k by omega)).trans hroom)
  have hscale : 100 * k * k * (H + 1) ≤ D / (k + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr ((Nat.mul_comm _ _).le.trans hm)
  have hkH : k * H ≤ k * k * H :=
    Nat.mul_le_mul_right H (Nat.le_mul_of_pos_left k hk0)
  have hk2 : k ≤ k * k := Nat.le_mul_of_pos_left k hk0
  have hs : 100 * k * k ≤ D / (k + 1) :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos H)).trans hscale
  have hpos : 1 ≤ D / (k + 1) := by linarith
  have hD : 0 < D := hpos.trans (Nat.div_le_self _ _)
  have htop : n ≤ (k + 1) * (2 * k * (D / (k + 1))) := by
    have hreach : D ≤ (k + 1) * (2 * (D / (k + 1))) :=
      (Nat.lt_mul_div_succ D (show 0 < k + 1 by omega)).le.trans (Nat.mul_le_mul_left _ (by omega))
    exact hn.le.trans ((Nat.mul_le_mul_left k hreach).trans_eq (by ring))
  have hforbid : ∀ B ⊆ A \ P, (∑ b ∈ B, b) ≡ n [MOD k + 1] →
      (∑ b ∈ B, b) + m ≤ n → False := by
    intro B hB hmod hsum
    have hweak : (P \ A).card ≤ H :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.inter_subset_left)
    have hcost : 2 * k * (2 * ((P \ A).card + 2 * (2 * k)) + 3) ≤ 100 * k * k * (H + 1) := by
      linarith only [Nat.mul_le_mul_left k hweak, hkH, hk2, Nat.zero_le (k * k),
        Nat.zero_le (k * k * H)]
    have hle : (∑ b ∈ B, b) ≤ n := by omega
    exact forbid_deficit_of_multiples (Nat.succ_pos k) ha hB ((Nat.modEq_iff_dvd' hle).mp hmod)
      ((Nat.mul_le_mul_left _ hcost).trans (show m ≤ n - (∑ b ∈ B, b) by omega)) htop hle
  have hr : ¬ (k + 1) ∣ n := by
    intro hdiv
    apply hforbid ∅ (Finset.empty_subset _)
    · rw [Finset.sum_empty]
      exact hdiv.zero_modEq_nat
    · rw [Finset.sum_empty, zero_add]
      exact hm.trans ((Nat.le_mul_of_pos_left D hk0).trans_eq hn.symm)
  have hC : C ⊆ Finset.Icc 1 D :=
    Finset.inter_subset_right.trans (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
  have hav : Avoids C n := fun B hB =>
    ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
  have hc : C.card ≤ D / (k + 1) + k - 1 := critical_multiples_count (by omega) hn hq hr
    hC hav hs (show 100 * k * H ≤ D / (k + 1) by linarith)
  have hn3 : 3 * D ≤ n := (Nat.mul_le_mul_right D hk).trans_eq hn.symm
  have hp := outer_pairs (N := D - 1) (by omega)
    (show A ⊆ Finset.Icc 1 (n - (D - 1) - 1) by rw [show n - (D - 1) - 1 = n - D by omega]; exact hA)
    ha
  by_contra! hbad
  have hholes : ((Finset.Ioc (D - 1) (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card ≤ k := by
    unfold C at hc
    omega
  have hblock : 2 * (k + 1) + (k + 1) * (2 * k) ≤ m := by
    rw [Nat.mul_comm 2 (k + 1), ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ ((show 2 + 2 * k ≤ 100 * k * k by linarith).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos H)))
  have hedge := fun x hx hxD hd =>
    complement_multiples_edge hk hn hq (x := x) hx hxD hd hblock hroom hholes hforbid
  by_cases hpar : 2 ∣ k
  · obtain ⟨s, hs⟩ := hpar
    apply hbad.not_ge (complement_multiples_terminal hk hs hD hn hA ha ?_)
    intro x hx hxD hd
    obtain ⟨hmod, _, hbound⟩ := hedge x hx hxD hd
    rwa [show 4 * s = 2 * k by omega, and_iff_right hmod]
  · have hsub : C ⊆ P := by
      intro x hx
      obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hx
      obtain ⟨hx1, hxD⟩ := Finset.mem_Icc.mp hxI
      have hd : k + 1 ∣ x := by
        by_contra h
        exact hpar (hedge x hxA (by omega) h).2.1
      exact Finset.mem_image.mpr ⟨x / (k + 1), Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hx1 hd) (Nat.succ_pos k), Nat.div_le_div_right (by omega)⟩,
        Nat.mul_div_cancel' hd⟩
    have hcard := (Finset.card_le_card hsub).trans_eq (multiplesInInterval_card D (Nat.succ_pos k))
    unfold C at hcard
    omega

end Erdos361.Reciprocal
