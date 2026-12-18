module

public import Erdos361.Exact.FinalBandRankSides
import all Erdos361.Exact.FifthsBandRank
import Erdos361.Exact.TenRank

/-! # The first two upper sides when the third band is truncated -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The partitions 11122 and 1222 bound the two upper shifts together.
A missing next sum also gives a bound from the partition 12. -/
theorem fifths_bridge_rank {A E X Y : Finset ℕ} {n U V t D : ℕ}
    (hU : U = n / 8) (hV : 7 * V = n) (hw : U + t = V)
    (ha : Avoids A n) (hD : 1 ≤ D) (ht : 100 * D ≤ t)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (U + t / 2) (V + D))
    (hy : Y ⊆ A ∩ Ioc (2 * U + t / 2) (2 * V + D))
    (hsx : 3 ≤ X.card) (hsy : 3 ≤ Y.card) :
    E.card + X.card + Y.card + 2 * (t / 2) ≤ 3 * t + 1 ∧
      (∀ M, 3 * V + 8 * D ≤ M + t / 2 → M ≤ 3 * V →
        Avoids A M → E.card + X.card + Y.card + 2 * (t / 2) < 3 * t) := by
  obtain ⟨S, hs, hl, h3, h5, hu⟩ := fifths_band_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 2 * E.card ≤ p + 1 at hl
  change 3 * E.card ≤ p + 3 at h3
  change 5 * E.card ≤ p + 10 at h5
  change p ≤ 6 * D at hu
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hno {m : ℕ} (hm : Avoids A m) (P : Finset ℕ) (hp : P ⊆ X) (Q : Finset ℕ) (hq : Q ⊆ Y)
      (heq : p + (∑ x ∈ P, x) + (∑ y ∈ Q, y) = m) : False := by
    have hsmall (e : ℕ) (h : e ∈ S) := (mem_Icc.mp (mem_inter.mp (he (hs h))).2).2
    have h₁ (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (hX (hp h))
    have h₂ (y : ℕ) (h : y ∈ Q) := mem_Ioc.mp (hY (hq h))
    apply ten_no_sum hm ((hs.trans he).trans inter_subset_left)
      ((hp.trans hx).trans inter_subset_left) ((hq.trans hy).trans inter_subset_left)
      (empty_subset A) (fun e m x l => by have := hsmall e m; have := h₁ x l; omega)
      (fun e m y l => by have := hsmall e m; have := h₂ y l; omega) (by simp)
      (fun x m y l => by have := h₁ x m; have := h₂ y l; omega) (by simp) (by simp)
    simpa only [sum_empty, add_zero] using heq
  have h₁ : 3 * X.card + 2 * Y.card + p + 5 * (t / 2) ≤ 7 * t + 3 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 3) (j := 2) (k := 0) (s := n - p) hX hY
        (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) (by omega) (by decide)
        (by omega) (by omega)
    rw [subset_empty.mp hr, sum_empty] at heq
    exact hno ha P hp Q hq (by omega)
  have h₂ : X.card + 3 * Y.card + p + 4 * (t / 2) ≤ 7 * t + 2 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 1) (j := 3) (k := 0) (s := n - p) hX hY
        (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) hsy (by decide)
        (by omega) (by omega)
    rw [subset_empty.mp hr, sum_empty] at heq
    exact hno ha P hp Q hq (by omega)
  refine ⟨by omega, ?_⟩
  intro M hlo hhi hM
  by_contra! h
  obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
    ten_rank_high (i := 1) (j := 1) (k := 0) (s := M - p) hX hY
      (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) (by omega) (by decide)
      (by omega) (by omega)
  rw [subset_empty.mp hr, sum_empty] at heq
  exact hno hM P hp Q hq (by omega)

end Erdos361.Reciprocal
