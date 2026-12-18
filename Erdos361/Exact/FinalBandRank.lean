module

public import Erdos361.Exact.FinalBandRankSides
import Erdos361.Exact.OuterPairs
import Erdos361.Exact.TenRank

/-!
# Local counts for the three complete bands above three sevenths

Confinement puts every prefix term in one of seven pieces. A
competitive prefix has enough terms in each half-band for the
rank inequalities. In the reflected count either the midpoint
is missing or the prefix must avoid its complement as well.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- If the reflected endpoint is present, the prefix must avoid 3V.
One low prefix and one term from each of the first two upper sides
would reach 3V unless their total count loses a site. -/
private theorem final_band_rank_pair {A E X Y : Finset ℕ} {U V t D : ℕ}
    (hU : U = 7 * V / 8) (hw : U + t = V) (ha : Avoids A (3 * V))
    (hD : 1 ≤ D) (ht : 100 * D ≤ t)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (U + t / 2) (V + D))
    (hy : Y ⊆ A ∩ Ioc (2 * U + t / 2) (2 * V + D))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) :
    E.card + X.card + Y.card + 2 * (t / 2) < 3 * t := by
  obtain ⟨S, hs, hl, hu⟩ := ten_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 2 * E.card ≤ p + 1 at hl
  change p ≤ 3 * D at hu
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  by_contra! h
  obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
    ten_rank_high (i := 1) (j := 1) (k := 0) (s := 3 * V - p) hX hY
      (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) (by omega) (by decide)
      (by omega) (by omega)
  rw [subset_empty.mp hr, sum_empty] at heq
  have hsmall (e : ℕ) (h : e ∈ S) := (mem_Icc.mp (mem_inter.mp (he (hs h))).2).2
  have h₁ (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (hX (hp h))
  have h₂ (y : ℕ) (h : y ∈ Q) := mem_Ioc.mp (hY (hq h))
  apply ten_no_sum ha ((hs.trans he).trans inter_subset_left)
    ((hp.trans hx).trans inter_subset_left) ((hq.trans hy).trans inter_subset_left) (empty_subset A)
    (fun e m x l => by have := hsmall e m; have := h₁ x l; omega)
    (fun e m y l => by have := hsmall e m; have := h₂ y l; omega) (by simp)
    (fun x m y l => by have := h₁ x m; have := h₂ y l; omega) (by simp) (by simp)
  rw [sum_empty]
  change p + _ + _ + _ = _
  omega

private theorem final_band_rank_count {A : Finset ℕ} {n U V t D : ℕ}
    (hd : 420 ∣ n) (hU : U = n / 8) (hV : 7 * V = n) (hw : U + t = V)
    (ha : Avoids A n) (hD : 1 ≤ D) (ht : 100 * D ≤ t)
    (hlocal : ∀ x ∈ A, x ∈ Icc 1 D ∨ x ∈ Icc (U - D) (V + D) ∨
      x ∈ Icc (2 * U - D) (2 * V + D) ∨ x ∈ Icc (3 * U - D) (3 * V + D)) :
    A.card ≤ 3 * n / 28 + 3 ∧ (Avoids A (n / 2) → A.card ≤ 3 * n / 28 + 2) ∧
      (A ⊆ Icc 1 (3 * V - 1) → Avoids A (3 * V) → A.card ≤ 3 * n / 28 + 1) := by
  by_cases hsize : A.card ≤ 3 * n / 28 + 1
  · exact ⟨by omega, fun _ => by omega, fun _ _ => hsize⟩
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (U - D) (U + t / 2)
  let Y := A ∩ Icc (2 * U - D) (2 * U + t / 2)
  let Z := A ∩ Icc (3 * U - D) (3 * U + t / 2)
  let R := A ∩ Ioc (U + t / 2) (V + D)
  let S := A ∩ Ioc (2 * U + t / 2) (2 * V + D)
  let T := A ∩ Ioc (3 * U + t / 2) (3 * V + D)
  have hsub : A ⊆ E ∪ X ∪ Y ∪ Z ∪ R ∪ S ∪ T := by
    intro x hx
    have h := hlocal x hx
    simp only [mem_Icc] at h
    simp only [E, X, Y, Z, R, S, T, mem_union, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    omega
  have hcard : A.card ≤ E.card + X.card + Y.card + Z.card + R.card + S.card + T.card := by
    refine (card_le_card hsub).trans ?_
    iterate 6 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  have hpieces : 2 ≤ X.card ∧ 2 ≤ Y.card ∧ 2 ≤ Z.card ∧
      2 ≤ R.card ∧ 2 ≤ S.card ∧ 2 ≤ T.card := by
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    have hx := card_le_card (show X ⊆ Icc (U - D) (U + t / 2) from inter_subset_right)
    have hy := card_le_card (show Y ⊆ Icc (2 * U - D) (2 * U + t / 2) from inter_subset_right)
    have hz := card_le_card (show Z ⊆ Icc (3 * U - D) (3 * U + t / 2) from inter_subset_right)
    have hr := card_le_card (show R ⊆ Ioc (U + t / 2) (V + D) from inter_subset_right)
    have hs := card_le_card (show S ⊆ Ioc (2 * U + t / 2) (2 * V + D) from inter_subset_right)
    have ht' := card_le_card (show T ⊆ Ioc (3 * U + t / 2) (3 * V + D) from inter_subset_right)
    simp only [Nat.card_Icc, Nat.card_Ioc] at he hx hy hz hr hs ht'
    rw [show U + t / 2 + 1 - (U - D) = t / 2 + D + 1 by omega] at hx
    rw [show 2 * U + t / 2 + 1 - (2 * U - D) = t / 2 + D + 1 by omega] at hy
    rw [show 3 * U + t / 2 + 1 - (3 * U - D) = t / 2 + D + 1 by omega] at hz
    rw [show V + D - (U + t / 2) = t + D - t / 2 by omega] at hr
    rw [show 2 * V + D - (2 * U + t / 2) = 2 * t + D - t / 2 by omega] at hs
    rw [show 3 * V + D - (3 * U + t / 2) = 3 * t + D - t / 2 by omega] at ht'
    omega
  obtain ⟨hx, hy, hz, hr, hs, ht'⟩ := hpieces
  obtain ⟨hl, hh⟩ := final_band_rank_left (X := X) (Y := Y) (Z := Z) hd hU hV hw ha hD ht
    Subset.rfl Subset.rfl Subset.rfl hx hy hz
  have hu := final_band_rank_right (E := E) (X := R) (Y := S) (Z := T) hU hV hw ha hD ht
    Subset.rfl Subset.rfl Subset.rfl Subset.rfl hr hs ht'
  refine ⟨by omega, fun h => by have := hh h; omega, ?_⟩
  intro hA h3
  have hpair := final_band_rank_pair (E := E) (X := R) (Y := S) (by omega : U = 7 * V / 8)
    hw h3 hD ht Subset.rfl Subset.rfl Subset.rfl hr hs
  have hT : T ⊆ Ioc (3 * U + t / 2) (3 * V - 1) := by
    intro x hx
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_inter.mp hx).2).1, (mem_Icc.mp (hA (mem_inter.mp hx).1)).2⟩
  have := card_le_card hT
  rw [Nat.card_Ioc] at this
  omega

/-- A confined prefix has at most three extra terms. -/
theorem final_band_rank_upper {A : Finset ℕ} {n D : ℕ}
    (hd : 420 ∣ n) (hD : 1 ≤ D) (hsmall : 10000 * D ≤ n) (ha : Avoids A n)
    (hlocal : ∀ x ∈ A, x ∈ Icc 1 D ∨ x ∈ Icc (n / 8 - D) (n / 7 + D) ∨
      x ∈ Icc (2 * (n / 8) - D) (2 * (n / 7) + D) ∨
      x ∈ Icc (3 * (n / 8) - D) (3 * (n / 7) + D)) :
    A.card ≤ 3 * n / 28 + 3 :=
  (final_band_rank_count (V := n / 7) (t := n / 7 - n / 8) hd rfl (by omega) (by omega)
    ha hD (by omega) hlocal).1

/-- The midpoint costs one site either in the prefix or in the pairs. -/
theorem final_band_rank_upper_high {A : Finset ℕ} {n D N : ℕ}
    (hd : 420 ∣ n) (hD : 1 ≤ D) (hsmall : 10000 * D ≤ n) (ha : Avoids A n)
    (hN : 2 * N + 1 ≤ n) (hA : A ⊆ Icc 1 (n - N - 1))
    (hlocal : ∀ x ∈ A ∩ Icc 1 N, x ∈ Icc 1 D ∨ x ∈ Icc (n / 8 - D) (n / 7 + D) ∨
      x ∈ Icc (2 * (n / 8) - D) (2 * (n / 7) + D) ∨
      x ∈ Icc (3 * (n / 8) - D) (3 * (n / 7) + D)) :
    A.card ≤ n / 2 - N + 3 * n / 28 + 2 := by
  have hp := outer_pairs hN hA ha
  have hc : Avoids (A ∩ Icc 1 N) n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  obtain ⟨hl, hu, _⟩ := final_band_rank_count (V := n / 7) (t := n / 7 - n / 8) hd rfl
    (by omega) (by omega) hc hD (by omega) hlocal
  by_cases hh : n / 2 ∈ A
  · have hhalf : Avoids (A ∩ Icc 1 N) (n / 2) := by
      intro B hB hs
      have hb := mem_powerset.mp hB
      have hnot : n / 2 ∉ B := by
        intro h
        have := mem_Icc.mp (mem_inter.mp (hb h)).2
        omega
      apply ha (insert (n / 2) B) (mem_powerset.mpr
        (insert_subset hh (hb.trans inter_subset_left)))
      rw [sum_insert hnot, hs]
      omega
    have := hu hhalf
    omega
  · have hmiss : n / 2 ∈ (Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, le_rfl⟩, hh, by
        rwa [show n - n / 2 = n / 2 by omega]⟩
    have := card_pos.mpr ⟨_, hmiss⟩
    omega

/-- Selecting the endpoint 4n/7 costs a site in the third band
and another in the first two upper sides together with the low terms. -/
theorem final_band_rank_end {A : Finset ℕ} {n D : ℕ}
    (hd : 420 ∣ n) (hD : 1 ≤ D) (hsmall : 10000 * D ≤ n) (ha : Avoids A n)
    (h4 : 4 * n / 7 ∈ A) (hA : A ⊆ Icc 1 (4 * n / 7))
    (hlocal : ∀ x ∈ A ∩ Icc 1 (3 * n / 7 - 1),
      x ∈ Icc 1 D ∨ x ∈ Icc (n / 8 - D) (n / 7 + D) ∨
      x ∈ Icc (2 * (n / 8) - D) (2 * (n / 7) + D) ∨
      x ∈ Icc (3 * (n / 8) - D) (3 * (n / 7) + D)) :
    A.card ≤ n / 2 - 3 * n / 7 + 3 * n / 28 + 2 := by
  let N := 3 * n / 7 - 1
  have hN : n - N - 1 = 4 * n / 7 := by unfold N; omega
  rw [← hN] at hA
  have hp := outer_pairs (by unfold N; omega : 2 * N + 1 ≤ n) hA ha
  have hc : Avoids (A ∩ Icc 1 N) n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have h3 : Avoids (A ∩ Icc 1 N) (3 * (n / 7)) := by
    intro B hB hs
    have hb := mem_powerset.mp hB
    have hnot : 4 * n / 7 ∉ B := by
      intro h
      have := mem_Icc.mp (mem_inter.mp (hb h)).2
      unfold N at this
      omega
    apply ha (insert (4 * n / 7) B) (mem_powerset.mpr
      (insert_subset h4 (hb.trans inter_subset_left)))
    rw [sum_insert hnot, hs]
    omega
  have h := (final_band_rank_count (V := n / 7) (t := n / 7 - n / 8) hd rfl
    (by omega) (by omega) hc hD (by omega) hlocal).2.2
  have he : 3 * (n / 7) - 1 = N := by unfold N; omega
  have := h (by rw [he]; exact inter_subset_right) h3
  unfold N at hp this
  omega

end Erdos361.Reciprocal
