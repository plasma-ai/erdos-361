module

public import Erdos361.Exact.FifthsBandRank
import Erdos361.Exact.FifthsShape
import all Erdos361.Exact.FifthsLower
import all Erdos361.Exact.FifthsLowerWindow

/-!
# The truncated second band below two fifths

The last band stops at the prescribed cutoff. Its shorter upper
side contributes at most its length. The other three sides and
the low terms obey the same rank inequalities as at two fifths.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- With four missing sites at the top of the second band, the
construction can include the three low terms 1, 2 and 3. -/
theorem fifth_rise_lower {n N : ℕ} (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hl : 3 * n ≤ 8 * N) (hu : 5 * N + 20 ≤ 2 * n) :
    N - 3 * n / 10 + 5 ≤ intervalMaximumSize N n := by
  obtain ⟨t, rfl⟩ := (by decide : 30 ∣ 420).trans hd
  have ha := fifths_short_avoids (t := t) (N := N) (e := 1) (by omega) le_rfl (by omega)
  have := fifths_count (N := N) (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) ha
  omega

/-- The witness at three fifths fits every reflected interval here. -/
theorem fifth_rise_lower_high {n N : ℕ} (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (_hl : 3 * n ≤ 8 * N) (hu : 5 * N + 20 ≤ 2 * n) :
    n / 5 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have hw := (fifths_lower ((by decide : 30 ∣ 420).trans hd) (by omega)).2
  refine hw.trans (intervalMaximumSize_le ?_)
  intro A hA ha
  exact le_intervalMaximumSize (hA.trans (Icc_subset_Icc le_rfl (by omega))) ha

/-- The two lower sides gain at most two sites. The upper side of
the first band together with the low terms gains at most three. -/
theorem fifth_rise_low {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hl : 3 * n ≤ 8 * N) (hu : 5 * N + 20 ≤ 2 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n) (hs : N - 3 * n / 10 ≤ A.card)
    (hh : 10 ^ 20 * (Ioc (n / 6) (n / 5) \ A).card ≤ n) :
    A.card ≤ N - 3 * n / 10 + 5 := by
  let U := n / 6
  let V := n / 5
  let t := V - U
  let D := n / 100000
  have hU : 6 * U = n := by unfold U; omega
  have hV : 5 * V = n := by unfold V; omega
  have hw : U + t = V := by unfold t; omega
  have hD : 1200 ≤ D := by unfold D; omega
  have ht : 100 * D ≤ t := by unfold D; omega
  have hlocal := fifths_band_local (D := D) (by omega) hA
    (by unfold D; omega) ha hD (by unfold D; omega)
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (U - D) (U + t / 2)
  let Y := A ∩ Icc (2 * U - D) (2 * U + t / 2)
  let R := A ∩ Ioc (U + t / 2) (V + D)
  let S := A ∩ Ioc (2 * U + t / 2) N
  have hsub : A ⊆ E ∪ X ∪ Y ∪ R ∪ S := by
    intro x hx
    have h := hlocal x hx
    have hxN := (mem_Icc.mp (hA hx)).2
    simp only [mem_Icc] at h
    simp only [E, X, Y, R, S, mem_union, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    unfold U V
    omega
  have hcard : A.card ≤ E.card + X.card + Y.card + R.card + S.card := by
    refine (card_le_card hsub).trans ?_
    iterate 4 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  have hS := card_le_card (show S ⊆ Ioc (2 * U + t / 2) N from inter_subset_right)
  rw [Nat.card_Ioc] at hS
  have hpieces : 2 ≤ X.card ∧ 2 ≤ Y.card ∧ 5 ≤ R.card ∧ 2 ≤ S.card := by
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    have hx := card_le_card (show X ⊆ Icc (U - D) (U + t / 2) from inter_subset_right)
    have hy := card_le_card (show Y ⊆ Icc (2 * U - D) (2 * U + t / 2) from inter_subset_right)
    have hr := card_le_card (show R ⊆ Ioc (U + t / 2) (V + D) from inter_subset_right)
    simp only [Nat.card_Icc, Nat.card_Ioc] at he hx hy hr
    omega
  obtain ⟨hx, hy, hr, hs⟩ := hpieces
  have hleft := (fifths_band_left (X := X) (Y := Y) hU hV hw ha (by omega) ht
    Subset.rfl Subset.rfl hx hy).1
  have htop : S ⊆ A ∩ Ioc (2 * U + t / 2) (2 * V + D) :=
    inter_subset_inter (Subset.refl _) (Ioc_subset_Ioc le_rfl (by omega))
  have hright := (fifths_band_right (E := E) (X := R) hU hV hw ha (by omega) ht
    Subset.rfl Subset.rfl htop hr hs).2.1
  omega

end Erdos361.Reciprocal
