module

public import Erdos361.Reciprocal.LevGrowth
import Matijasevick361.Covering
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Delete the zero summands of a padded representation and scale the remaining terms. -/
theorem exists_list_of_repeated_sum {A B : Finset ℕ} {d h t : ℕ}
    (hs : HasRepeatedSum B h t) (hb : ∀ x ∈ B, x ≠ 0 → d * x ∈ A) :
    ∃ xs : List ℕ, xs.length ≤ h ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = d * t := by
  obtain ⟨xs, hlength, hmem, hsum⟩ := hs
  let ys := xs.filter (· != 0)
  have hkeep (l : List ℕ) : (l.filter (· != 0)).sum = l.sum := by
    induction l with
    | nil => rfl
    | cons x l ih => by_cases hx : x = 0 <;> simp [hx, ih]
  have hscale (l : List ℕ) : (l.map (d * ·)).sum = d * l.sum := by
    induction l with
    | nil => simp
    | cons x l ih => simp [ih, Nat.mul_add]
  refine ⟨ys.map (d * ·), ?_, ?_, ?_⟩
  · rw [List.length_map, ← hlength]
    exact List.length_filter_le (· != 0) xs
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hx, hxzero⟩ := List.mem_filter.mp hx
    exact hb x (hmem x hx) (by simpa using hxzero)
  · calc
      (ys.map (d * ·)).sum = d * ys.sum := hscale ys
      _ = d * t := by simp [ys, hkeep, hsum]

-- The unsaturated increments are j * m + 1 for 1 ≤ j ≤ κ.
private theorem double_card_before_threshold {c : ℕ → ℕ} {L m κ : ℕ}
    (hzero : c 0 = 1) (hsmall : κ * m < L)
    (hgrowth : ∀ j, c j + min L ((j + 1) * m + 1) ≤ c (j + 1))
    (j : ℕ) (hj : j ≤ κ) : 2 + j * ((j + 1) * m + 2) ≤ 2 * c j := by
  induction j with
  | zero => simp [hzero]
  | succ j ih =>
    have hstep := hgrowth j
    have hjm := Nat.mul_le_mul_right m hj
    rw [min_eq_right (by omega)] at hstep
    have hind := ih (by omega)
    have hsum : (j + 1) * ((j + 1 + 1) * m + 2) =
        j * ((j + 1) * m + 2) + 2 * ((j + 1) * m + 1) := by ring
    rw [hsum]
    omega

-- At κ the average growth already gives half the interval, with enough
-- extra terms for the closed endpoints. Subsequent growth has slope L.
private theorem double_card_after_threshold {c : ℕ → ℕ} {L m κ : ℕ}
    (hzero : c 0 = 1) (hsmall : κ * m < L) (hlarge : L ≤ (κ + 1) * m)
    (hgrowth : ∀ j, c j + min L ((j + 1) * m + 1) ≤ c (j + 1))
    (j : ℕ) (hj : κ ≤ j) : 2 * (j * L + 1) ≤ 2 * c j + κ * L := by
  induction j, hj using Nat.le_induction with
  | base =>
    have hcount := double_card_before_threshold hzero hsmall hgrowth κ le_rfl
    have hprod := Nat.mul_le_mul_left κ hlarge
    rw [Nat.mul_add] at hcount
    omega
  | succ j hj ih =>
    have hstep := hgrowth j
    have hjm := Nat.mul_le_mul_right m (show κ + 1 ≤ j + 1 by omega)
    rw [min_eq_left (by omega)] at hstep
    rw [Nat.add_mul j 1 L, Nat.one_mul]
    omega

-- Each element x of C gives a distinct candidate t - x in the second interval.
private theorem exists_complementary_pair {C D : Finset ℕ} {a b t : ℕ}
    (hC : C ⊆ Finset.Icc 0 a) (hD : D ⊆ Finset.Icc 0 b)
    (ha : a ≤ t) (hb : t ≤ b) (hcount : b + 1 < C.card + D.card) :
    ∃ x ∈ C, ∃ y ∈ D, x + y = t := by
  by_contra! hnone
  have hle (x : ℕ) (hx : x ∈ C) : x ≤ t := (Finset.mem_Icc.mp (hC hx)).2.trans ha
  have hinject : C.card ≤ (Finset.Icc 0 b \ D).card := by
    apply Finset.card_le_card_of_injOn (t - ·)
    · intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
      · exact (Nat.sub_le _ _).trans hb
      · have hxle := hle x hx
        exact fun hy => hnone x hx (t - x) hy (by omega : x + (t - x) = t)
    · intro x hx y hy hxy
      have hxle := hle x hx
      have hyle := hle y hy
      change t - x = t - y at hxy
      omega
  have hholes : (Finset.Icc 0 b \ D).card + D.card = b + 1 := by
    simpa using Finset.card_sdiff_add_card_eq_card hD
  omega

/-- Lev's growth bound forces a middle interval in the repeated sumset.

Split the `h` summands at `κ = (L - 1) / (B.card - 2)`. The two sumsets
miss at most `κ * L` integers in total, and there are `κ * L + 1` candidates
in the first interval for the first part of the sum. -/
private theorem lev_middle_of_growth {B : Finset ℕ} {L r h t : ℕ}
    (hbounded : B ⊆ Finset.Icc 0 L) (hcard : 3 ≤ B.card)
    (hgrowth : ∀ j, (repeatedSumset B j).card + min L ((j + 1) * (B.card - 2) + 1) ≤
      (repeatedSumset B (j + 1)).card)
    (hdensity : L - 1 < (r + 1) * (B.card - 2)) (hlength : 2 * r ≤ h)
    (hlower : r * L ≤ t) (hupper : t + r * L ≤ h * L) : HasRepeatedSum B h t := by
  let m := B.card - 2
  let κ := (L - 1) / m
  have hm : 0 < m := by dsimp [m]; omega
  have hL : 0 < L := by
    have hinterval : B.card ≤ L + 1 := by simpa using Finset.card_le_card hbounded
    omega
  have hκsmall : κ * m < L := by
    have h := Nat.div_mul_le_self (L - 1) m
    change κ * m ≤ L - 1 at h
    omega
  have hκlarge : L ≤ (κ + 1) * m := by
    have h := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self κ)
    change L - 1 < (κ + 1) * m at h
    omega
  have hκr : κ ≤ r := by
    have h := (Nat.div_lt_iff_lt_mul hm).mpr hdensity
    omega
  have hsplit : (h - κ) * L + κ * L = h * L := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : κ ≤ h)]
  have hκL := Nat.mul_le_mul_right L hκr
  have hcount (j : ℕ) (hj : κ ≤ j) :
      2 * (j * L + 1) ≤ 2 * (repeatedSumset B j).card + κ * L := by
    apply double_card_after_threshold (c := fun i => (repeatedSumset B i).card)
      (m := m) ?_ hκsmall hκlarge hgrowth j hj
    simp
  have hfirst := hcount κ le_rfl
  have hsecond := hcount (h - κ) (by omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_complementary_pair
    (repeatedSumset_subset_Icc hbounded κ) (repeatedSumset_subset_Icc hbounded (h - κ))
    (t := t) (by omega) (by omega) (by omega)
  apply mem_repeatedSumset.mp
  change t ∈ h • B
  rw [← Nat.add_sub_of_le (show κ ≤ h by omega), add_nsmul]
  exact Finset.mem_add.mpr ⟨x, hx, y, hy, hxy⟩

/-- The closed middle interval from Lev's sumset theorem
(https://doi.org/10.1006/jnth.1997.2012), with endpoints rounded inward to
the multiples `r * L` and `(h - r) * L`. -/
theorem lev_middle_interval {B : Finset ℕ} {L r h t : ℕ}
    (hzero : 0 ∈ B) (htop : L ∈ B) (hbounded : B ⊆ Finset.Icc 0 L)
    (hgcd : B.gcd id = 1) (hcard : 3 ≤ B.card)
    (hdensity : L - 1 < (r + 1) * (B.card - 2)) (hlength : 2 * r ≤ h)
    (hlower : r * L ≤ t) (hupper : t + r * L ≤ h * L) : HasRepeatedSum B h t := by
  by_cases hdense : L ≤ 2 * B.card - 4
  · have hcardle : B.card ≤ L + 1 := by simpa using Finset.card_le_card hbounded
    have hr : 1 ≤ r := by
      by_contra! hr
      have hrzero : r = 0 := by omega
      simp [hrzero] at hdensity
      omega
    have hmargin : 2 * L + 2 - 2 * B.card ≤ r * L := calc
      _ ≤ L := by omega
      _ ≤ r * L := by simpa using Nat.mul_le_mul_right L hr
    obtain ⟨f, hmem, hsum⟩ :=
      Erdos361Covering.lemma2_dense B L hbounded hzero htop hcard hdense h (by omega)
        t (by omega) (by omega)
    exact ⟨List.ofFn f, by simp, List.forall_mem_ofFn_iff.mpr hmem,
      (Fin.sum_ofFn f).trans hsum⟩
  · exact lev_middle_of_growth hbounded hcard (lev_growth hzero htop hbounded hgcd hcard)
      hdensity hlength hlower hupper

end Erdos361.Reciprocal
