module

public import Erdos361.UpperBound.Anchors.A16.Top
import Erdos361.UpperBound.Anchors.A16.Labels
import Erdos361.UpperBound.General.OrderNine
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Mixed-word ranks in the lower exterior strip at three tenths -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A16

open Shared

private theorem fifth_window_card {S : AddSubmonoid ℕ} {n y T : ℕ} (hn : n ∉ S)
    (hd : 420 ∣ n) (hy : y ∈ S) (hy0 : 0 < y) (hbudget : 5 * T + 1 ≤ n + y) :
    4 * (rowResidues S y T).card ≤ y := by
  classical
  have : NeZero y := ⟨hy0.ne'⟩
  let R := rowResidues S y T
  have hzR : (0 : ZMod y) ∈ R := zero_mem_rowResidues S y T
  have hmiss : (n : ZMod y) ∉ sumFinset (fun _ : Fin 5 => R) := by
    apply wordOmission S n y 5 (fun _ => T) hn hy hy0
    simpa [Finset.sum_const, nsmul_eq_mul] using hbudget
  obtain ⟨e, hey, he0, hpre, -, -, hrank, hcap⟩ :=
    kneserZModQuotient y 5 (fun _ => R) (by decide) (fun _ => ⟨0, hzR⟩)
  have : NeZero e := ⟨he0.ne'⟩
  let A := R.image (ZMod.cast : ZMod y → ZMod e)
  have hzero : (0 : ZMod e) ∈ A := Finset.mem_image.mpr ⟨0, hzR, by simp⟩
  have hnot : ¬ e ∣ 420 := by
    intro he
    have hcnot := mt (hpre (n : ZMod y)).mpr hmiss
    rw [ZMod.cast_natCast hey, (ZMod.natCast_eq_zero_iff n e).mpr (he.trans hd)] at hcnot
    exact hcnot ((OpenMathAgents.mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun _ => hzero, by simp⟩)
  have hA : 5 * A.card ≤ e + 3 := by
    have h := hrank _ hmiss
    change (∑ _ : Fin 5, A.card) + 2 ≤ e + 5 at h
    simp [Finset.sum_const] at h
    omega
  have h4 : 4 * A.card ≤ e := by
    by_cases he : 12 ≤ e
    · omega
    · interval_cases e <;> omega
  have hq : (4 * R.card) * e ≤ y * e := calc
    (4 * R.card) * e = 4 * (R.card * e) := by ring
    _ ≤ 4 * (A.card * y) := Nat.mul_le_mul_left _ (hcap 0)
    _ = (4 * A.card) * y := by ring
    _ ≤ e * y := Nat.mul_le_mul_right y h4
    _ = y * e := by ring
  exact Nat.le_of_mul_le_mul_right hq he0

/-- The fivefold word bounds a last-window occupancy by one quarter of the period. -/
theorem fifth_window {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile l S P a) (hd : ∀ᶠ n in l, 420 ∣ n)
    (hmin : ∀ᶠ n in l, 0 < leastPositive (S n)) (ha : 0 < a) (ht : 0 ≤ t)
    (hbudget : 5 * t ≤ 1 + a) : windowMass P a t ≤ a / 4 := by
  let y := fun n => leastPositive (S n)
  have hy : IsActualPeriod l S y a := Row2.minimumPeriod hP hmin ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, -, hbud, horder, hcard⟩ := inwardTrim l S P y a (fun n => n) 1 5
    (fun _ => t) hP.toIsProfile hy hone (by linarith) (fun _ => ht)
    (by simpa [Finset.sum_const, nsmul_eq_mul] using hbudget)
  have hle : ∀ᶠ n in l, 4 * (((rowResidues (S n) (y n) (T 0 n)).card : ℝ) / n) ≤
      (y n : ℝ) / n := by
    filter_upwards [hbud, hd, hP.omits, hmin, hy.mem] with n hb hdn hnm hy0 hyn
    have hs (i : Fin 5) : T i n = T 0 n :=
      le_antisymm (horder i 0 le_rfl n) (horder 0 i le_rfl n)
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast fifth_window_card hnm hdn hyn hy0 hb)
      (Nat.cast_nonneg n)
  have hlim := le_of_tendsto_of_tendsto ((hcard 0).const_mul 4) hy.tendsto hle
  linarith

private theorem mixedRankCases_small : ∀ (e : Fin 25) (j k : Fin 10),
    ¬ e.val ∣ 420 → 0 < k.val → k.val ≤ j.val → 3 * j.val + k.val ≤ e.val + 2 →
    (614 * j.val + 619 * k.val ≤ 335 * e.val ∧ 11 * (j.val + k.val) ≤ 6 * e.val ∧
        11 * (5 * j.val + 4 * k.val) ≤ 28 * e.val) ∨
      (e.val = 9 ∧ j.val = 3 ∧ k.val = 2) ∨ (e.val = 11 ∧ j.val = 3 ∧ k.val = 3) ∨
      (e.val = 18 ∧ j.val = 5 ∧ k.val = 5) ∨ (e.val = 22 ∧ j.val = 6 ∧ k.val = 6) := by
  decide +kernel

/-- The support and nesting ranks suffice at all three endpoint checks except for four
small quotients. The inequalities are cleared of denominators. -/
theorem mixedRankCases {e j k : ℕ} (hnot : ¬ e ∣ 420) (hk : 0 < k) (hkj : k ≤ j)
    (hcard : 3 * j + k ≤ e + 2) :
    (614 * j + 619 * k ≤ 335 * e ∧ 11 * (j + k) ≤ 6 * e ∧ 11 * (5 * j + 4 * k) ≤ 28 * e) ∨
      (e = 9 ∧ j = 3 ∧ k = 2) ∨ (e = 11 ∧ j = 3 ∧ k = 3) ∨
      (e = 18 ∧ j = 5 ∧ k = 5) ∨ (e = 22 ∧ j = 6 ∧ k = 6) := by
  by_cases he : 25 ≤ e
  · exact Or.inl ⟨by omega, by omega, by omega⟩
  · exact mixedRankCases_small ⟨e, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ hnot hk hkj hcard

private noncomputable def mixedTop (a : ℝ) : ℝ := min (3 / 10) ((1 + 2 * a) / 4)

private theorem mixedRank_score {a : ℝ} {e j k : ℕ} (ha : Row20.anchor / 3 ≤ a)
    (ha' : a ≤ 3 / 28) (he : 8 ≤ e) (hcard : 3 * j + k ≤ e + 2)
    (h₀ : 614 * j + 619 * k ≤ 335 * e) (h₁ : 11 * (j + k) ≤ 6 * e)
    (h₂ : 11 * (5 * j + 4 * k) ≤ 28 * e) :
    ((j : ℝ) * a + (k : ℝ) * (mixedTop a - 2 * a)) / e ≤ 3 / 55 - (3 / 10 - mixedTop a) := by
  have he' : (8 : ℝ) ≤ e := by exact_mod_cast he
  have hcard' : 3 * (j : ℝ) + k ≤ e + 2 := by exact_mod_cast hcard
  have h₀' : 614 * (j : ℝ) + 619 * k ≤ 335 * e := by exact_mod_cast h₀
  have h₁' : 11 * ((j : ℝ) + k) ≤ 6 * e := by exact_mod_cast h₁
  have h₂' : 11 * (5 * (j : ℝ) + 4 * k) ≤ 28 * e := by exact_mod_cast h₂
  have hk' : (0 : ℝ) ≤ k := by positivity
  apply (div_le_iff₀ (show (0 : ℝ) < e by linarith)).mpr
  by_cases hs : a ≤ 1 / 10
  · rw [mixedTop, min_eq_right (show (1 + 2 * a) / 4 ≤ 3 / 10 by linarith)]
    have hlin := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (show (307 / 3080 : ℝ) ≤ a by norm_num [Row20.anchor] at ha; linarith))
      (show (j : ℝ) - 3 * k / 2 - e / 2 ≤ 0 by linarith)
    nlinarith
  · rw [mixedTop, min_eq_left (show (3 / 10 : ℝ) ≤ (1 + 2 * a) / 4 by linarith)]
    by_cases hsign : (j : ℝ) ≤ 2 * k
    · have hlin := mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (show (1 / 10 : ℝ) ≤ a by linarith))
        (sub_nonpos.mpr hsign)
      nlinarith
    · have hlin := mul_nonpos_of_nonneg_of_nonpos
        (show (0 : ℝ) ≤ (j : ℝ) - 2 * k by linarith) (sub_nonpos.mpr ha')
      nlinarith

set_option maxHeartbeats 1000000 in
private theorem mixed_count_or_cap {S : AddSubmonoid ℕ} {n T K p : ℕ} {a η : ℝ}
    (hna : Row20.anchor / 3 ≤ a) (hna' : a ≤ 3 / 28) (hη : 0 ≤ η)
    (hn : n ∉ S) (hd : 420 ∣ n) (hy : leastPositive S ∈ S) (hy0 : 0 < leastPositive S)
    (hyK : leastPositive S ≤ K) (hKT : K ≤ T) (hbudget : 3 * T + K + 1 ≤ n + leastPositive S)
    (hnlarge : 50 ≤ n) (hp : p.Prime) (hpLo : (n : ℝ) / 20 < p)
    (hpHi : (p : ℝ) ≤ 11 * (n : ℝ) / 200)
    (hTlow : (mixedTop a - η) * n ≤ T) (hThi : (T : ℝ) ≤ mixedTop a * n)
    (hK : (K : ℝ) ≤ (mixedTop a - a) * n)
    (hyLo : (a - η) * n ≤ leastPositive S) (hyHi : (leastPositive S : ℝ) ≤ (a + η) * n)
    (hyRough : 99 * (n : ℝ) / 1000 ≤ leastPositive S) :
    ((rowResidues S (leastPositive S) T).card : ℝ) + (semigroupPrefixCard S K : ℝ) ≤
      (3 / 55 - (3 / 10 - mixedTop a) + 2 * η) * n + 300 ∨
      3 * ((rowResidues S (leastPositive S) T).card : ℝ) +
        ((rowResidues S (leastPositive S) K).card : ℝ) ≤ 151 * (leastPositive S : ℝ) / 150 := by
  classical
  let y := leastPositive S
  have : NeZero y := ⟨hy0.ne'⟩
  let W : Fin 4 → ℕ := fun i => if i = 3 then K else T
  let R : Fin 4 → Finset (ZMod y) := fun i => rowResidues S y (W i)
  have hR (i : Fin 4) : (0 : ZMod y) ∈ R i := zero_mem_rowResidues S y (W i)
  have hmiss : (n : ZMod y) ∉ sumFinset R := by
    apply wordOmission S n y 4 W hn hy hy0
    simp [W, Fin.sum_univ_four, y]
    omega
  obtain ⟨e, hey, he0, hpre, _, hpart, hrank, hsize⟩ :=
    kneserZModQuotient y 4 R (by decide) (fun i => ⟨0, hR i⟩)
  have : NeZero e := ⟨he0.ne'⟩
  let A := (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)
  let B := (rowResidues S y K).image (ZMod.cast : ZMod y → ZMod e)
  have hz (i : Fin 4) : (0 : ZMod e) ∈ (R i).image (ZMod.cast : ZMod y → ZMod e) :=
    Finset.mem_image.mpr ⟨0, hR i, by simp⟩
  have hzA : (0 : ZMod e) ∈ A := hz 0
  have hzB : (0 : ZMod e) ∈ B := hz 3
  have hmiss' := mt (hpre (n : ZMod y)).mpr hmiss
  rw [ZMod.cast_natCast hey] at hmiss'
  have hnd : ¬ e ∣ n := by
    intro hdvd
    rw [(ZMod.natCast_eq_zero_iff n e).mpr hdvd] at hmiss'
    exact hmiss' ((OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, hz, by simp⟩)
  have hnot : ¬ e ∣ 420 := fun h => hnd (h.trans hd)
  have he8 : 8 ≤ e := by
    by_contra! he
    interval_cases e <;> omega
  have hAB : B ⊆ A := by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr'
    rw [ZMod.cast_natCast hey]
    obtain ⟨hzK, hzS⟩ : z ≤ K ∧ z ∈ S := by simpa [Finset.mem_filter] using hz
    exact mem_cast_prefix hey (hzK.trans hKT) hzS
  have hsumword : sumFinset (fun i => (R i).image (ZMod.cast : ZMod y → ZMod e)) =
      A + A + A + B := by
    change 0 + A + A + A + B = A + A + A + B
    simp
  have hword : (n : ZMod e) ∉ A + A + A + B := hsumword ▸ hmiss'
  have hcard : 3 * A.card + B.card ≤ e + 2 := by
    have h := hrank _ hmiss
    rw [Fin.sum_univ_four] at h
    change A.card + A.card + A.card + B.card + 2 ≤ e + 4 at h
    omega
  have hsizeA : (rowResidues S y T).card * e ≤ A.card * y := hsize 0
  have hsizeB : (rowResidues S y K).card * e ≤ B.card * y := hsize 3
  by_cases he300 : 300 ≤ e
  · right
    have hm : (150 * (3 * (rowResidues S y T).card + (rowResidues S y K).card)) * e ≤
        (151 * y) * e := calc
      _ ≤ (150 * (3 * A.card + B.card)) * y := by
        nlinarith [Nat.mul_le_mul_left 450 hsizeA, Nat.mul_le_mul_left 150 hsizeB]
      _ ≤ (151 * e) * y := Nat.mul_le_mul_right y (by omega)
      _ = (151 * y) * e := by ring
    have hM : (150 : ℝ) * (3 * (rowResidues S y T).card + (rowResidues S y K).card) ≤ 151 * y := by
      exact_mod_cast Nat.le_of_mul_le_mul_right hm he0
    change 3 * ((rowResidues S y T).card : ℝ) + ((rowResidues S y K).card : ℝ) ≤ 151 * (y : ℝ) / 150
    linarith
  · left
    have hAprefix : ∀ z : ℕ, 1 ≤ z → z ≤ T → z ∈ S → (z : ZMod e) ∈ A :=
      fun z _ hzT hzS => mem_cast_prefix hey hzT hzS
    have hBprefix : ∀ z : ℕ, 1 ≤ z → z ≤ K → z ∈ S → (z : ZMod e) ∈ B :=
      fun z _ hzK hzS => mem_cast_prefix hey hzK hzS
    have he' : (0 : ℝ) < e := by exact_mod_cast he0
    have hAc : (A.card : ℝ) ≤ e := by
      exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card e)
    have hBc : (B.card : ℝ) ≤ e := by
      exact_mod_cast (Finset.card_le_univ B).trans_eq (ZMod.card e)
    have hn' : (0 : ℝ) ≤ n := by positivity
    have htC : mixedTop a ≤ 3 / 10 := min_le_left _ _
    have hTrough : (T : ℝ) ≤ (3 / 10 : ℝ) * n :=
      hThi.trans (mul_le_mul_of_nonneg_right htC hn')
    have htrough : (1847 / 6160 : ℝ) ≤ mixedTop a := by
      have h₀ : (307 / 3080 : ℝ) ≤ a := by norm_num [Row20.anchor] at hna; linarith
      exact le_min (by norm_num) (by linarith)
    have hEvenEx (heven : Even e) (hexc : e + 2 = 4 * A.card) (hrEq : A.card = B.card) : False := by
      have hEq : B = A := Finset.eq_of_subset_of_card_le hAB hrEq.le
      have hsum : A + A + A + B = (A + A) + (A + A) := by rw [hEq]; simp [add_assoc]
      have hhalf := (halfWordZMod e n (A + A) (hsum ▸ hword)).2
        heven (even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hd))
      have hh := (hpart 2 (by decide) (by decide)).2
      change (∑ _ : Fin 2, A.card) ≤ (0 + A + A : Finset (ZMod e)).card + (2 - 1) at hh
      simp at hh
      omega
    rcases mixedRankCases hnot (Finset.card_pos.mpr ⟨0, hzB⟩) (Finset.card_le_card hAB) hcard with
      ⟨h0, h1, h2⟩ | ⟨rfl, hA3, -⟩ | ⟨rfl, hA3, -⟩ | ⟨rfl, hA5, hB5⟩ | ⟨rfl, hA6, hB6⟩
    · have hbound := mixedRank_score hna hna' he8 hcard h0 h1 h2
      have hsz : ((rowResidues S y T).card : ℝ) ≤ (A.card : ℝ) * y / e :=
        (le_div_iff₀ he').mpr (by exact_mod_cast hsizeA)
      have hsum := Finset.sum_le_sum (s := B)
        (fun r _ => labelCard_le_width (r := r) he0 hyK)
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← prefixCard_eq_sum_labels B hBprefix] at hsum
      have hpTop := mul_le_mul_of_nonneg_left hyHi (show (0 : ℝ) ≤ A.card by positivity)
      have hpBot := mul_le_mul_of_nonneg_left
        (show (K : ℝ) - y ≤ (mixedTop a - 2 * a + η) * n by dsimp [y]; linarith)
        (show (0 : ℝ) ≤ B.card by positivity)
      have hAη := mul_le_mul_of_nonneg_right hAc (mul_nonneg hη hn')
      have hBη := mul_le_mul_of_nonneg_right hBc (mul_nonneg hη hn')
      have hB300 : (B.card : ℝ) ≤ 300 := hBc.trans (by exact_mod_cast (show e ≤ 300 by omega))
      have hBe := mul_le_mul_of_nonneg_right hB300 he'.le
      have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ he').mp hbound) hn'
      have hpSum : (semigroupPrefixCard S K : ℝ) * e ≤ (B.card : ℝ) * ((K : ℝ) - y + e) := calc
        _ ≤ (B.card : ℝ) * (((K : ℝ) - y) / e + 1) * e :=
          mul_le_mul_of_nonneg_right hsum he'.le
        _ = _ := by field_simp
      have hsz' := (le_div_iff₀ he').mp hsz
      apply le_of_mul_le_mul_right _ he'
      dsimp [y] at *
      nlinarith only [hAη, hBη, hBe, hpTop, hpBot, hm, hpSum, hsz']
    · have hn3 := ((by decide : 3 ∣ 420).trans hd)
      have hval : n % 9 = 3 ∨ n % 9 = 6 := by omega
      have htarget : (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
        rcases hval with h | h
        · exact Or.inl (ZMod.val_injective 9 (by rwa [ZMod.val_natCast, show (3 : ZMod 9).val = 3 by decide]))
        · exact Or.inr (ZMod.val_injective 9 (by rwa [ZMod.val_natCast, show (6 : ZMod 9).val = 6 by decide]))
      have h9 := orderNineTripleMem A hzA hA3
      have h9' : (n : ZMod 9) ∈ A + A + A := by
        rcases htarget with h | h
        · rw [h]
          exact h9.1
        · rw [h]
          exact h9.2
      exact (hword (Finset.mem_add.mpr ⟨n, h9', 0, hzB, by simp⟩)).elim
    · have hyT : y ≤ T := hyK.trans hKT
      have hspan : (T : ℝ) - y ≤ 201 * (n : ℝ) / 1000 := by dsimp [y]; linarith
      have hpref := threeLabels_card_le hp hn hnlarge hyT
        (by exact_mod_cast (show ((T - y : ℕ) : ℝ) < 11 * p by rw [Nat.cast_sub hyT]; linarith))
        (by exact_mod_cast (show (5 : ℝ) * T < n + 11 * p by linarith))
        (by exact_mod_cast (show (n : ℝ) < 5 * (leastPositive S : ℝ) + 11 * p by linarith))
        hA3 hAprefix (fun r hr => nonempty_label_of_mem_cast_prefix hey hyT hy0 hy hr)
      have hcount := card_rowResidues_add (y := y) (T := T) hy hy0
      rw [ite_eq_right (not_lt_of_ge hyT), Nat.add_zero] at hcount
      have hreal : ((rowResidues S y T).card : ℝ) + (semigroupPrefixCard S (T-y) : ℝ) =
          (semigroupPrefixCard S T : ℝ) := by exact_mod_cast hcount
      have hrestore : (semigroupPrefixCard S K : ℝ) ≤ (semigroupPrefixCard S (T-y) : ℝ) + 2 * η * n := by
        by_cases hle : K ≤ T - y
        · have hmono : (semigroupPrefixCard S K : ℝ) ≤ semigroupPrefixCard S (T-y) := by
            exact_mod_cast semigroupPrefixCard_mono S hle
          linarith [mul_nonneg hη hn']
        · have hc := semigroupPrefixCard_le_add S (le_of_not_ge hle)
          have hc' : (semigroupPrefixCard S K : ℝ) ≤
              (semigroupPrefixCard S (T-y) : ℝ) + ((K - (T-y) : ℕ) : ℝ) := by exact_mod_cast hc
          rw [Nat.cast_sub (le_of_not_ge hle), Nat.cast_sub hyT] at hc'
          dsimp [y] at *
          linarith
      dsimp [y] at *
      nlinarith [mul_le_mul_of_nonneg_right htrough hn']
    · exact (hEvenEx (by decide) (by omega) (by omega)).elim
    · exact (hEvenEx (by decide) (by omega) (by omega)).elim

/-- The mixed fourth word and the short fivefold window replace the doubled gate on
the closed interval from `anchor / 3` to `3 / 28` at the three-tenths cutoff. -/
theorem lowerExterior : ScaledPrefixBound 420 (3 / 10) (3 / 55) (Row20.anchor / 3) (3 / 28) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha ha' hex
  have haLo : (307 / 3080 : ℝ) ≤ a := by norm_num [Row20.anchor] at ha; linarith
  have ha0 : 0 < a := by linarith
  let t := mixedTop a
  let u := t - a
  let y := fun n => leastPositive (S n)
  have hy : IsActualPeriod U S y a := leastPositive_actualPeriod hP ha0
  have htlo : (1847 / 6160 : ℝ) ≤ t := le_min (by norm_num) (by linarith)
  have htC : t ≤ 3 / 10 := min_le_left _ _
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hut : u ≤ t := by dsimp [u]; linarith
  have hfive := fifth_window hP (hS.mono fun _ n => n.1) (hS.mono fun _ n => n.2) ha0 hu0
    (show 5 * u ≤ 1 + a by dsimp [u]; linarith)
  have hclip := profile_sub_le hP.toIsProfile htC
  have hlarge : 3 / 55 - (3 / 10 - t) < P t := by linarith
  let η := (P t - (3 / 55 - (3 / 10 - t))) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  let cutoff : Fin 4 → ℝ := fun i => if i = 3 then u else t
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, hTle, hTlim, hbud, horder, hRlim⟩ := inwardTrim U S P y a (fun n => n) 1 4
    cutoff hP.toIsProfile hy hone (by linarith) (fun i => by
      dsimp [cutoff]
      split <;> linarith)
    (by
      have hb : t ≤ (1 + 2 * a) / 4 := min_le_right _ _
      simp [cutoff, Fin.sum_univ_four, u]
      linarith)
  have hlimT : Tendsto (fun n => (T 0 n : ℝ) / n) U (𝓝 t) := by simpa [cutoff] using hTlim 0
  have hlimK : Tendsto (fun n => (T 3 n : ℝ) / n) U (𝓝 u) := by simpa [cutoff] using hTlim 3
  have hR0 : Tendsto (fun n => ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) / n) U
      (𝓝 (windowMass P a t)) := by simpa [cutoff] using hRlim 0
  have hR3 : Tendsto (fun n => ((rowResidues (S n) (y n) (T 3 n)).card : ℝ) / n) U
      (𝓝 (windowMass P a u)) := by simpa [cutoff] using hRlim 3
  obtain ⟨X₀, hX₀⟩ := shortIntervalPrimes (1 / 10) (by norm_num)
  have hX : ∀ᶠ n : ℕ in (U : Filter ℕ), X₀ ≤ (n : ℝ) / 20 := by
    have h : ∀ᶠ n : ℕ in (U : Filter ℕ), 20 * X₀ ≤ (n : ℝ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left hP.le_atTop)
      (eventually_ge_atTop (20 * X₀))
    exact h.mono fun n hn => by linarith
  have hyl := hy.tendsto.eventually (le_mem_nhds (show a - η < a by linarith))
  have hyh := hy.tendsto.eventually (Iic_mem_nhds (show a < a + η by linarith))
  have hyR := hy.tendsto.eventually (le_mem_nhds (show (99 / 1000 : ℝ) < a by linarith))
  have hTl := hlimT.eventually (le_mem_nhds (show t - η < t by linarith))
  have hyK := (hy.tendsto.sub hlimK).eventually
    (Iic_mem_nhds (show a - u < (0 : ℝ) by dsimp [u]; linarith))
  have hcases : ∀ᶠ n : ℕ in (U : Filter ℕ),
      ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) + (semigroupPrefixCard (S n) (T 3 n) : ℝ) ≤
        (3 / 55 - (3 / 10 - t) + 2 * η) * n + 300 ∨
        3 * ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) +
          ((rowResidues (S n) (y n) (T 3 n)).card : ℝ) ≤ 151 * (y n : ℝ) / 150 := by
    filter_upwards [hP.omits, hS, hy.mem, hbud, hX, hyl, hyh, hyR, hTl, hyK,
      hP.le_atTop (eventually_ge_atTop 50)] with n hn hd hym hb hnX hyl' hyh' hyR' hTl' hyK' h50
    obtain ⟨p, hp, hpLo, hpHi⟩ := hX₀ _ hnX
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hyKn : y n ≤ T 3 n := by
      exact_mod_cast ((div_le_div_iff_of_pos_right hn').mp (sub_nonpos.mp (Set.mem_Iic.mp hyK')))
    have hKT := horder 3 0 (by simpa [cutoff] using hut) n
    have hT1 : T 1 n = T 0 n := le_antisymm (horder 1 0 (by simp [cutoff]) n)
      (horder 0 1 (by simp [cutoff]) n)
    have hT2 : T 2 n = T 0 n := le_antisymm (horder 2 0 (by simp [cutoff]) n)
      (horder 0 2 (by simp [cutoff]) n)
    rw [Fin.sum_univ_four, hT1, hT2] at hb
    have hb' : 3 * T 0 n + T 3 n + 1 ≤ n + y n := by omega
    exact mixed_count_or_cap ha ha' hη.le hn hd.1 hym hd.2 hyKn hKT hb' h50 hp hpLo
      (by linarith) ((le_div_iff₀ hn').mp hTl') (by simpa [cutoff, t] using hTle 0 n)
      (by simpa [cutoff, u, t] using hTle 3 n) ((le_div_iff₀ hn').mp hyl')
      ((div_le_iff₀ hn').mp (Set.mem_Iic.mp hyh')) (by have h := (le_div_iff₀ hn').mp hyR'; linarith)
  rcases Ultrafilter.eventually_or.mp hcases with hpacked | hwindow
  · have hpK := profileAlongCutoffs U S P hP.toIsProfile (T 3) u hlimK
    have hlim := le_of_tendsto_of_tendsto (hR0.add hpK)
      ((tendsto_const_nhds (x := 3 / 55 - (3 / 10 - t) + 2 * η)).add
        ((tendsto_const_div_atTop_nhds_zero_nat (300 : ℝ)).mono_left hP.le_atTop))
      (by
        filter_upwards [hpacked, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        rw [← add_div]
        apply (div_le_iff₀ hn').mpr
        calc
          _ ≤ (3 / 55 - (3 / 10 - t) + 2 * η) * n + 300 := hn
          _ = (3 / 55 - (3 / 10 - t) + 2 * η + 300 / (n : ℝ)) * n := by field_simp)
    rw [windowMass, show t - a = u by rfl] at hlim
    dsimp [η] at hlim
    linarith
  · have hlim := le_of_tendsto_of_tendsto ((hR0.const_mul 3).add hR3)
      (hy.tendsto.const_mul (151 / 150 : ℝ))
      (by
        filter_upwards [hwindow, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        rw [← mul_div_assoc, ← add_div]
        apply (div_le_iff₀ hn').mpr
        calc
          _ ≤ 151 * (y n : ℝ) / 150 := hn
          _ = (151 / 150) * ((y n : ℝ) / n) * n := by field_simp)
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    unfold windowMass at hlim hfive
    change 3 * (P t - P u) + (P u - P (u - a)) ≤ _ at hlim
    by_cases haT : a ≤ 1 / 10
    · have hteq : t = (1 + 2 * a) / 4 := min_eq_right (by linarith)
      have hp := profile_sub_le hP.toIsProfile (show a ≤ u - a by dsimp [u]; linarith)
      rw [hzero a le_rfl] at hp
      dsimp [u] at hlim hfive hp
      linarith
    · have hteq : t = 3 / 10 := min_eq_left (by linarith)
      have hp := hzero (u - a) (by dsimp [u]; linarith)
      rw [hp] at hlim hfive
      linarith

end Erdos361.A16
