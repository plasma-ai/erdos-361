module

public import Erdos361.UpperBound.MiddleGamma
public import Erdos361.UpperBound.MiddleThreshold
public import Erdos361.UpperBound.GoodCoreTransfer
public import Erdos361.Reciprocal.Normalization
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The affine middle cutoff bound on multiples of twelve -/

@[expose] public section

namespace Erdos361

private theorem twelve_margin {d L κ m E n : ℕ} (hd : 0 < d) (hdiv : d ∣ n)
    (hLE : d * L ≤ E) (h3 : 3 * E ≤ n) (hk : κ ≤ 4) (hlarge : L ≤ (κ + 1) * m)
    (hdense : 8 * E + 23 < 20 * (m + 1) + n) :
    2 * (κ * L) ≤ n / d + κ * ((κ + 1) * m + 2) := by
  by_cases hκ : κ ≤ 3
  · have hlo : κ * L ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr
      (calc
        κ * L * d = κ * (d * L) := by ac_rfl
        _ ≤ 3 * E := Nat.mul_le_mul hκ hLE
        _ ≤ n := h3)
    have hhi := Nat.mul_le_mul_left κ (show L ≤ (κ + 1) * m + 2 by omega)
    omega
  · have heq : κ = 4 := by omega
    subst κ
    have hm : m ≤ d * m := Nat.le_mul_of_pos_left m hd
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d * (2 * (4 * L)) = 8 * (d * L) := by ring
      _ ≤ n + 20 * (d * m) + 8 * d := by omega
      _ = (n / d) * d + 20 * (d * m) + 8 * d := by rw [Nat.div_mul_cancel hdiv]
      _ = d * (n / d + 4 * ((4 + 1) * m + 2)) := by ring

/-- The finite numerator bound on a set in a submonoid omitting n. -/
private theorem twelve_card_bound {A : Finset ℕ} {S : AddSubmonoid ℕ} {E n : ℕ}
    (hdiv : 12 ∣ n) (hquarter : n ≤ 4 * E + 3) (hthird : 3 * E ≤ n)
    (hA : A ⊆ Finset.Icc 1 E) (hS : ∀ x ∈ A, x ∈ S) (hmiss : n ∉ S) :
    20 * A.card + n ≤ 8 * E + 23 := by
  by_contra! hbig
  have hcard : 2 ≤ A.card := by omega
  obtain ⟨d, L, B, hd, hdcount, _, hLE, hzero, htop, hbounded, hgcd, hBcard, hscale⟩ :=
    Reciprocal.exists_gcd_normalization hA hcard
  let m := B.card - 2
  have hcard' : m + 1 = A.card := by dsimp [m]; omega
  have hdense : E < 5 * m := by omega
  have hdlt : d < 5 := by
    by_contra! hge
    have hmul := (Nat.le_div_iff_mul_le hd).mp hdcount
    have hfive := Nat.mul_le_mul_left A.card hge
    omega
  have hdn : d ∣ n := by
    apply dvd_trans _ hdiv
    interval_cases d <;> decide
  let κ := (L - 1) / m
  have hm : 0 < m := by omega
  have hL' : L ≤ d * L := Nat.le_mul_of_pos_left _ hd
  have hL : 0 < L := by
    have hcardL := Finset.card_le_card hbounded
    simp only [Nat.card_Icc, Nat.sub_zero] at hcardL
    omega
  have hsmall : κ * m < L := (Nat.div_mul_le_self (L - 1) m).trans_lt (by omega)
  have hlarge : L ≤ (κ + 1) * m := by
    have : L - 1 < (κ + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self κ)
    omega
  have hκ : κ ≤ 4 := by
    have hκlt := (Nat.div_lt_iff_lt_mul hm).mpr
      (show L - 1 < 5 * m by omega)
    omega
  have hmargin : 2 * (κ * L) ≤ n / d + κ * ((κ + 1) * m + 2) :=
    twelve_margin hd hdn hLE hthird hκ hlarge (by omega)
  let f : ℕ →+ ℕ :=
    { toFun := fun x => d * x
      map_zero' := Nat.mul_zero d
      map_add' := Nat.mul_add d }
  let T := S.comap f
  have hB : ∀ x ∈ B, x ∈ T := by
    intro x hx
    change d * x ∈ S
    by_cases h : x = 0
    · simp [h]
    · exact hS _ (hscale x hx h)
  have hmem : d * (n / d) ∈ S := Reciprocal.mem_submonoid_of_lev_growth
    (S := T) hzero htop hbounded hgcd (by omega) hB hsmall hlarge hmargin
  exact hmiss ((Nat.mul_div_cancel' hdn) ▸ hmem)

/-- A finite bound on the repetition maximum in the affine part of the twelve-divisibility row. -/
theorem repetitionMaximum_twelve_affine {E n : ℕ} (hdiv : 12 ∣ n)
    (hquarter : n ≤ 4 * E + 3) (hthird : 3 * E ≤ n) :
    20 * repetitionMaximum E n + n ≤ 8 * E + 23 := by
  classical
  have hmax : repetitionMaximum E n ≤ (8 * E + 23 - n) / 20 := by
    apply Finset.sup_le
    intro A hA
    obtain ⟨hAE, hmiss⟩ := Finset.mem_filter.mp hA
    have hbound := twelve_card_bound hdiv hquarter hthird (Finset.mem_powerset.mp hAE)
      (S := AddSubmonoid.closure (A : Set ℕ)) (fun _ hx => AddSubmonoid.subset_closure hx) hmiss
    omega
  omega

/-- The affine bound for targets divisible by twelve on the closed interval [1/4, 1/3]. -/
theorem middleThreshold_twelve_affine {s : ℝ} (hlo : 1 / 4 ≤ s) (hhi : s ≤ 1 / 3) :
    MiddleThreshold 12 s ((2 * s - 1 / 4) / 5) := by
  intro ε hε
  obtain ⟨N, hN, htransfer⟩ :=
    intervalMaximumSize_le_repetitionMaximum_eventually (ε / 2) (by linarith)
  obtain ⟨B, hB⟩ := exists_nat_gt (3 / ε)
  refine ⟨max N B, fun n hn hdiv => ?_⟩
  have hnN := (le_max_left N B).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hnN
  have hBn : (B : ℝ) ≤ n := by exact_mod_cast (le_max_right N B).trans hn
  have hcost := (div_lt_iff₀ hε).mp (hB.trans_le hBn)
  let E := ⌊s * n⌋₊
  have hfloor : (E : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (by linarith) hnR.le)
  have hceil : s * n < (E : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfour : n < 4 * E + 4 := by
    exact_mod_cast (show (n : ℝ) < 4 * E + 4 by
      linarith [mul_le_mul_of_nonneg_right hlo hnR.le])
  have hthree : 3 * E ≤ n := by
    exact_mod_cast (show (3 : ℝ) * E ≤ n by
      linarith [mul_le_mul_of_nonneg_right hhi hnR.le])
  have hfinite : (20 : ℝ) * repetitionMaximum E n + n ≤ 8 * E + 23 := by
    exact_mod_cast repetitionMaximum_twelve_affine (E := E) (n := n) hdiv (by omega) hthree
  have hD : (maximumSizeReal s n : ℝ) ≤ repetitionMaximum E n + (ε / 2) * n :=
    htransfer n hnN E (by omega)
  apply (div_le_iff₀ hnR).mpr
  nlinarith

end Erdos361
