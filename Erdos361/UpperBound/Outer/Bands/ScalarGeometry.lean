module

public import Erdos361.UpperBound.Outer.Bands.PhysicalRows
public import Erdos361.UpperBound.Outer.Bands.CandidateProjection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Top-index alternatives and the finite cost of the scalar row correction -/

@[expose] public section

namespace Erdos361

open scoped BigOperators

/-- The top word of length (k) fits the strict padding budget on a reciprocal band. -/
theorem topWord_budget {k n x : ℕ} {s : ℝ} (hk : 0 < k) (_hn : 0 < n) (hx : 0 < x)
    (hs : 0 ≤ s) (hs' : s ≤ 1 / (k : ℝ)) : k * ⌊s * n⌋₊ < n+x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn : (k : ℝ) * ⌊s * n⌋₊ ≤ n := by
    have h := (le_div_iff₀ hk').mp hs'
    have h₁ := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))) hk'.le
    have h₂ := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  have h : k * ⌊s * n⌋₊ ≤ n := by exact_mod_cast hkn
  omega

/-- A top stabilizer below (2k-2) has at most two classes and gives the
candidate upper bound. -/
theorem semigroupPrefixCard_le_of_smallTopRank {S : AddSubmonoid ℕ} {k n x d : ℕ}
    {s : ℝ} (hk : 10 ≤ k) (hs : 1 / ((k : ℝ)+1) ≤ s) (hs' : s ≤ 1 / (k : ℝ))
    (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hdiv : ∀ i, 0 < i → i ≤ k+1 → i ∣ n) (hd : 0 < d) (hdx : d ∣ x)
    (hdn : ¬ d ∣ n) (hsmall : d < 2*k-2)
    (hrank : k * ((projectedBandRow S x ⌊s*n⌋₊ d).card - 1) + 2 ≤ d) :
    (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 6 := by
  classical
  apply semigroupPrefixCard_le_of_twoProjectedClasses hk hs hs' hn hxS hx hmin hdx hd hdn hdiv
  change (projectedBandRow S x ⌊s*n⌋₊ d).card ≤ 2
  by_contra! hj
  have h : 2*k ≤ k * ((projectedBandRow S x ⌊s*n⌋₊ d).card - 1) := by
    rw [mul_comm 2 k]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- A bounded fixed top projection works both as a density cap and as a strip factor. -/
theorem scalar_top_caps_of_fixed {S : AddSubmonoid ℕ} {k n x E E₀ d D : ℕ} {C : ℝ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hd : 0 < d) (hdx : d ∣ x) (hdD : d ≤ D) (hE₀ : E ≤ E₀)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hcap : ((projectedBandRow S x E₀ d).card : ℝ) / d ≤ C) :
    let a := (x : ℝ) / n
    let M := ⌊bandJoin k / a⌋₊
    (∀ i, bandRowMass S n x E i ≤ a*C) ∧
      bandRowMass S n x E (M-1) ≤ (bandJoin k-M*a)*C + (D : ℝ)/n := by
  intro a M
  let J := (projectedBandRow S x E₀ d).card
  have ha : 0 < a := by dsimp [a]; positivity
  have hw : 0 ≤ bandJoin k-M*a := sub_nonneg.mpr ((le_div_iff₀ ha).mp (Nat.floor_le (by
    unfold bandJoin bandBaseline
    positivity)))
  have hproj (Y : ℕ) (hY : Y ≤ E₀) : (projectedBandRow S x Y d).card ≤ J :=
    Finset.card_le_card (projectedBandRow_mono S x d hY)
  have hjd : J ≤ d := by
    let : NeZero d := ⟨hd.ne'⟩
    exact (Finset.card_le_univ _).trans_eq (ZMod.card d)
  exact ⟨fun i => (bandRowMass_le_rank hn hx hd hdx (hproj _ ((Nat.sub_le ..).trans hE₀))).trans
      (mul_le_mul_of_nonneg_left hcap ha.le),
    (bandRowMass_last_le_projection hn hx hxS hmin hd hdx hE
      (hproj _ ((Nat.sub_le ..).trans hE₀))).trans
      (add_le_add (mul_le_mul_of_nonneg_left hcap hw)
        (div_le_div_of_nonneg_right (by exact_mod_cast hjd.trans hdD) (by positivity)))⟩

/-- A sufficiently large top index uses the reciprocal density with
an error (a/D), and uses the absolute width in the last strip. -/
theorem scalar_top_caps_of_large {S : AddSubmonoid ℕ} {k n x E E₀ d D : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hD : 1 ≤ D) (hdx : d ∣ x) (hdD : D ≤ d)
    (hE₀ : E ≤ E₀) (hE : E ≤ ⌊bandJoin k * n⌋₊)
    (hj : 1 ≤ (projectedBandRow S x E₀ d).card)
    (hrank : k * ((projectedBandRow S x E₀ d).card - 1) + 2 ≤ d) :
    let a := (x : ℝ) / n
    let M := ⌊bandJoin k / a⌋₊
    (∀ i, bandRowMass S n x E i ≤ a*(1 / (k : ℝ)) + a/D) ∧
      bandRowMass S n x E (M-1) ≤ (bandJoin k-M*a)*1 + (D : ℝ)/n := by
  intro a M
  have hd : 0 < d := by omega
  have ha : 0 < a := by dsimp [a]; positivity
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hdDr : (D : ℝ) ≤ d := by exact_mod_cast hdD
  have hcap := (rankRatio_le_recip_add hk hd hj hrank).trans
    (add_le_add_right (one_div_le_one_div_of_le hDr hdDr) _)
  constructor
  · intro i
    have hp := Finset.card_le_card (projectedBandRow_mono S x d
      ((Nat.sub_le E (i*x)).trans hE₀))
    exact (bandRowMass_le_rank hn hx hd hdx hp).trans (by
      rw [div_eq_mul_one_div a, ← mul_add]
      exact mul_le_mul_of_nonneg_left hcap ha.le)
  · rw [mul_one]
    refine (bandRowMass_last_le_site hn hx hxS hmin hE).trans (add_le_add_right ?_ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hD) (by positivity)

/-- The total normalized cost of the finite row corrections is at most
(s_*/D + D/n), even when the mesh has arbitrarily many rows. -/
theorem sum_bandRowMass_le_corrected {S : AddSubmonoid ℕ} {k n x E D : ℕ}
    (hn : 0 < n) (hx : 0 < x) :
    let a := (x : ℝ) / n
    let M := ⌊bandJoin k / a⌋₊
    ∑ i ∈ Finset.range M, bandRowMass S n x E i ≤
      (∑ i ∈ Finset.range M, correctedBandRowMass S k n x E D i) +
        bandJoin k/D + (D : ℝ)/n := by
  intro a M
  have ha : 0 < a := by dsimp [a]; positivity
  have hMa : (M : ℝ) * a ≤ bandJoin k := (le_div_iff₀ ha).mp (Nat.floor_le (by
    unfold bandJoin bandBaseline
    positivity))
  have hrow (i : ℕ) :
      bandRowMass S n x E i ≤ correctedBandRowMass S k n x E D i +
        (a / D + if i = M-1 then (D : ℝ)/n else 0) := by
    dsimp only [correctedBandRowMass]
    have h := le_max_right 0 (bandRowMass S n x E i -
      (a / D + if i = M-1 then (D : ℝ)/n else 0))
    change bandRowMass S n x E i ≤ max 0 (bandRowMass S n x E i -
      (a / D + if i = M-1 then (D : ℝ)/n else 0)) +
      (a / D + if i = M-1 then (D : ℝ)/n else 0)
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range M) (fun i _ => hrow i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_ite_eq'] at hsum
  have hterm : (if M-1 ∈ Finset.range M then (D : ℝ)/n else 0) ≤ (D : ℝ)/n := by
    split_ifs
    · exact le_rfl
    · positivity
  have hbase : (M : ℝ) * (a / D) ≤ bandJoin k / D := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hMa (Nat.cast_nonneg _)
  linarith

end Erdos361
