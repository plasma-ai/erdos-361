module

public import Erdos361.Exact.FourthProfileZeroData
public import Erdos361.UpperBound.Rows.Row0.ChargedWindow
import all Erdos361.UpperBound.Rows.Row0.FivefoldWindow
import all Erdos361.UpperBound.Rows.Row0.Window.CompositeWindow
import all Erdos361.UpperBound.Rows.Row0.Window.PrimeWindow
import all Erdos361.UpperBound.Rows.Row0.Window.WindowCharge
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0.PairForced
import Erdos361.UpperBound.Rows.Row0.Window.RankTwoCost
import Erdos361.UpperBound.Rows.Row6.PairCapNine
import Erdos361.UpperBound.Rows.Row25.HighTarget
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Zero-fiber bounds for the central windows at equality

A rigid prefix of gcd one has no nonconstant affine image inside a half interval.
This supplies the prefix letter used in the projected window estimates. Rank one
uses the conductor exclusions at orders eight and nine.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row0

/-- Rigidity at each fixed order dividing a multiple of the minimum in the prefix. -/
def FourthZeroRigid (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  ∀ {e g : ℕ} [NeZero e], 0 < g →
    (∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊) →
    ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).image
        (fun z : ℕ => (z : ZMod e))) f →
      ∀ r ∈ (fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).image (fun z : ℕ => (z : ZMod e)),
        f r = f 0

private theorem fourth_no_affine_half_interval {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (E : FourthZeroData U S P a) (hrig : FourthZeroRigid U S) {e g : ℕ}
    [NeZero e] (hg : 0 < g)
    (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊) :
    ∀ᶠ n in U, ∀ u v : ZMod e, u ≠ 0 → ∃ r ∈
      (fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).image (fun z : ℕ => (z : ZMod e)),
      e ≤ 2 * (r * u + v).val := by
  filter_upwards [E.hgcd, hrig hg hgx] with n hgcd hrigid
  intro u v hu
  by_contra! h
  exact hu (affine_slope_eq_zero hgcd hrigid h)

private theorem fourth_prefix_window_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y d : ℝ} {x T D : ℕ → ℕ} {e g K : ℕ} [NeZero e] {B : Finset (ZMod e)}
    {b : ZMod e} {good : ZMod e → ZMod e → Prop}
    (E : FourthZeroData U S P a) (hrig : FourthZeroRigid U S)
    (hg : 0 < g) (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hy : IsActualPeriod U S x Y) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 d))
    (hfix : ∀ᶠ n : ℕ in U, e ∣ x n ∧ (n : ZMod e) = b)
    (hcover : AffineCover B b K good)
    (hsmall : ∀ᶠ n in U, D n < x n / e ∧
      (∀ α ∈ B, windowHoles (S n) (x n) e (T n) α ≤ D n) ∧
      ∀ α ∈ B, ∀ β ∈ B, good α β →
        windowHoles (S n) (x n) e (T n) α + windowHoles (S n) (x n) e (T n) β ≤ D n) :
    1 ≤ 7 / 30 + ((K : ℝ) + 2) * (t - Y) + ((K : ℝ) + 1) * d := by
  obtain ⟨u, v, hu, hcov⟩ := hcover
  have hlim := A1.tendsto_runStart E.hP.le_atTop hT hy.tendsto hD
    ((K : ℝ) + 2) ((K : ℝ) + 1) ((K : ℝ) + 2)
  by_contra! hcost
  have hshort := hlim.eventually (gt_mem_nhds (show
    ((K : ℝ) + 2) * (t - Y) + ((K : ℝ) + 1) * d < 23 / 30 by linarith))
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := E.hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, ⟨hex, hb⟩, ⟨hsmallN, hsingle, hpair⟩, hshortN, hx, hn, hn₀, hprefix⟩ :=
    (hfix.and (hsmall.and (hshort.and (hy.mem.and (E.hP.omits.and
      (hpos.and
        (fourth_no_affine_half_interval E hrig hg hgx))))))).exists
  obtain ⟨r, hr, hval⟩ := hprefix u v hu
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨α, hα, β, hβ, hgood, hrest⟩ := hcov _ hval
  have hc' : c ∈ S n ∧ c ≤ ⌊(7 / 30 : ℝ) * n⌋₊ := by
    rcases Finset.mem_insert.mp hc with rfl | h
    · exact ⟨zero_mem _, Nat.zero_le _⟩
    exact ⟨(mem_positivePrefix.mp h).2.2, (mem_positivePrefix.mp h).2.1⟩
  have hcR : (c : ℝ) ≤ 7 / 30 * n :=
    (Nat.cast_le.mpr hc'.2).trans (Nat.floor_le (by positivity))
  have hcn : c ≤ n := by exact_mod_cast (show (c : ℝ) ≤ n by linarith)
  have hno : n - c ∉ S n := fun h => hn (by simpa only [Nat.sub_add_cancel hcn] using add_mem h hc'.1)
  have hlt := lt_of_fiber_pair_word (K := K) hx he hex hno hsmallN
    (hpair α hα β hβ hgood) hsingle (by rwa [Nat.cast_sub hcn, hb])
  have hcast : ((n - c : ℕ) : ℝ) <
      ((K : ℝ) + 2) * ((T n : ℝ) - x n + e) +
        ((K : ℝ) + 1) * (e * D n) := by exact_mod_cast hlt
  rw [Nat.cast_sub hcn] at hcast
  rw [div_lt_iff₀ (by exact_mod_cast hn₀ : 0 < (n : ℝ))] at hshortN
  linarith only [hcast, hcR, hshortN]

private theorem fourth_half_zero_of_affine_cover {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y z : ℝ} {x T : ℕ → ℕ} {e g K h : ℕ} [NeZero e] {B : Finset (ZMod e)}
    {b : ZMod e} (E : FourthZeroData U S P a) (hrig : FourthZeroRigid U S)
    (hg : 0 < g) (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hy : IsActualPeriod U S x Y) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) (hlarge : Y / h < z)
    (hrank : h * B.card + 2 ≤ e + h) (hfit : 4 * (K + 2) ≤ 3 * h)
    (hcover : AffineCover B b K (fun α β => α ≠ β ∨ α = 0 ∨ 2 * h * B.card ≤ 2 * e + h)) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  let f (n : ℕ) := windowHoles (S n) (x n) e (T n)
  let D (n : ℕ) := ∑ c ∈ B, f n c
  let φ (n : ℕ) := x n / e
  have hpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hsur := mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos).mp hlarge) heR
  have hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U (𝓝 (B.card * Y - e * z)) :=
    A1.tendsto_holes he hy.tendsto hz hfix
  have hbound (k : ℕ) (hk : 0 < k) (hr : k * h * B.card ≤ k * e + h) :
      ∀ᶠ n in U, k * D n < φ n := by
    have hr' : (k : ℝ) * h * B.card ≤ k * (e : ℝ) + h := by exact_mod_cast hr
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hgate : (k : ℝ) * (B.card * Y - e * z) < Y := by
      apply lt_of_mul_lt_mul_right _ hpos.le
      nlinarith only [mul_le_mul_of_nonneg_right hr' hy.pos.le, mul_lt_mul_of_pos_left hsur hk']
    filter_upwards [hfix, A1.eventually_lt_of_tendsto E.hP.le_atTop
      (hD.const_mul (k : ℝ) |>.congr (f₂ := fun n => (e : ℝ) * ((k * D n : ℕ) : ℝ) / n)
        (fun n => by push_cast; ring)) hy.tendsto hgate] with n hn hlt
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    unfold φ
    rw [Nat.mul_div_cancel' hn.2.2.1]
    exact_mod_cast hlt
  have hsmall := hbound 1 (by decide) (by simpa using (show h * B.card ≤ e + h by omega))
  have hdouble : ∀ᶠ n in U, 2 * h * B.card ≤ 2 * e + h → 2 * D n < φ n := by
    by_cases h : 2 * h * B.card ≤ 2 * e + h
    · exact (hbound 2 (by decide) h).mono fun _ hn _ => hn
    exact Eventually.of_forall fun _ hh => (h hh).elim
  have hcap : Tendsto (fun n => (e : ℝ) * ((φ n - 1 : ℕ) : ℝ) / n) U (𝓝 Y) := by
    have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left E.hP.le_atTop
    have hlim := hy.tendsto.sub he0
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hfix, hsmall] with n hn hlt
    have hφ : (e : ℝ) * φ n = x n := by exact_mod_cast Nat.mul_div_cancel' hn.2.2.1
    rw [Nat.cast_sub (show 1 ≤ φ n by omega), Nat.cast_one, mul_sub, mul_one, hφ, sub_div]
  by_contra hhalf
  have hcost := fourth_prefix_window_cost E hrig hg hgx hy he hT hcap
    ((hfix.and hb).mono fun _ hn => ⟨hn.1.2.2.1, hn.2⟩) hcover (by
      filter_upwards [hsmall, hdouble, Ultrafilter.eventually_not.mpr hhalf] with n hlt htwo hzero
      rw [one_mul] at hlt
      have hs (α : ZMod e) (hα : α ∈ B) : f n α ≤ D n :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα
      change φ n - 1 < φ n ∧ (∀ α ∈ B, f n α ≤ φ n - 1) ∧ _
      refine ⟨by omega, fun α hα => by have := hs α hα; omega, ?_⟩
      intro α hα β hβ hgood
      change f n α + f n β ≤ φ n - 1
      by_cases hne : α ≠ β
      · have hh : f n α + f n β ≤ D n := by
          rw [← Finset.sum_pair hne]
          exact Finset.sum_le_sum_of_subset
            (Finset.insert_subset hα (Finset.singleton_subset_iff.mpr hβ))
        omega
      have heq := not_ne_iff.mp hne
      subst β
      rcases hgood with h | rfl | h
      · exact (h rfl).elim
      · change ¬ 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ φ n at hzero
        change (φ n - (windowFiber (S n) (x n) e (T n) 0).card) +
          (φ n - (windowFiber (S n) (x n) e (T n) 0).card) ≤ φ n - 1
        omega
      · have := htwo h
        have := hs α hα
        omega)
  have hfit' : 4 * ((K : ℝ) + 2) ≤ 3 * h := by exact_mod_cast hfit
  nlinarith only [hcost, mul_le_mul_of_nonneg_right hfit' ht, hbudget, hy.pos]

private theorem fourth_half_zero_of_rank_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y z : ℝ} {x T : ℕ → ℕ} {e g h : ℕ} [NeZero e] {B : Finset (ZMod e)}
    {b : ZMod e} (E : FourthZeroData U S P a) (hrig : FourthZeroRigid U S)
    (hg : 0 < g) (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hy : IsActualPeriod U S x Y) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) (hlarge : Y / h < z)
    (hrank : h * B.card + 2 ≤ e + h) (hcard : B.card = 2) (hzero : 0 ∈ B)
    (he₈ : 8 ≤ e) (hY : 11 / 1000 ≤ Y) (hs : e < h * B.card)
    (hgrow : h * B.card ≤ (h • B).card + (h - 1)) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  let j := e / 2 - 1
  have htwo : e < 2 * h := by rw [hcard] at hs; omega
  have hcov := wordCover_two (j := j) he₈ rfl hcard hzero htwo hgrow b
  by_cases hfit : 4 * j ≤ 3 * h
  · have hmain (K : ℕ) := fourth_half_zero_of_affine_cover (K := K) E hrig hg hgx hy he hT hz hfix hb
      ht hbudget hlarge hrank
    by_cases hshort : 3 * h ≤ 2 * e
    · refine hmain (K := j - 2) (by omega) (affine_of_word ?_ ?_)
      · rwa [Nat.sub_add_cancel (show 2 ≤ j by omega)]
      · exact fun _ _ => Or.inr (Or.inr (by rw [hcard]; omega))
    · refine hmain (K := j - 1) (by omega) (affine_of_word_zero ?_ hzero ?_)
      · rwa [Nat.sub_add_cancel (show 1 ≤ j by omega)]
      · intro α
        by_cases ha : α = 0
        · exact Or.inr (Or.inl ha)
        exact Or.inl ha
  have hhr : h + 2 ≤ e := by rw [hcard] at hrank; omega
  obtain ⟨hlen, hcost⟩ := rank_two_cost (j := j) he₈ rfl htwo hhr (by omega) hY hbudget hlarge
  have hsum : 2 * (j / 2) + (j - 2 * (j / 2)) = j := by omega
  have htail := A1.pair_tail (m := j / 2) (q := j - 2 * (j / 2)) (H₀ := 23 / 30)
    he E.hP.le_atTop hT hy.tendsto hz hfix
    (by rw [hcard]; push_cast; exact hlen) (by rw [hsum, hcard]; push_cast; exact hcost)
  rw [hsum] at htail
  obtain ⟨u, v, hu, hw⟩ := hcov
  filter_upwards [hb, htail, E.hP.omits, fourth_no_affine_half_interval E hrig hg hgx]
    with n hbn htailN hn hprefix
  obtain ⟨r, hr, hval⟩ := hprefix u v hu
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
  have hc' : c ∈ S n ∧ c ≤ ⌊(7 / 30 : ℝ) * n⌋₊ := by
    rcases Finset.mem_insert.mp hc with rfl | h
    · exact ⟨zero_mem _, Nat.zero_le _⟩
    exact ⟨(mem_positivePrefix.mp h).2.2, (mem_positivePrefix.mp h).2.1⟩
  have hcR : (c : ℝ) ≤ 7 / 30 * n :=
    (Nat.cast_le.mpr hc'.2).trans (Nat.floor_le (by positivity))
  have hcn : c ≤ n := by exact_mod_cast (show (c : ℝ) ≤ n by linarith)
  have hmem := htailN (n - c) (by rw [Nat.cast_sub hcn, hbn]; exact hw _ hval)
    (by rw [Nat.cast_sub hcn]; linarith)
  exact (hn (by simpa only [Nat.sub_add_cancel hcn] using add_mem hmem hc'.1)).elim

private theorem fourth_half_zero_of_prime {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y z : ℝ} {x T : ℕ → ℕ} {e g h : ℕ} [NeZero e] {B : Finset (ZMod e)}
    {b : ZMod e} (E : FourthZeroData U S P a) (hrig : FourthZeroRigid U S)
    (hg : 0 < g) (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hy : IsActualPeriod U S x Y) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) (hlarge : Y / h < z)
    (hrank : h * B.card + 2 ≤ e + h) (hzero : 0 ∈ B) (hmiss : b ∉ h • B)
    (hp : e.Prime) (hh : 4 ≤ h) (hr : 3 ≤ B.card) (hs : e < h * B.card) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  have : Fact e.Prime := ⟨hp⟩
  obtain ⟨a, d, hd, hB⟩ := progression_of_omission hp (by omega) hzero (by omega) hs hmiss
  let l := B.card - 1
  let k := 3 * h / 4 - 2
  have hc : B.card = l + 1 := by omega
  have hl : l < e := by
    have := Finset.card_le_univ B
    rw [ZMod.card] at this
    omega
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨c, hc₁, hfull, hspan⟩ := prime_span (j := k + 2) (l := l)
    hodd hh (by omega) (by omega) (by rwa [← hc])
  apply fourth_half_zero_of_affine_cover (K := k) E hrig hg hgx hy he hT hz hfix hb
    ht hbudget hlarge hrank (by omega)
  exact prime_affine_cover (l := l) (by rwa [← hc]) hd (by omega) hl hc₁
    (by rwa [hc]) hspan

private theorem fourth_half_zero_of_composite_slot {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y z : ℝ} {x T : ℕ → ℕ} {e g q h : ℕ} [NeZero e] {B : Finset (ZMod e)}
    {b : ZMod e} (E : FourthZeroData U S P a) (hrig : FourthZeroRigid U S)
    (hg : 0 < g) (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hy : IsActualPeriod U S x Y) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) (hlarge : Y / h < z)
    (hrank : h * B.card + 2 ≤ e + h) (hzero : 0 ∈ B) (hmiss : b ∉ h • B)
    (hgrow : q * B.card ≤ (q • B).card + (q - 1)) (hq : q ≤ h)
    (hs : CompositeSlot e B.card q) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  obtain ⟨ho, hr, hsize, hscan⟩ := slot_checked hs
  obtain ⟨n, hn, hbn⟩ := (E.hd.and hb).exists
  have hmiss' : b ∉ q • B := fun h => hmiss (Finset.nsmul_subset_nsmul_right hzero hq h)
  obtain ⟨K, hfit, hc⟩ := covered_of_scan ho hr hsize rfl hzero hn hbn hmiss' hgrow hscan h hq hrank
  exact fourth_half_zero_of_affine_cover E hrig hg hgx hy he hT hz hfix hb ht
    hbudget hlarge hrank hfit hc

private theorem fourth_half_zero_of_small_order {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y t : ℝ} {x T : ℕ → ℕ} {e h : ℕ}
    (E : FourthZeroData U S P a) (hy : IsActualPeriod U S x Y)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hdvd : ∀ᶠ n in U, e ∣ x n) (he : e = 8 ∨ e = 9)
    (hr : e < h) (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  have h9 : (9 : ℝ) ≤ h := by exact_mod_cast (show 9 ≤ h by omega)
  have hδ : 2 * t - Y < 1 / 4 := by
    linarith [hy.pos, mul_le_mul_of_nonneg_right h9 ht]
  apply eventually_zeroFiber_le_half_of_noTail E.hP.le_atTop (by omega) hy hT hdvd le_rfl
  intro htail
  rcases he with rfl | rfl
  · exact E.hno (e := 8) (c := 1 / 4) (by decide +kernel)
      (Row6.labelTail_mono htail (by norm_num; linarith))
  · exact E.hno (e := 9) (c := 7 / 25) (by decide +kernel)
      (Row6.labelTail_mono htail (by norm_num; linarith))

private theorem fourth_half_zero_of_window_charge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y z : ℝ} {x T : ℕ → ℕ} {e g h : ℕ} [NeZero e] {B : Finset (ZMod e)}
    {b : ZMod e} (E : FourthZeroData U S P a) (hrig : FourthZeroRigid U S)
    (hg : 0 < g) (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hy : IsActualPeriod U S x Y) (he : 0 < e)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) (hlarge : Y / h < z)
    (hrank : h * B.card + 2 ≤ e + h) (hzero : 0 ∈ B) (hmiss : b ∉ h • B)
    (hgrow : ∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1))
    (hY : 11 / 1000 ≤ Y) (hsize : e < h * B.card) (hc : windowCharge h e) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  obtain ⟨he₈, hh, hc⟩ := hc
  have hpos : 0 < h := by omega
  have hr : e / h + 1 = B.card := by
    have hcard := Finset.card_pos.mpr (show B.Nonempty from ⟨0, hzero⟩)
    have hle : B.card - 1 ≤ e / h := by
      rw [Nat.le_div_iff_mul_le hpos, mul_comm, Nat.mul_sub, Nat.mul_one]
      omega
    have hlt : e / h < B.card := (Nat.div_lt_iff_lt_mul hpos).mpr (by rwa [mul_comm])
    omega
  dsimp only at hc
  rw [hr] at hc
  rcases hc with ⟨hB, ho⟩ | hB | ⟨hB, hp⟩ | hcomp
  · rw [hB, Nat.mul_one] at hsize
    exact fourth_half_zero_of_small_order E hy hT (hfix.mono fun _ hn => hn.2.2.1)
      ho hsize ht hbudget
  · exact fourth_half_zero_of_rank_two E hrig hg hgx hy he hT hz hfix hb ht
      hbudget hlarge hrank hB hzero he₈ hY hsize (hgrow h le_rfl hpos)
  · exact fourth_half_zero_of_prime E hrig hg hgx hy he hT hz hfix hb ht
      hbudget hlarge hrank hzero hmiss hp hh hB hsize
  · obtain ⟨q, hq, hqh, hs⟩ := charge_slot hcomp
    exact fourth_half_zero_of_composite_slot E hrig hg hgx hy he hT hz hfix hb ht
      hbudget hlarge hrank hzero hmiss (hgrow q hqh hq) hqh hs

/-- The zero-fiber charge is available under rigidity at equality. -/
theorem fourth_zero_charged {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t Y : ℝ} {x : ℕ → ℕ} {g h : ℕ} (E : FourthZeroData U S P a) (hrig : FourthZeroRigid U S)
    (hlo : 11 / 1000 ≤ a) (_hhi : a ≤ 2 / 45) (hg : 0 < g)
    (hx : ∀ n, x n = g * leastPositive (S n)) (hy : IsActualPeriod U S x Y)
    (haY : a ≤ Y) (hy₁ : ∀ᶠ n in U, x n ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (ht : Y ≤ t) (hh : 1 ≤ h) (hbudget : h * t ≤ 1 + Y)
    (hlarge : Y / h < windowMass P Y t) :
    ∃ e r : ℕ, PureWindowBounds Y t (windowMass P Y t) h e r (windowCharge h) a := by
  apply exists_pure_window_bounds_of_half E.hP E.hd (by linarith) hy (haY.trans ht) ht hh hbudget hlarge
  intro e _ T b B he hc hsize hrank hzero hmiss hgrow hT hz hfix hb
  have hdvd := hfix.mono fun _ hn => hn.2.2.1
  exact fourth_half_zero_of_window_charge E hrig hg (by simpa only [hx] using hdvd.and hy₁)
    hy he hT hz hfix hb (hy.pos.le.trans ht) hbudget hlarge hrank hzero hmiss hgrow
    (hlo.trans haY) hsize hc

private theorem fourth_fivefold_window_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u Y : ℝ} {x : ℕ → ℕ} {g : ℕ} (E : FourthZeroData U S P a) (hrig : FourthZeroRigid U S)
    (hlo : 11 / 1000 ≤ a) (hhi : a ≤ 2 / 45) (hg : 0 < g)
    (hx : ∀ n, x n = g * leastPositive (S n)) (hy : IsActualPeriod U S x Y)
    (haY : a ≤ Y) (hY : Y < 7 / 30) (hy₁ : ∀ᶠ n in U, x n ≤ ⌊(7 / 30 : ℝ) * n⌋₊)
    (hbudget : 5 * u ≤ 1 + Y) : windowMass P Y u ≤ 4 * Y / 19 := by
  let t := max u Y
  have hle : windowMass P Y u ≤ windowMass P Y t :=
    (Shared.windowMassBounds U S P x Y E.hP.toIsProfile hy).1 (le_max_left _ _)
  apply hle.trans
  by_contra! hgt
  have hb : 5 * t ≤ 1 + Y := by
    rcases le_total u Y with h | h
    · rw [show t = Y from max_eq_right h]; linarith
    · rwa [show t = u from max_eq_left h]
  obtain ⟨e, r, H⟩ := fourth_zero_charged (h := 5) E hrig hlo hhi hg hx hy haY hy₁
    (le_max_right u Y) (by decide) (by norm_num; exact hb) (by norm_num; linarith [hy.pos])
  have he : 8 ≤ e := by
    have hd := H.order_omits
    have he₀ := H.order_pos
    by_contra! h
    interval_cases e <;> norm_num at hd
  have hr : 5 * r ≤ e + 3 := by have := H.rank_le; have := H.rank_pos; omega
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr H.order_pos
  have hm := mul_lt_mul_of_pos_left hgt heR
  have hbad : 4 * e < 19 * r := by
    by_contra! h
    have hc : (19 : ℝ) * r ≤ 4 * e := by exact_mod_cast h
    have hp := H.packing.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
    nlinarith only [hm, hp, mul_le_mul_of_nonneg_right hc hy.pos.le]
  obtain ⟨ho, hcost⟩ := paired_rank he H.order_omits hr hbad
  have hc : (38 : ℝ) * r ≤ 8 * e + 19 := by exact_mod_cast hcost
  nlinarith only [hm, H.half_zero (paired_charge ho), mul_le_mul_of_nonneg_right hc hy.pos.le]

/-- A block of fivefold windows can be trimmed to the admissible budget. -/
theorem fourth_zero_fivefold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a l u : ℝ} {g : ℕ} (D : FourthZeroData U S P a) (hrig : FourthZeroRigid U S)
    (ha : 11 / 1000 ≤ a) (hb : a ≤ 2 / 45) (hl : l ≤ a) (hu : a ≤ u)
    (hg : 0 < g) (hgu : (g : ℝ) * u < 7 / 30) (j : ℕ) :
    ∑ i ∈ Finset.range g, windowMass P a (7 / 30 - ((j + i : ℕ) : ℝ) * a) ≤
      4 * g * u / 19 + max 0 (7 / 30 - j * l - (1 + g * l) / 5) := by
  let Y := (g : ℝ) * a
  let v := 7 / 30 - (j : ℝ) * a
  let t := min v ((1 + Y) / 5)
  have ha₀ : 0 < a := by linarith
  have hperiod := Row25.high_groupPeriod D.hP ha₀ hg
  have haY : a ≤ Y := le_mul_of_one_le_left ha₀.le (by exact_mod_cast (show 1 ≤ g from hg))
  have hYu : Y ≤ g * u := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg g)
  have hY := hYu.trans_lt hgu
  have hsmall : ∀ᶠ n in U, g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊ := by
    filter_upwards [hperiod.tendsto.eventually (gt_mem_nhds hY),
      D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    exact Nat.le_floor ((div_lt_iff₀ (by exact_mod_cast hn₀ : (0 : ℝ) < n)).mp hn).le
  have hbound := fourth_fivefold_window_le D hrig ha hb hg (fun _ => rfl) hperiod haY hY hsmall
    (u := t) (by linarith [show t ≤ (1 + Y) / 5 from min_le_right _ _])
  obtain ⟨-, hlip, -⟩ := Shared.windowMassBounds U S P _ Y D.hP.toIsProfile hperiod
  have hfee : v - t ≤ max 0 (7 / 30 - j * l - (1 + g * l) / 5) := by
    rcases le_total v ((1 + Y) / 5) with h | h
    · rw [show t = v from min_eq_left h, sub_self]
      exact le_max_left _ _
    · rw [show t = (1 + Y) / 5 from min_eq_right h]
      apply le_max_of_le_right
      dsimp [v, Y]
      linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j),
        mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg g)]
  have hf (i : ℕ) : 7 / 30 - ((j + i : ℕ) : ℝ) * a = v - (i : ℝ) * a := by
    dsimp [v]
    push_cast
    ring
  simp only [hf, sum_windowMass_range]
  change windowMass P Y v ≤ _
  linarith only [hlip t v (min_le_left _ _),
    hbound, hfee, hYu]

end Erdos361.Reciprocal
