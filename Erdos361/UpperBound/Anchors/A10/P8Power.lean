module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected powers with progression packing at bounded order -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.A10

/-- A bound on the support rate of an omitted power in its stabilizer quotient.
The partial Kneser inequalities permit using the half-word when its length is even. -/
def PowerRankCap (h : ℕ) (q : ℝ) : Prop :=
  ∀ (n e : ℕ) [NeZero e] (C : Finset (ZMod e)), 60 ∣ n → 0 < e → ¬ e ∣ n →
    0 ∈ C → (n : ZMod e) ∉ h • C → h * C.card + 2 ≤ e + h →
    (∀ k ≤ h, 1 ≤ k → k * C.card ≤ (k • C).card + (k - 1)) →
    (C.card : ℝ) / e ≤ q

/-- A constant family of slots has sumset equal to the corresponding power. -/
private theorem constant_sumFinset {G : Type} [AddCommMonoid G] [DecidableEq G]
    (C : Finset G) (k : ℕ) : sumFinset (fun _ : Fin k => C) = k • C := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumFinset, ih, succ_nsmul]

/-- An occupied quotient label contributes at most one site per progression step in the last
window. Only positive members need lie above the least positive element. -/
private theorem projectedPower_physical {S : AddSubmonoid ℕ} {y T e : ℕ}
    (hy : y = leastPositive S) (hyS : y ∈ S) (hy₀ : 0 < y) (he : 0 < e) (hey : e ∣ y)
    {q : ℝ}
    (hq : (((rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)).card : ℝ) / e ≤ q) :
    ((rowResidues S y T).card : ℝ) ≤ q * (min y (T - y) : ℕ) + (e : ℝ) + 1 ∧
    ((rowResidues S y T).card : ℝ) ≤ ((T - y : ℕ) : ℝ) + 2 := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  let A := (lastWindow y T).filter (· ∈ S)
  let W := A.erase 0
  let C := (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)
  have hAW : (rowResidues S y T).card ≤ W.card + 1 := by
    rw [(Shared.projectedPrefixCard S y T hyS hy₀).1]
    change A.card ≤ (A.erase 0).card + 1
    have := Finset.pred_card_le_card_erase (s := A) (a := 0)
    omega
  have hmem (z : ℕ) (hz : z ∈ W) : max y (T - y) ≤ z ∧ z ≤ T ∧ z ∈ S := by
    obtain ⟨hz₀, hzA⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzW, hzS⟩ := Finset.mem_filter.mp hzA
    obtain ⟨hzT, hzy⟩ := Finset.mem_filter.mp hzW
    have hzmin : y ≤ z := by
      rw [hy]
      exact Nat.sInf_le ⟨Nat.pos_of_ne_zero hz₀, hzS⟩
    exact ⟨max_le hzmin (by omega), by have := Finset.mem_range.mp hzT; omega, hzS⟩
  have hmap : (W : Set ℕ).MapsTo (fun z : ℕ => (z : ZMod e)) C := by
    intro z hz
    obtain ⟨_, hzT, hzS⟩ := hmem z hz
    change (z : ZMod e) ∈ C
    rw [← ZMod.cast_natCast hey z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hzS hzT)
  have hcount : e * W.card ≤ C.card * (min y (T - y) + e) := by
    rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.mul_sum]
    calc
      ∑ r ∈ C, e * (W.filter fun z : ℕ => (z : ZMod e) = r).card
          ≤ ∑ _r ∈ C, (min y (T - y) + e) := by
            refine Finset.sum_le_sum fun r _ => ?_
            refine (card_mul_le_of_same_label he _ r (lo := max y (T - y)) (hi := T) ?_).trans ?_
            · intro z hz
              obtain ⟨hzW, hzr⟩ := Finset.mem_filter.mp hz
              exact ⟨(hmem z hzW).1, (hmem z hzW).2.1, hzr⟩
            · omega
      _ = C.card * (min y (T - y) + e) := by simp
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hW : (W.card : ℝ) ≤ (C.card : ℝ) / e * (min y (T - y) : ℕ) + C.card := by
    refine le_of_mul_le_mul_right ?_ heR
    calc
      (W.card : ℝ) * e ≤ (C.card : ℝ) * ((min y (T - y) : ℕ) + (e : ℝ)) := by
        have hcount' : W.card * e ≤ C.card * (min y (T - y) + e) := by
          rwa [Nat.mul_comm W.card e]
        exact_mod_cast hcount'
      _ = ((C.card : ℝ) / e * (min y (T - y) : ℕ) + C.card) * e := by
        field_simp [heR.ne']
  have hCR : (C.card : ℝ) ≤ e := by
    exact_mod_cast ((Finset.card_le_univ C).trans_eq (ZMod.card e))
  have hAW' : ((rowResidues S y T).card : ℝ) ≤ (W.card : ℝ) + 1 := by exact_mod_cast hAW
  constructor
  · have hq' := mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ (min y (T - y) : ℕ) by positivity)
    linarith only [hAW', hW, hCR, hq']
  · have hsub : W ⊆ Finset.Icc y T :=
      fun z hz => Finset.mem_Icc.mpr ⟨(le_max_left _ _).trans (hmem z hz).1, (hmem z hz).2.1⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    have hc : (rowResidues S y T).card ≤ (T - y) + 2 := by omega
    exact_mod_cast hc

/-- A finite projected word yields the Kneser phase count and the physical progression count
at its actual quotient order. -/
private theorem projectedPower_card {S : AddSubmonoid ℕ} {n y T h : ℕ} {q : ℝ}
    (hy : y = leastPositive S) (hyS : y ∈ S) (hy₀ : 0 < y) (hn : n ∉ S) (h60 : 60 ∣ n)
    (hh : 0 < h) (hbudget : h * T + 1 ≤ n + y) (hCap : PowerRankCap h q) :
    ∃ e : ℕ, 0 < e ∧
      ((rowResidues S y T).card : ℝ) ≤ (y : ℝ) * (1 / (h : ℝ) + 1 / (e : ℝ)) ∧
      ((rowResidues S y T).card : ℝ) ≤ q * (min y (T - y) : ℕ) + (e : ℝ) + 1 ∧
      ((rowResidues S y T).card : ℝ) ≤ ((T - y : ℕ) : ℝ) + 2 := by
  classical
  let _ : NeZero y := ⟨hy₀.ne'⟩
  let R := rowResidues S y T
  have hzero : (0 : ZMod y) ∈ R := zero_mem_rowResidues S y T
  have hmiss : (n : ZMod y) ∉ sumFinset (fun _ : Fin h => R) :=
    Shared.wordOmission S n y h (fun _ => T) hn hyS hy₀ (by simpa [nsmul_eq_mul] using hbudget)
  obtain ⟨e, hey, he, hpre, _, hpartial, hfull, hcard⟩ :=
    Shared.kneserZModQuotient y h (fun _ => R) hh (fun _ => ⟨0, hzero⟩)
  let _ : NeZero e := ⟨he.ne'⟩
  let C := R.image (ZMod.cast : ZMod y → ZMod e)
  have hCzero : (0 : ZMod e) ∈ C := Finset.mem_image.mpr ⟨0, hzero, by simp⟩
  have hCmiss : (n : ZMod e) ∉ sumFinset (fun _ : Fin h => C) := by
    rw [← ZMod.cast_natCast hey n]
    exact mt (hpre (n : ZMod y)).mpr hmiss
  have hndvd : ¬ e ∣ n := by
    intro hed
    apply hCmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr hed]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hCzero, by simp⟩
  have htotal : h * C.card + 2 ≤ e + h := by
    simpa [C, nsmul_eq_mul] using hfull (n : ZMod y) hmiss
  have hpart (k : ℕ) (hk : k ≤ h) (hk₀ : 1 ≤ k) : k * C.card ≤ (k • C).card + (k - 1) := by
    simpa [C, nsmul_eq_mul, constant_sumFinset] using (hpartial k hk hk₀).2
  have hword : (n : ZMod e) ∉ h • C := by rwa [← constant_sumFinset C h]
  have hq := hCap n e C h60 he hndvd hCzero hword htotal hpart
  have hsizeNat : R.card * e ≤ C.card * y := hcard ⟨0, hh⟩
  have hsize : (R.card : ℝ) * e ≤ (C.card : ℝ) * y := by exact_mod_cast hsizeNat
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hrank : (C.card : ℝ) / e ≤ 1 / (h : ℝ) + 1 / (e : ℝ) := by
    have htotal' : (h : ℝ) * C.card + 2 ≤ e + h := by exact_mod_cast htotal
    have hCe : (C.card : ℝ) ≤ (e : ℝ) / h + 1 := by
      refine le_of_mul_le_mul_right ?_ hhR
      rw [add_mul, div_mul_cancel₀ _ hhR.ne', one_mul]
      linarith
    calc
      (C.card : ℝ) / e ≤ ((e : ℝ) / h + 1) / e := div_le_div_of_nonneg_right hCe heR.le
      _ = 1 / (h : ℝ) + 1 / (e : ℝ) := by field_simp [heR.ne', hhR.ne']
  have hphase : (R.card : ℝ) ≤ (y : ℝ) * ((C.card : ℝ) / e) := by
    rw [← mul_div_assoc, le_div_iff₀ heR]
    simpa only [mul_comm (y : ℝ)] using hsize
  exact ⟨e, he, hphase.trans (mul_le_mul_of_nonneg_left hrank (Nat.cast_nonneg _)),
    projectedPower_physical hy hyS hy₀ he hey hq⟩

/-- A power through cutoff `t` bounds the window by the larger of its large-order phase
cap and its bounded-order progression cap, with both restricted by physical width. -/
theorem projectedPower_window {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t q : ℝ} {h : ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n : ℕ in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (ht : 0 ≤ t) (hh : 0 < h) (hbudget : (h : ℝ) * t ≤ 1 + a)
    (hCap : PowerRankCap h q) :
    windowMass P a t ≤ max (min (a / (h : ℝ)) (max 0 (t - a))) (q * min a (max 0 (t - a))) := by
  let y (n : ℕ) := leastPositive (S n)
  have hy := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, hT, hbud, horder, hmass⟩ := Shared.inwardTrim U S P y a (fun n => n) 1 h
    (fun _ => t) hP.toIsProfile hy hone (by linarith) (fun _ => ht)
    (by simpa [nsmul_eq_mul] using hbudget)
  let i : Fin h := ⟨0, hh⟩
  let Y (n : ℕ) : ℝ := (y n : ℝ) / n
  let W (n : ℕ) : ℝ := max 0 ((T i n : ℝ) / n - Y n)
  have hY : Tendsto Y U (𝓝 a) := hy.tendsto
  have hW : Tendsto W U (𝓝 (max 0 (t - a))) := tendsto_const_nhds.max ((hT i).sub hY)
  have hnpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hbound (K : ℕ) (hK : 0 < K) :
      windowMass P a t ≤
        max (min (a / (h : ℝ) + a / (K : ℝ)) (max 0 (t - a))) (q * min a (max 0 (t - a))) := by
    have hsite := (hW.add ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mono_left hP.le_atTop))
    have hphase := (hY.div_const (h : ℝ)).add (hY.div_const (K : ℝ))
    have hpack := ((hY.min hW).const_mul q).add
      ((tendsto_const_div_atTop_nhds_zero_nat ((K : ℝ) + 1)).mono_left hP.le_atTop)
    have hlim := (hphase.min hsite).max hpack
    simp only [add_zero] at hlim
    refine le_of_tendsto_of_tendsto (hmass i) hlim ?_
    filter_upwards [hbud, hS, hP.omits, hy.mem, hnpos] with n hb hdn hno hyn hn₀
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hsame (j : Fin h) : T j n = T i n :=
      le_antisymm (horder j i le_rfl n) (horder i j le_rfl n)
    simp only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    obtain ⟨e, he, hph, hp, hs⟩ :=
      projectedPower_card (y := y n) (T := T i n) rfl hyn hdn.2 hno hdn.1 hh hb hCap
    have hwidth : ((T i n - y n : ℕ) : ℝ) / n = W n := by
      by_cases hle : y n ≤ T i n
      · rw [Nat.cast_sub hle, sub_div]
        exact (max_eq_right (sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle)
          hnR.le))).symm
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_div]
        exact (max_eq_left (sub_nonpos.mpr (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (by omega : T i n ≤ y n)) hnR.le))).symm
    by_cases hKe : K ≤ e
    · refine (le_min ?_ ?_).trans (le_max_left _ _)
      · have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        have hcomp := div_le_div_of_nonneg_left (show 0 ≤ Y n by dsimp [Y]; positivity)
          hKR (Nat.cast_le.mpr hKe)
        calc
          ((rowResidues (S n) (y n) (T i n)).card : ℝ) / n ≤
              Y n / (h : ℝ) + Y n / (e : ℝ) := by
                convert div_le_div_of_nonneg_right hph hnR.le using 1
                dsimp [Y]
                ring
          _ ≤ _ := add_le_add le_rfl hcomp
      · rw [← hwidth, ← add_div]
        exact div_le_div_of_nonneg_right hs hnR.le
    · refine le_trans ?_ (le_max_right _ _)
      have hcast : (e : ℝ) ≤ K := Nat.cast_le.mpr (by omega)
      have hwmin : ((min (y n) (T i n - y n) : ℕ) : ℝ) / n = min (Y n) (W n) := by
        rw [Nat.cast_min, ← min_div_div_right hnR.le, hwidth]
      calc
        ((rowResidues (S n) (y n) (T i n)).card : ℝ) / n ≤
            (q * (min (y n) (T i n - y n) : ℕ) + (K : ℝ) + 1) / n :=
          div_le_div_of_nonneg_right (hp.trans (add_le_add (add_le_add le_rfl hcast) le_rfl)) hnR.le
        _ = q * min (Y n) (W n) + ((K : ℝ) + 1) / n := by
          rw [add_assoc, add_div, mul_div_assoc, hwmin]
  have hlim : Tendsto (fun K : ℕ =>
      max (min (a / (h : ℝ) + a / (K : ℝ)) (max 0 (t - a))) (q * min a (max 0 (t - a)))) atTop
      (𝓝 (max (min (a / (h : ℝ)) (max 0 (t - a))) (q * min a (max 0 (t - a))))) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat a)).min
        tendsto_const_nhds).max tendsto_const_nhds
  exact ge_of_tendsto hlim ((eventually_ge_atTop (1 : ℕ)).mono fun K hK => hbound K (by omega))

end Erdos361.A10
