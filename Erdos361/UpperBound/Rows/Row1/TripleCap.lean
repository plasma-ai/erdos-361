module

public import Erdos361.UpperBound.Rows.Row1.PhaseIntegral
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row1.HalfPair
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exceptional full-slot triple orders at the Row 1 cutoff -/

@[expose] public section

open Filter Topology OpenMathAgents
open scoped Pointwise

namespace Erdos361.Row1

open Shared

private theorem triple_order_cases {e k : ℕ} (he₀ : 8 ≤ e) (he : e < 29)
    (hnd : ¬ e ∣ 420) (hrank : 3 * k = e + 1) (hmass : 10 * e < 29 * k) :
    e = 8 ∨ e = 11 ∨ e = 17 ∨ e = 23 ∨ e = 26 := by
  have h14 : e ≠ 14 := by rintro rfl; exact hnd (by decide)
  have h20 : e ≠ 20 := by rintro rfl; exact hnd (by decide)
  omega

/-- A family sumset is the pointwise sum of the family of finsets. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

private theorem top_triple_data {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hy : IsActualPeriod U S y Y)
    (hex : Y / 3 < windowMass P Y (79 / 280)) :
    ∃ (e : ℕ) (b : ZMod e) (B : Finset (ZMod e)),
      8 ≤ e ∧ (e : ℝ) ≤ Y / (3 * windowMass P Y (79 / 280) - Y) ∧
      (∀ᶠ n : ℕ in U, e ∣ y n ∧ (n : ZMod e) = b ∧
        (rowResidues (S n) (y n) ⌊(79 / 280 : ℝ) * n⌋₊).image ZMod.cast = B) ∧
      b ≠ 0 ∧ 0 ∈ B ∧ 3 * B.card = e + 1 ∧
      (∀ z, z ∈ (B + B) + B ↔ z ≠ b) ∧ windowMass P Y (79 / 280) ≤ B.card * Y / e := by
  let s : ℝ := 79 / 280
  let T (n : ℕ) := ⌊s * n⌋₊
  let δ := 3 * windowMass P Y s - Y
  have hδ : 0 < δ := by dsimp [δ, s]; linarith
  have hs : 0 ≤ s := by norm_num [s]
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have hbud : ∀ᶠ n in U, ∑ _ : Fin 3, T n + 1 ≤ n + y n := by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfloor := Nat.floor_le (mul_nonneg hs hn'.le)
    have hlt : (3 : ℝ) * T n < n := by dsimp [T] at *; norm_num [s] at hfloor; linarith
    have hlt' : 3 * T n < n := by exact_mod_cast hlt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    omega
  have hsum : ∑ _ : Fin 3, windowMass P Y s = Y + δ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
    ring
  obtain ⟨e, b, A, _, _, hecap, _, hdata, hb₀, hA, hmass, _, _⟩ :=
    saturatedTriple U S P a y Y δ (fun _ => s) (fun _ => T) hP h420 hy
      (fun _ => hT) hbud (fun _ _ _ => Eventually.of_forall fun _ => le_rfl) hsum hδ
  let B := A 0
  have hconst : A = fun _ => B := by
    funext i
    exact le_antisymm (hA.2.2.2 i 0 le_rfl) (hA.2.2.2 0 i le_rfl)
  have hrank := hA.2.1
  rw [hconst] at hrank
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrank
  have hcover := hA.2.2.1
  rw [hconst, sumFinset_eq_sum, Fin.sum_univ_three] at hcover
  exact ⟨e, b, B, hb₀.2, hecap, hdata.mono (fun _ h => ⟨h.1, h.2.1, h.2.2.1 0⟩),
    hb₀.1, hA.1 0, hrank, (by simpa only [add_assoc] using hcover), hmass.2 0⟩

/-- The unrefined full-slot triple rate used in the first analytic interval. -/
theorem windowMass_top_le_threeEighths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hy : IsActualPeriod U S y Y) :
    windowMass P Y (79 / 280) ≤ (3 / 8) * Y := by
  by_contra! hex
  obtain ⟨e, _, _, he, hbound, _⟩ := top_triple_data hP h420 hy (by linarith [hy.pos])
  have he' : (8 : ℝ) ≤ e := by exact_mod_cast he
  have hd : 0 < 3 * windowMass P Y (79 / 280) - Y := by linarith [hy.pos]
  have hcross := (le_div_iff₀ hd).mp (he'.trans hbound)
  linarith

/-- An excess over the refined triple rate yields a small support whose doubled labels have
physical tails. The tail starts by height 273/500. -/
theorem triple_excess_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hy : IsActualPeriod U S y Y)
    (ha : earlyEnd ≤ a) (haY : a ≤ Y) (hex : (10 / 29) * Y < windowMass P Y (79 / 280)) :
    ∃ (e : ℕ) (b : ZMod e) (B : Finset (ZMod e)),
      (e = 8 ∨ e = 11 ∨ e = 17 ∨ e = 23 ∨ e = 26) ∧
      (∀ᶠ n : ℕ in U, e ∣ y n ∧ (n : ZMod e) = b ∧
        (rowResidues (S n) (y n) ⌊(79 / 280 : ℝ) * n⌋₊).image ZMod.cast = B) ∧
      b ≠ 0 ∧ 0 ∈ B ∧ 3 * B.card = e + 1 ∧
      (∀ z, z ∈ (B + B) + B ↔ z ≠ b) ∧
      ∀ z ∈ B + B, LabelTail U S e z (273 / 500) := by
  classical
  let s : ℝ := 79 / 280
  let V (n : ℕ) := ⌊s * n⌋₊
  let W := windowMass P Y s
  obtain ⟨e, b, B, he, hcap, hdata, hb, hB, hr, hsum, hmass⟩ :=
    top_triple_data hP h420 hy (by linarith only [hex, hy.pos])
  have hY := hy.pos
  have hd : 0 < 3 * W - Y := by dsimp [W, s]; linarith
  have he' : (e : ℝ) < 29 :=
    hcap.trans_lt ((div_lt_iff₀ hd).mpr (by dsimp [W, s]; linarith))
  have he29 : e < 29 := by exact_mod_cast he'
  have he₀ : 0 < e := by omega
  have hepos : (0 : ℝ) < e := Nat.cast_pos.mpr he₀
  have hr' : (10 : ℝ) * e < 29 * B.card := by
    have hh := (le_div_iff₀ hepos).mp hmass
    have hx := mul_lt_mul_of_pos_right hex hepos
    apply (lt_of_mul_lt_mul_right ?_ hY.le)
    nlinarith only [hh, hx]
  have hnd : ¬ e ∣ 420 := by
    intro hdiv
    obtain ⟨n, hn, _, hbn, _⟩ := (h420.and hdata).exists
    exact hb (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hdiv.trans hn)))
  have hE := triple_order_cases he he29 hnd hr (by exact_mod_cast hr')
  have hsmall : 4 * ((B.card : ℝ) - (10 / 29) * e) < 1 := by
    have hrReal : (3 : ℝ) * B.card = e + 1 := by exact_mod_cast hr
    have heReal : (8 : ℝ) ≤ e := by exact_mod_cast he
    linarith only [hrReal, heReal]
  have hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall
      (abs_floor_sub_le (by norm_num [s] : 0 ≤ s)))
  have hW := projectedPrefixLimit U S P y Y hP.toIsProfile hy V s hV
  let J (n : ℕ) := ∑ c ∈ B, windowHoles (S n) (y n) e (V n) c
  have hJlim : Tendsto (fun n => (J n : ℝ) / n) U (𝓝 ((B.card : ℝ) * (Y / e) - W)) := by
    refine (((hy.tendsto.div_const (e : ℝ)).const_mul (B.card : ℝ)).sub hW).congr' ?_
    filter_upwards [hdata, hy.mem, hy.tendsto.eventually (lt_mem_nhds hY)] with n hn hyn hYn
    have hyn₀ : 0 < y n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hYn
    have hh := sum_windowHoles (T := V n) hyn hyn₀ he₀ hn.1
    rw [hn.2.2] at hh
    have hdiv : ((y n / e : ℕ) : ℝ) = (y n : ℝ) / e :=
      (eq_div_iff hepos.ne').mpr (by exact_mod_cast Nat.div_mul_cancel hn.1)
    have hJ : (J n : ℝ) = (B.card : ℝ) * ((y n : ℝ) / e) -
        ((rowResidues (S n) (y n) (V n)).card : ℝ) := by
      simpa only [J, Nat.cast_sum, hdiv] using hh
    rw [hJ]
    ring
  have hholes : ∀ᶠ n in U, e ∣ y n ∧ 4 * J n < y n / e := by
    have hh : 4 * ((B.card : ℝ) * (Y / e) - W) < Y / e := by
      have hcharge := mul_lt_mul_of_pos_right hsmall (div_pos hY hepos)
      have hEq : (e : ℝ) * (Y / e) = Y := by field_simp
      rw [mul_assoc, sub_mul, mul_assoc (10 / 29 : ℝ) (e : ℝ) (Y / e), hEq] at hcharge
      dsimp [W, s]
      nlinarith only [hcharge, hex]
    filter_upwards [(hJlim.const_mul 4).eventually_lt (hy.tendsto.div_const (e : ℝ)) hh,
      hdata, hP.le_atTop (eventually_gt_atTop 0)] with n hn hd hn₀
    have hdiv : ((y n / e : ℕ) : ℝ) = (y n : ℝ) / e :=
      (eq_div_iff hepos.ne').mpr (by exact_mod_cast Nat.div_mul_cancel hd.1)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hh' : (4 : ℝ) * J n < (y n / e : ℕ) := by
      rw [hdiv]
      apply (div_lt_div_iff_of_pos_right hn').mp
      convert hn using 1 <;> ring
    exact ⟨hd.1, by exact_mod_cast hh'⟩
  obtain ⟨-, htail⟩ := pair_tails_of_small_deficit hP hy he₀ hV hholes
  refine ⟨e, b, B, hE, hdata, hb, hB, hr, hsum, ?_⟩
  intro z hz
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
  have hC : 2 * s - 3 * Y / 2 ≤ 273 / 500 := by
    unfold earlyEnd at ha
    dsimp [s]
    linarith
  intro ε hε
  filter_upwards [(htail p hp q hq).2 ε hε] with n hn z hz hnear
  exact hn z hz ((mul_le_mul_of_nonneg_right (add_le_add hC (le_refl ε))
    (Nat.cast_nonneg n)).trans hnear)

end Erdos361.Row1
