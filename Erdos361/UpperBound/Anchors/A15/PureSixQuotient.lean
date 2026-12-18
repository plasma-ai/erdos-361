module

public import Erdos361.UpperBound.Shared.KneserQuotient
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Actual quotient ranks at a violation of the all-420 pure-six cap -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.A15

open Shared

private theorem sixRankCheck : ∀ (e : Fin 34) (r : Fin 7),
    0 < e.val → ¬ e.val ∣ 420 → 2 * e.val < 11 * r.val →
    (if e.val % 2 = 0 then 6 * r.val ≤ e.val + 2 else 6 * r.val ≤ e.val + 3) →
    (e.val = 9 ∧ r.val = 2) ∨ (e.val = 16 ∧ r.val = 3) ∨ (e.val = 27 ∧ r.val = 5) := by
  decide +kernel

/-- The rounded complementary half-word ranks leave three possible orders at a
strict violation of the ordinary pure-six rate. -/
theorem six_rank_cases {e r : ℕ} (he : 0 < e) (hclass : ¬ e ∣ 420)
    (hstrict : 2 * e < 11 * r) (hodd : Odd e → 6 * r ≤ e + 3)
    (heven : Even e → 6 * r ≤ e + 2) :
    (e = 9 ∧ r = 2) ∨ (e = 16 ∧ r = 3) ∨ (e = 27 ∧ r = 5) := by
  have hcap : 6 * r ≤ e + 3 := by
    rcases Nat.even_or_odd e with he' | ho'
    · exact (heven he').trans (by omega)
    · exact hodd ho'
  have hes : e < 34 := by omega
  have hrs : r < 7 := by omega
  refine sixRankCheck ⟨e, hes⟩ ⟨r, hrs⟩ he hclass hstrict ?_
  change (if e % 2 = 0 then 6 * r ≤ e + 2 else 6 * r ≤ e + 3)
  split
  · rename_i h
    exact heven (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
  · exact hcap

/-- The actual quotient of the sixth projected power, with the exceptional ranks. -/
def ActualSixfoldQuotient (S : AddSubmonoid ℕ) (n x e T : ℕ) : Prop :=
  let R := rowResidues S x T
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  let W := sumFinset (fun _ : Fin 6 => Q)
  0 < e ∧ e ∣ x ∧ (n : ZMod e) ∉ W ∧ Aperiodic W ∧
    (∀ r : ZMod x, r ∈ sumFinset (fun _ : Fin 6 => R) ↔ (r.cast : ZMod e) ∈ W) ∧
    ((e = 9 ∧ Q.card = 2) ∨ (e = 16 ∧ Q.card = 3) ∨ (e = 27 ∧ Q.card = 5))

private theorem six_is_double_three {e : ℕ} (Q : Finset (ZMod e)) :
    sumFinset (fun _ : Fin 6 => Q) =
      sumFinset (fun _ : Fin 3 => Q) + sumFinset (fun _ : Fin 3 => Q) := by
  change 0 + Q + Q + Q + Q + Q + Q = (0 + Q + Q + Q) + (0 + Q + Q + Q)
  simp [add_assoc]

/-- The actual sixth-power quotient carries the sharpened half-word ranks and
the fiber cardinality bound. -/
theorem sixfold_quotient_data {S : AddSubmonoid ℕ} {n x T : ℕ}
    (hn : n ∉ S) (hclass : 420 ∣ n) (hx : x ∈ S) (hx₀ : 0 < x)
    (hbudget : 6 * T + 1 ≤ n + x) :
    let R := rowResidues S x T
    ∃ e, let Q := R.image (ZMod.cast : ZMod x → ZMod e)
      let W := sumFinset (fun _ : Fin 6 => Q)
      0 < e ∧ e ∣ x ∧ (n : ZMod e) ∉ W ∧ Aperiodic W ∧
        (∀ r : ZMod x, r ∈ sumFinset (fun _ : Fin 6 => R) ↔ (r.cast : ZMod e) ∈ W) ∧
        (¬ e ∣ 420) ∧ (Odd e → 6 * Q.card ≤ e + 3) ∧
        (Even e → 6 * Q.card ≤ e + 2) ∧ R.card * e ≤ Q.card * x := by
  classical
  have : NeZero x := ⟨hx₀.ne'⟩
  let R := rowResidues S x T
  have hR : (0 : ZMod x) ∈ R := zero_mem_rowResidues S x T
  have hmiss : (n : ZMod x) ∉ sumFinset (fun _ : Fin 6 => R) := by
    apply wordOmission S n x 6 (fun _ => T) hn hx hx₀
    simpa [Finset.sum_const, mul_comm] using hbudget
  obtain ⟨e, he, he₀, hpre, haper, hpartial, _, hcard⟩ :=
    kneserZModQuotient x 6 (fun _ => R) (by decide) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  let H := sumFinset (fun _ : Fin 3 => Q)
  have hzero : (0 : ZMod e) ∈ Q := Finset.mem_image.mpr ⟨0, hR, ZMod.cast_zero⟩
  have hQmiss := mt (hpre (n : ZMod x)).mpr hmiss
  rw [ZMod.cast_natCast he n] at hQmiss
  change (n : ZMod e) ∉ sumFinset (fun _ : Fin 6 => Q) at hQmiss
  have hD : ¬ e ∣ 420 := by
    intro hd
    apply hQmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hzero, by simp⟩
  have hhalfmiss : (n : ZMod e) ∉ H + H := by
    change (n : ZMod e) ∉ sumFinset (fun _ : Fin 3 => Q) + sumFinset (fun _ : Fin 3 => Q)
    rwa [← six_is_double_three Q]
  have hhalf := halfWordZMod e n H hhalfmiss
  have hnEven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hclass)
  have hsmall : 3 * Q.card ≤ H.card + 2 := by
    have h := (hpartial 3 (by decide) (by decide)).2
    change (∑ _ : Fin 3, Q.card) ≤ H.card + (3 - 1) at h
    simpa [Finset.sum_const, mul_comm] using h
  exact ⟨e, he₀, he, hQmiss, haper, hpre, hD,
    (fun ho => by change 6 * Q.card ≤ e + 3; have := hhalf.1 ho; omega),
    (fun he' => by change 6 * Q.card ≤ e + 2; have := hhalf.2 he' hnEven; omega), hcard 0⟩

/-- A finite strict violation of the sixfold cap on multiples of `420` has an
actual quotient of the listed orders and ranks. -/
theorem finite_six_violation_has_quotient {S : AddSubmonoid ℕ} {n x T : ℕ}
    (hn : n ∉ S) (hclass : 420 ∣ n) (hx : x ∈ S) (hx₀ : 0 < x)
    (hbudget : 6 * T + 1 ≤ n + x) (hstrict : 2 * x < 11 * (rowResidues S x T).card) :
    ∃ e, ActualSixfoldQuotient S n x e T := by
  obtain ⟨e, he₀, he, hmiss, haper, hpre, hD, hodd, heven, hsize⟩ :=
    sixfold_quotient_data hn hclass hx hx₀ hbudget
  let R := rowResidues S x T
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  have hstrict' : (2 * e) * x < (11 * Q.card) * x := calc
    (2 * e) * x = (2 * x) * e := by ring
    _ < (11 * R.card) * e := Nat.mul_lt_mul_of_pos_right hstrict he₀
    _ = 11 * (R.card * e) := by ring
    _ ≤ 11 * (Q.card * x) := Nat.mul_le_mul_left _ hsize
    _ = (11 * Q.card) * x := by ring
  have hrank := six_rank_cases he₀ hD (Nat.lt_of_mul_lt_mul_right hstrict') hodd heven
  exact ⟨e, he₀, he, hmiss, haper, hpre, hrank⟩

/-- Equal inward trimming realizes a strict projected sixfold excess at integer
cutoffs satisfying the finite word budget. -/
theorem trim_strict_sixfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x : ℕ → ℕ} {a t : ℝ} {p q : ℕ} (hP : StandingProfile U S P a)
    (hx : IsActualPeriod U S x a)
    (ht : 0 ≤ t) (hbudget : 6 * t ≤ 1 + a)
    (hstrict : (p : ℝ) * a < (q : ℝ) * windowMass P a t) :
    ∃ (T : ℕ → ℕ), Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n)
        U (𝓝 (windowMass P a t)) ∧
      (∀ᶠ n in U, 6 * T n + 1 ≤ n + x n) ∧
      ∀ᶠ n in U, p * x n < q * (rowResidues (S n) (x n) (T n)).card := by
  have ha := hx.pos
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨W, _, hlim, hbud, horder, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 6
    (fun _ => t) hP.toIsProfile hx hone (by linarith) (fun _ => ht)
    (by simpa [Finset.sum_const, mul_comm] using hbudget)
  have hsame (i : Fin 6) (n : ℕ) : W i n = W 0 n :=
    le_antisymm (horder i 0 le_rfl n) (horder 0 i le_rfl n)
  have hbud' : ∀ᶠ n in U, 6 * W 0 n + 1 ≤ n + x n := by
    filter_upwards [hbud] with n hb
    simp only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    exact hb
  have hdiff := ((hmass 0).const_mul (q : ℝ)).sub (hx.tendsto.const_mul (p : ℝ))
  have hpositive : 0 < (q : ℝ) * windowMass P a t - (p : ℝ) * a := sub_pos.mpr hstrict
  have hbig := hdiff.eventually (lt_mem_nhds hpositive)
  have hstrict' : ∀ᶠ n in U, p * x n < q * (rowResidues (S n) (x n) (W 0 n)).card := by
    filter_upwards [hbig, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h : (p : ℝ) * ((x n : ℝ) / n) <
        (q : ℝ) * (((rowResidues (S n) (x n) (W 0 n)).card : ℝ) / n) := sub_pos.mp hn
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at h
    exact_mod_cast h
  exact ⟨W 0, hlim 0, hmass 0, hbud', hstrict'⟩

/-- A limiting strict sixfold violation realizes one fixed actual quotient. -/
theorem exists_actualSixfold_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ht : 0 ≤ t) (hbudget : 6 * t ≤ 1 + a)
    (hstrict : (2 / 11 : ℝ) * a < windowMass P a t) :
    ∃ (e : ℕ) (T : ℕ → ℕ), (e = 9 ∨ e = 16 ∨ e = 27) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
        U (𝓝 (windowMass P a t)) ∧
      ∀ᶠ n in U, ActualSixfoldQuotient (S n) n (leastPositive (S n)) e (T n) := by
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  obtain ⟨T, hlim, hmass, hbud', hstrict'⟩ :=
    trim_strict_sixfold (p := 2) (q := 11) hP hx ht hbudget (by norm_num; linarith)
  let good (n e : ℕ) := ActualSixfoldQuotient (S n) n (x n) e (T n)
  have horderCases {n e : ℕ} (h : good n e) : e = 9 ∨ e = 16 ∨ e = 27 := by
    obtain ⟨_, _, _, _, _, he⟩ := h
    exact he.imp And.left (fun h => h.imp And.left And.left)
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hx.mem, hbud', hstrict'] with n hc hn hxmem hb hm
    exact finite_six_violation_has_quotient hn hc.1 hxmem hc.2 hb hm
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hstop : ∀ᶠ n in U, eₙ n ≤ 27 := hgood.mono fun _ h => by
    rcases horderCases h with he | he | he <;> omega
  obtain ⟨e, _, hconst⟩ := boundedEventuallyConst U eₙ 27 hstop
  have hgood' : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, hgood] with n hn hg
    simpa only [hn] using hg
  exact ⟨e, T, horderCases hgood'.exists.choose_spec, hlim, hmass, hgood'⟩

end Erdos361.A15
