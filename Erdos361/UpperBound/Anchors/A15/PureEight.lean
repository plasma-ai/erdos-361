module

public import Erdos361.UpperBound.Shared.KneserQuotient
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exceptional quotients for the all-420 pure-eight cap -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A15

open Shared
open OpenMathAgents (sumFinset)

private theorem eightRankCheck : ∀ (e : Fin 21) (r : Fin 4), 0 < e.val → ¬e.val ∣ 420 →
    31 * e.val < 200 * r.val →
    (if e.val % 2 = 0 then 8 * r.val ≤ e.val + 4 else 8 * r.val ≤ e.val + 5) →
    (e.val = 11 ∧ r.val = 2) ∨ (e.val = 19 ∧ r.val = 3) := by decide +kernel

/-- The rounded half-word ranks on multiples of `420` leave just two orders at a
strict violation of the pure-eight cap `31/200`. -/
theorem eight_rank_cases {e r : ℕ} (he : 0 < e) (hclass : ¬e ∣ 420)
    (hstrict : 31 * e < 200 * r) (hodd : Odd e → 8 * r ≤ e + 5)
    (heven : Even e → 8 * r ≤ e + 4) : (e = 11 ∧ r = 2) ∨ (e = 19 ∧ r = 3) := by
  have hcap : 8 * r ≤ e + 5 := by
    rcases Nat.even_or_odd e with he' | ho'
    · exact (heven he').trans (by omega)
    · exact hodd ho'
  have hes : e < 21 := by omega
  have hrs : r < 4 := by omega
  refine eightRankCheck ⟨e, hes⟩ ⟨r, hrs⟩ he hclass hstrict ?_
  change (if e % 2 = 0 then 8 * r ≤ e + 4 else 8 * r ≤ e + 5)
  split
  · rename_i h
    exact heven (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
  · exact hcap

/-- The actual quotient of the eighth projected power, with the exceptional ranks. -/
def ActualEightfoldQuotient (S : AddSubmonoid ℕ) (n x e T : ℕ) : Prop :=
  let R := rowResidues S x T
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  let W := sumFinset (fun _ : Fin 8 => Q)
  0 < e ∧ e ∣ x ∧ (n : ZMod e) ∉ W ∧ Aperiodic W ∧
    (∀ r : ZMod x, r ∈ sumFinset (fun _ : Fin 8 => R) ↔ (r.cast : ZMod e) ∈ W) ∧
    ((e = 11 ∧ Q.card = 2) ∨ (e = 19 ∧ Q.card = 3))

private theorem eight_is_double_four {e : ℕ} (Q : Finset (ZMod e)) :
    sumFinset (fun _ : Fin 8 => Q) =
      sumFinset (fun _ : Fin 4 => Q) + sumFinset (fun _ : Fin 4 => Q) := by
  change 0 + Q + Q + Q + Q + Q + Q + Q + Q =
    (0 + Q + Q + Q + Q) + (0 + Q + Q + Q + Q)
  simp [add_assoc]

/-- A finite strict eightfold violation on multiples of `420` has an actual quotient
of order 11 and rank two, or of order 19 and rank three. -/
theorem finite_eight_violation_has_quotient {S : AddSubmonoid ℕ} {n x T : ℕ}
    (hn : n ∉ S) (hclass : 420 ∣ n) (hx : x ∈ S) (hx₀ : 0 < x)
    (hbudget : 8 * T + 1 ≤ n + x) (hstrict : 31 * x < 200 * (rowResidues S x T).card) :
    ∃ e, ActualEightfoldQuotient S n x e T := by
  classical
  have : NeZero x := ⟨hx₀.ne'⟩
  let R := rowResidues S x T
  have hR : (0 : ZMod x) ∈ R := zero_mem_rowResidues S x T
  have hmiss : (n : ZMod x) ∉ sumFinset (fun _ : Fin 8 => R) := by
    apply wordOmission S n x 8 (fun _ => T) hn hx hx₀
    simpa [Finset.sum_const, mul_comm] using hbudget
  obtain ⟨e, he, he₀, hpre, haper, hpartial, _, hcard⟩ :=
    kneserZModQuotient x 8 (fun _ => R) (by decide) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  let H := sumFinset (fun _ : Fin 4 => Q)
  have hzero : (0 : ZMod e) ∈ Q := Finset.mem_image.mpr ⟨0, hR, ZMod.cast_zero⟩
  have hQmiss := mt (hpre (n : ZMod x)).mpr hmiss
  rw [ZMod.cast_natCast he n] at hQmiss
  change (n : ZMod e) ∉ sumFinset (fun _ : Fin 8 => Q) at hQmiss
  have hD : ¬e ∣ 420 := by
    intro hd
    apply hQmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)]
    exact (OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hzero, by simp⟩
  have hhalfmiss : (n : ZMod e) ∉ H + H := by
    change (n : ZMod e) ∉ sumFinset (fun _ : Fin 4 => Q) + sumFinset (fun _ : Fin 4 => Q)
    rwa [← eight_is_double_four Q]
  have hhalf := halfWordZMod e n H hhalfmiss
  have hnEven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hclass)
  have hsmall : 4 * Q.card ≤ H.card + 3 := by
    have h := (hpartial 4 (by decide) (by decide)).2
    change (∑ _ : Fin 4, Q.card) ≤ H.card + (4 - 1) at h
    simpa [Finset.sum_const, mul_comm] using h
  have hsize : R.card * e ≤ Q.card * x := hcard 0
  have hstrict' : (31 * e) * x < (200 * Q.card) * x := calc
    (31 * e) * x = (31 * x) * e := by ring
    _ < (200 * R.card) * e := Nat.mul_lt_mul_of_pos_right hstrict he₀
    _ = 200 * (R.card * e) := by ring
    _ ≤ 200 * (Q.card * x) := Nat.mul_le_mul_left _ hsize
    _ = (200 * Q.card) * x := by ring
  have hrank := eight_rank_cases he₀ hD (Nat.lt_of_mul_lt_mul_right hstrict')
    (fun ho => by have := hhalf.1 ho; omega)
    (fun he' => by have := hhalf.2 he' hnEven; omega)
  exact ⟨e, he₀, he, hQmiss, haper, hpre, hrank⟩

/-- A limiting pure-eight violation realizes a single exceptional quotient after trimming
the eight equal samples to the finite word budget. -/
theorem exists_actualEightfold_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ht : 0 ≤ t) (hbudget : 8 * t ≤ 1 + a)
    (hstrict : (31 / 200 : ℝ) * a < windowMass P a t) :
    ∃ (e : ℕ) (T : ℕ → ℕ), (e = 11 ∨ e = 19) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
        U (𝓝 (windowMass P a t)) ∧
      ∀ᶠ n in U, 8 * T n + 1 ≤ n + leastPositive (S n) ∧
        31 * leastPositive (S n) < 200 * (rowResidues (S n) (leastPositive (S n)) (T n)).card ∧
        ActualEightfoldQuotient (S n) n (leastPositive (S n)) e (T n) := by
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨W, _, hlim, hbud, horder, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 8
    (fun _ => t) hP.toIsProfile hx hone (by linarith) (fun _ => ht)
    (by simpa [Finset.sum_const, mul_comm] using hbudget)
  have hsame (i : Fin 8) (n : ℕ) : W i n = W 0 n :=
    le_antisymm (horder i 0 le_rfl n) (horder 0 i le_rfl n)
  have hbud' : ∀ᶠ n in U, 8 * W 0 n + 1 ≤ n + x n := by
    filter_upwards [hbud] with n hb
    simp only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    exact hb
  have hdiff := ((hmass 0).const_mul (200 : ℝ)).sub (hx.tendsto.const_mul (31 : ℝ))
  have hpositive : 0 < 200 * windowMass P a t - 31 * a := by linarith
  have hbig := hdiff.eventually (lt_mem_nhds hpositive)
  have hstrict' : ∀ᶠ n in U, 31 * x n < 200 * (rowResidues (S n) (x n) (W 0 n)).card := by
    filter_upwards [hbig, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h : (31 : ℝ) * ((x n : ℝ) / n) <
        200 * (((rowResidues (S n) (x n) (W 0 n)).card : ℝ) / n) := sub_pos.mp hn
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at h
    exact_mod_cast h
  let good (n e : ℕ) := ActualEightfoldQuotient (S n) n (x n) e (W 0 n)
  have horderCases {n e : ℕ} (h : good n e) : e = 11 ∨ e = 19 := by
    obtain ⟨_, _, _, _, _, he⟩ := h
    exact he.imp And.left And.left
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hx.mem, hbud', hstrict'] with n hc hn hxmem hb hm
    exact finite_eight_violation_has_quotient hn hc.1 hxmem hc.2 hb hm
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hstop : ∀ᶠ n in U, eₙ n ≤ 19 := hgood.mono fun _ h => by
    rcases horderCases h with he | he <;> omega
  obtain ⟨e, _, hconst⟩ := boundedEventuallyConst U eₙ 19 hstop
  have hgood' : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, hgood] with n hn hg
    simpa only [hn] using hg
  refine ⟨e, W 0, horderCases hgood'.exists.choose_spec, hlim 0, hmass 0, ?_⟩
  filter_upwards [hbud', hstrict', hgood'] with n hb hh hg
  exact ⟨hb, hh, hg⟩

end Erdos361.A15
