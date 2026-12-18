module

public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.Certificates.A15Powers.HighSeven

import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Quotient ranks and physical samples at a seventh-window violation -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.A15

open Shared Certificates.A15Powers

private theorem rankChecked : ∀ (e : Fin 30) (r : Fin 6), 0 < e.val → ¬ e.val ∣ 420 →
    e.val < 6 * r.val → 7 * r.val ≤ e.val + 5 → sevenRanks.contains (e.val, r.val) = true := by
  decide +kernel

private theorem seven_rank {e r : ℕ} (he : 0 < e) (hc : ¬ e ∣ 420)
    (hr : e < 6 * r) (hs : 7 * r ≤ e + 5) : (e, r) ∈ sevenRanks :=
  List.contains_iff_mem.mp (rankChecked ⟨e, by omega⟩ ⟨r, by omega⟩ he hc hr hs)

/-- The actual seventh power in the stabilizer quotient of the trimmed input. -/
def ActualHighSeven (S : AddSubmonoid ℕ) (n x e T : ℕ) : Prop :=
  let Q := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
  let W := sumFinset (fun _ : Fin 7 => Q)
  0 < e ∧ e ∣ x ∧ (n : ZMod e) ∉ W ∧ Aperiodic W ∧ (e, Q.card) ∈ sevenRanks

private theorem finite_seven_quotient {S : AddSubmonoid ℕ} {n x T : ℕ}
    (hn : n ∉ S) (hclass : 420 ∣ n) (hx : x ∈ S) (hx₀ : 0 < x)
    (hbudget : 7 * T + 1 ≤ n + x) (hstrict : x < 6 * (rowResidues S x T).card) :
    ∃ e, ActualHighSeven S n x e T := by
  classical
  have : NeZero x := ⟨hx₀.ne'⟩
  let R := rowResidues S x T
  have hR : (0 : ZMod x) ∈ R := zero_mem_rowResidues S x T
  have hmiss : (n : ZMod x) ∉ sumFinset (fun _ : Fin 7 => R) := by
    apply wordOmission S n x 7 (fun _ => T) hn hx hx₀
    simpa [Finset.sum_const, mul_comm] using hbudget
  obtain ⟨e, he, he₀, hpre, haper, _, _, hcard⟩ :=
    kneserZModQuotient x 7 (fun _ => R) (by decide) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  let W := sumFinset (fun _ : Fin 7 => Q)
  have hzero : (0 : ZMod e) ∈ Q := Finset.mem_image.mpr ⟨0, hR, ZMod.cast_zero⟩
  have hQmiss := mt (hpre (n : ZMod x)).mpr hmiss
  rw [ZMod.cast_natCast he n] at hQmiss
  change (n : ZMod e) ∉ W at hQmiss
  have hD : ¬ e ∣ 420 := by
    intro hd
    apply hQmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hzero, by simp⟩
  have hW : W.card < e := by simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hQmiss
  have hsmall : 7 * Q.card ≤ W.card + 6 := by
    have h := sum_card_le_of_aperiodic (k := 7) (by decide) (fun _ => Q)
      (fun _ => ⟨0, hzero⟩) haper
    simpa [Finset.sum_const, mul_comm] using h
  have hsize : R.card * e ≤ Q.card * x := hcard 0
  have hstrict' : e * x < (6 * Q.card) * x := calc
    _ = x * e := Nat.mul_comm _ _
    _ < (6 * R.card) * e := Nat.mul_lt_mul_of_pos_right hstrict he₀
    _ = 6 * (R.card * e) := by ring
    _ ≤ 6 * (Q.card * x) := Nat.mul_le_mul_left _ hsize
    _ = _ := by ring
  exact ⟨e, he₀, he, hQmiss, haper,
    seven_rank (r := Q.card) he₀ hD (Nat.lt_of_mul_lt_mul_right hstrict') (by omega)⟩

private theorem trim_strict_seven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x : ℕ → ℕ} {a t : ℝ} (hP : StandingProfile U S P a)
    (hx : IsActualPeriod U S x a) (ht : 0 ≤ t) (hbudget : 7 * t ≤ 1 + a)
    (hstrict : a / 6 < windowMass P a t) :
    ∃ (T : ℕ → ℕ), Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 (windowMass P a t)) ∧
      (∀ᶠ n in U, 7 * T n + 1 ≤ n + x n) ∧
      ∀ᶠ n in U, x n < 6 * (rowResidues (S n) (x n) (T n)).card := by
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨W, _, hlim, hbud, horder, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 7
    (fun _ => t) hP.toIsProfile hx hone (by linarith [hx.pos]) (fun _ => ht)
    (by simpa [Finset.sum_const, mul_comm] using hbudget)
  have hsame (i : Fin 7) (n : ℕ) : W i n = W 0 n :=
    le_antisymm (horder i 0 le_rfl n) (horder 0 i le_rfl n)
  have hbud' : ∀ᶠ n in U, 7 * W 0 n + 1 ≤ n + x n := by
    filter_upwards [hbud] with n hb
    simp only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    exact hb
  have hdiff := ((hmass 0).const_mul (6 : ℝ)).sub hx.tendsto
  have hpositive : 0 < 6 * windowMass P a t - a := by linarith only [hstrict]
  have hstrict' : ∀ᶠ n in U, x n < 6 * (rowResidues (S n) (x n) (W 0 n)).card := by
    filter_upwards [hdiff.eventually (lt_mem_nhds hpositive), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h : ((x n : ℝ) / n) < 6 * (((rowResidues (S n) (x n) (W 0 n)).card : ℝ) / n) :=
      sub_pos.mp hn
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at h
    exact_mod_cast h
  exact ⟨W 0, hlim 0, hmass 0, hbud', hstrict'⟩

private theorem order_le : sevenRanks.all (fun p => decide (p.1 ≤ 23)) = true := by decide +kernel

/-- A limiting strict violation realizes one fixed quotient, actual target and input support. -/
theorem exists_highSeven_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x : ℕ → ℕ} {a t : ℝ} (hP : StandingProfile U S P a) (hx : IsActualPeriod U S x a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < x n) (ht : 0 ≤ t) (hbudget : 7 * t ≤ 1 + a)
    (hstrict : a / 6 < windowMass P a t) :
    ∃ (e : ℕ) (T : ℕ → ℕ) (b : ZMod e) (Q : Finset (ZMod e)),
      0 < e ∧ (e, Q.card) ∈ sevenRanks ∧ (0 : ZMod e) ∈ Q ∧
      b ∉ sumFinset (fun _ : Fin 7 => Q) ∧ Aperiodic (sumFinset (fun _ : Fin 7 => Q)) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n)
        U (𝓝 (windowMass P a t)) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < x n ∧ e ∣ x n ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q := by
  obtain ⟨T, hlim, hmass, hbud, hstrict'⟩ := trim_strict_seven hP hx ht hbudget hstrict
  let good (n e : ℕ) := ActualHighSeven (S n) n (x n) e (T n)
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hx.mem, hbud, hstrict'] with n hc hn hxmem hb hm
    exact finite_seven_quotient hn hc.1 hxmem hc.2 hb hm
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hstop : ∀ᶠ n in U, eₙ n ≤ 23 := hgood.mono fun _ h => by
    obtain ⟨_, _, _, _, hr⟩ := h
    exact of_decide_eq_true (List.all_eq_true.mp order_le _ hr)
  obtain ⟨e, _, hconst⟩ := boundedEventuallyConst U eₙ 23 hstop
  have hfixed : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, hgood] with n hn hg
    simpa only [hn] using hg
  have he : 0 < e := hfixed.exists.choose_spec.1
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨n, hQn, hbn, hact⟩ := (hQ.and (hb.and hfixed)).exists
  obtain ⟨_, _, hmm, haper, hr⟩ := hact
  let Qn := (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)
  have hr' : (e, Qn.card) ∈ sevenRanks := hr
  have hm' : (n : ZMod e) ∉ sumFinset (fun _ : Fin 7 => Qn) := hmm
  have ha' : Aperiodic (sumFinset (fun _ : Fin 7 => Qn)) := haper
  change Qn = Q at hQn
  rw [hQn, hbn] at hm'
  rw [hQn] at ha' hr'
  have hQ₀ : (0 : ZMod e) ∈ Q := hQn ▸
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  refine ⟨e, T, b, Q, he, hr', hQ₀, hm', ha', hlim, hmass, ?_⟩
  filter_upwards [hb, hclass, hfixed, hQ] with n hbn hcl hact hQn
  exact ⟨hbn, hcl.2, hact.2.1, hQn⟩

end Erdos361.A15
