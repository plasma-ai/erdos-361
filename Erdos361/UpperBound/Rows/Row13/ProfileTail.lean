module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row13.PairTail
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passing the physical tail to a fixed quotient along a profile -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361

/-- At positive minimum scale an excessive reverse pair gives a fixed odd quotient and a
half-sized set of physical tails with limiting threshold `u + v - 3 * a / 2`. -/
theorem row13_profile_pair_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u v : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hbudget : 2 * (u + v) ≤ 1 + a)
    (hexcess : a / 2 < windowMass P a u + windowMass P a v) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)) (F : ℕ → ℝ),
      Odd e ∧ ¬ e ∣ 30 ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      Tendsto (fun n => F n / n) U (𝓝 (u + v - 3 * a / 2)) ∧
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → F n ≤ z → z ∈ S n := by
  classical
  let y (n : ℕ) := leastPositive (S n)
  have hy : IsActualPeriod U S y a := by
    refine ⟨hS.mono fun n hn => ?_, hP.scale, ha⟩
    have hne : {z | 0 < z ∧ z ∈ S n}.Nonempty := by
      by_contra h
      have : leastPositive (S n) = 0 := by
        unfold leastPositive
        rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]
      exact (Nat.ne_of_gt hn.2) this
    exact (Nat.sInf_mem hne).2
  let t : Fin 4 → ℝ := ![u, v, u, v]
  have ht₀ : t 0 = u := rfl
  have ht₁ : t 1 = v := rfl
  have ht_nonneg (i : Fin 4) : 0 ≤ t i := by
    fin_cases i <;> assumption
  have ht : ∑ i, t i ≤ 1 + a := by
    simpa only [t, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero, two_mul, add_assoc] using hbudget
  have htarget : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    exact (div_self (by exact_mod_cast hn.ne')).symm
  obtain ⟨T, -, hT, hbudget', horder, hmass⟩ :=
    Shared.inwardTrim U S P y a id 1 4 t hP.toIsProfile hy htarget (by linarith) ht_nonneg ht
  have hsame₀ (n : ℕ) : T 2 n = T 0 n :=
    le_antisymm (horder 2 0 le_rfl n) (horder 0 2 le_rfl n)
  have hsame₁ (n : ℕ) : T 3 n = T 1 n :=
    le_antisymm (horder 3 1 le_rfl n) (horder 1 3 le_rfl n)
  have hbudget₀ : ∀ᶠ n in U, 2 * (T 0 n + T 1 n) + 1 ≤ n + y n := by
    filter_upwards [hbudget'] with n hn
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hn
    change T 0 n + (T 1 n + (T 2 n + (T 3 n + 0))) + 1 ≤ n + y n at hn
    rw [hsame₀ n, hsame₁ n] at hn
    omega
  let M (n : ℕ) := (rowResidues (S n) (y n) (T 0 n)).card +
    (rowResidues (S n) (y n) (T 1 n)).card
  have hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 (windowMass P a u + windowMass P a v)) := by
    simpa only [M, Nat.cast_add, add_div, ht₀, ht₁] using (hmass 0).add (hmass 1)
  let η := windowMass P a u + windowMass P a v - a / 2
  have hη : 0 < η := sub_pos.mpr hexcess
  have hdiff : Tendsto (fun n => (2 * (M n : ℝ) - y n) / n) U (𝓝 (2 * η)) := by
    have hlim := (hM.const_mul 2).sub hy.tendsto
    rw [show 2 * (windowMass P a u + windowMass P a v) - a = 2 * η by dsimp [η]; ring] at hlim
    convert hlim using 1
    ext n
    ring
  have hdiff' := hdiff.eventually (lt_mem_nhds (show η < 2 * η by linarith))
  let Good (n : ℕ) : Prop :=
    0 < n ∧ 0 < y n ∧ y n ∈ S n ∧ n ∉ S n ∧ 30 ∣ n ∧
      2 * (T 0 n + T 1 n) + 1 ≤ n + y n ∧ η < (2 * (M n : ℝ) - y n) / n
  have hgood : ∀ᶠ n in U, Good n := by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hS, hy.mem, hP.omits, hbudget₀, hdiff']
      with n hn hd hyn hmiss hnBud hnDiff
    exact ⟨hn, hd.2, hyn, hmiss, hd.1, hnBud, hnDiff⟩
  let F (e n : ℕ) : ℝ := T 0 n + T 1 n - 3 * (y n : ℝ) / 2 + 2 * e
  let H (e n : ℕ) (C : Finset (ZMod e)) : Prop :=
    Odd e ∧ ¬ e ∣ n ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ (n : ZMod e) ∉ C + C ∧
      (e : ℝ) * (2 * (M n : ℝ) - y n) ≤ y n ∧
      ∀ z : ℕ, (z : ZMod e) ∈ C → F e n ≤ z → z ∈ S n
  have hE (n : ℕ) : ∃ E : ℕ, Good n → ∃ C, H E n C := by
    by_cases h : Good n
    · obtain ⟨hn, hy0, hyn, hmiss, hn30, hb, hnDiff⟩ := h
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hlarge : y n < 2 * M n := by
        rw [lt_div_iff₀ hn'] at hnDiff
        have hmul := mul_pos hη hn'
        exact_mod_cast (show (y n : ℝ) < 2 * (M n : ℝ) by linarith)
      obtain ⟨e, C, -, he, hndvd, hC0, hCsize, hCmiss, heBound, htail⟩ :=
        row13_finite_pair_tail hyn hy0 hmiss hn30 hb hlarge
      refine ⟨e, fun _ => ⟨C, he, hndvd, hC0, hCsize, hCmiss, ?_, htail⟩⟩
      simpa only [M, Nat.cast_add] using heBound
    · exact ⟨0, fun hn => False.elim (h hn)⟩
  choose E hE using hE
  have hEbound : ∀ᶠ n in U, E n ≤ ⌈(a + 1) / η⌉₊ := by
    filter_upwards [hgood, hy.tendsto.eventually (gt_mem_nhds (show a < a + 1 by linarith))]
      with n hn hyn
    obtain ⟨C, -, -, -, -, -, hb, -⟩ := hE n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hb' := div_le_div_of_nonneg_right hb hn'.le
    rw [mul_div_assoc] at hb'
    have hb'' := mul_le_mul_of_nonneg_left hn.2.2.2.2.2.2.le (Nat.cast_nonneg (α := ℝ) (E n))
    have hEη : (E n : ℝ) * η ≤ a + 1 := hb''.trans (hb'.trans hyn.le)
    exact Nat.cast_le.mp (((le_div_iff₀ hη).mpr hEη).trans (Nat.le_ceil _))
  obtain ⟨e, -, he⟩ := Shared.boundedEventuallyConst U E _ hEbound
  have hC (n : ℕ) : ∃ C : Finset (ZMod e), Good n ∧ E n = e → H e n C := by
    by_cases h : Good n ∧ E n = e
    · have hc := hE n h.1
      rw [h.2] at hc
      obtain ⟨C, hc⟩ := hc
      exact ⟨C, fun _ => hc⟩
    · exact ⟨∅, fun hn => False.elim (h hn)⟩
  choose C hC using hC
  have hCo : ∀ᶠ n in U, H e n (C n) := (hgood.and he).mono fun n hn => hC n hn
  obtain ⟨n, hn, hCn⟩ := (hgood.and hCo).exists
  have heOdd : Odd e := hCn.1
  have he0 : 0 < e := by obtain ⟨k, hk⟩ := heOdd; omega
  have : NeZero e := ⟨he0.ne'⟩
  have hndvd : ¬ e ∣ 30 := fun h => hCn.2.1 (h.trans hn.2.2.2.2.1)
  obtain ⟨C₀, hC₀⟩ := Shared.exists_eventually_eq_of_finite U C
  obtain ⟨b, hb⟩ := Shared.exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  have htail : ∀ᶠ n in U, 0 ∈ C₀ ∧ 2 * C₀.card + 1 = e ∧ b ∉ C₀ + C₀ ∧
      ∀ z : ℕ, (z : ZMod e) ∈ C₀ → F e n ≤ z → z ∈ S n := by
    filter_upwards [hCo, hC₀, hb] with n hn hnC hnb
    rw [hnC] at hn
    dsimp only [H] at hn
    rw [hnb] at hn
    exact ⟨hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.2⟩
  obtain ⟨_, hz, hcard, hmiss, -⟩ := htail.exists
  refine ⟨e, b, C₀, F e, heOdd, hndvd, hz, hcard, hmiss, hb, ?_,
    htail.mono fun _ hn => hn.2.2.2⟩
  have hconst : Tendsto (fun n : ℕ => (2 * (e : ℝ)) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
  have hlim := (((hT 0).add (hT 1)).sub ((hy.tendsto.const_mul 3).div_const 2)).add hconst
  have hlim' : Tendsto (fun n => (((T 0 n : ℝ) / n + (T 1 n : ℝ) / n) -
      3 * ((y n : ℝ) / n) / 2) + (2 * (e : ℝ)) / n) U (𝓝 (u + v - 3 * a / 2)) := by
    simpa only [ht₀, ht₁, add_zero] using hlim
  convert hlim' using 1
  ext n
  dsimp only [F]
  ring

end Erdos361
