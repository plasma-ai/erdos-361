module

public import Erdos361.UpperBound.Rows.Row16.R40Pure
public import Erdos361.UpperBound.Rows.Row16.R40TripleTail
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exceptional saturated triples from the R40 pure window -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.Row16

open Certificates.Row16R40Rates (physicalException)

/-- The six quotient orders outside the ordinary threefold rate. -/
def tripleOrders : Finset ℕ := {8, 11, 14, 17, 23, 26}

private theorem pureRate_three : pureRate 3 = 10 / 29 := by
  norm_num [pureRate, Certificates.Row16R40Rates.rate, Certificates.Row16R40Rates.rateAt,
    Certificates.Row16R40Rates.records,
    Certificates.NQ.val, Certificates.NQ.den]

private theorem tripleOrder_of_exception {e : ℕ} (h : physicalException 3 e = true) :
    e ∈ tripleOrders := by
  simpa [physicalException, tripleOrders, List.contains_iff_mem] using h

private theorem triple_dense {S : AddSubmonoid ℕ} {n x T e : ℕ} {C : Finset (ZMod e)}
    (he : e ∈ tripleOrders) (hx : 0 < x) (Q : T2.PowerQuotient S n x T 3 e C)
    (hex : (10 / 29 : ℝ) * x < (rowResidues S x T).card) :
    C.card = (e + 1) / 3 ∧
      ((C.card : ℝ) - 1 / 4) * x < (e : ℝ) * (rowResidues S x T).card := by
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr Q.order_pos
  have hxR : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hcard : (((rowResidues S x T).card : ℕ) : ℝ) * e ≤ (C.card : ℝ) * x :=
    by exact_mod_cast Q.capacity
  have hsmall : (10 / 29 : ℝ) * e < C.card := by
    apply lt_of_mul_lt_mul_right _ hxR.le
    calc
      _ = (10 / 29 : ℝ) * x * e := by ring
      _ < (C.card : ℝ) * x := (mul_lt_mul_of_pos_right hex heR).trans_le hcard
  have hnat : 10 * e < 29 * C.card := by
    exact_mod_cast (show (10 : ℝ) * e < 29 * C.card by linarith only [hsmall])
  have hrank := Q.rank
  have hsize : C.card = (e + 1) / 3 := by
    simp only [tripleOrders, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨hsize, ?_⟩
  have hgap : (C.card : ℝ) - 1 / 4 < (10 / 29 : ℝ) * e := by
    rw [hsize]
    simp only [tripleOrders, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc
    _ < (10 / 29 : ℝ) * e * x := mul_lt_mul_of_pos_right hgap hxR
    _ = (10 / 29 : ℝ) * x * e := by ring
    _ < _ := by simpa only [mul_comm (e : ℝ)] using mul_lt_mul_of_pos_right hex heR

/-- A strict excess in the actual budgeted triple window stabilizes its quotient,
support and low vacancy along the ultrafilter. -/
theorem r40_triple_quotient_atCutoffs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {T : ℕ → ℕ}
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (homit : ∀ᶠ n in U, n ∉ S n)
    (hbudget : ∀ᶠ n in U, 3 * T n + 1 ≤ n + leastPositive (S n))
    (hex : ∀ᶠ n in U, pureRate 3 * (leastPositive (S n) : ℝ) <
      (rowResidues (S n) (leastPositive (S n)) (T n)).card) :
    ∃ (e : ℕ) (C : Finset (ZMod e)), e ∈ tripleOrders ∧ C.card = (e + 1) / 3 ∧ 0 ∈ C ∧
      e - (e + 1) / 3 ≤ (C + C).card ∧
      ∀ᶠ n in U, T2.PowerQuotient (S n) n (leastPositive (S n)) (T n) 3 e C ∧
        ((C.card : ℝ) - 1 / 4) * leastPositive (S n) <
          (e : ℝ) * (rowResidues (S n) (leastPositive (S n)) (T n)).card := by
  classical
  let x := fun n => leastPositive (S n)
  let E := {e : ℕ // e ∈ tripleOrders}
  have hraw : ∀ᶠ n in U, ∃ (e : E) (C : Finset (ZMod e.val)),
      T2.PowerQuotient (S n) n (x n) (T n) 3 e.val C ∧
      (10 / 29 : ℝ) * x n < (rowResidues (S n) (x n) (T n)).card := by
    filter_upwards [hbudget, hex, hS, homit] with n hbn hln hSn hOn
    rcases r40_pure_or_exception hSn.1 (Row2.leastPositive_mem hSn.2) hSn.2 hOn
      (by decide) (by decide) hbn with h | ⟨e, C, he, Q, _⟩
    · exact (h.not_gt hln).elim
    · rw [pureRate_three] at hln
      exact ⟨⟨e, tripleOrder_of_exception he⟩, C, Q, hln⟩
  obtain ⟨e, he⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hraw
  have he₀ : 0 < e.val := by
    have hm := e.property
    simp only [tripleOrders, Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  let : NeZero e.val := ⟨he₀.ne'⟩
  obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp he
  obtain ⟨n, ⟨Q, hEx⟩, ⟨_, hn⟩⟩ := (hC.and hS).exists
  have hsize := (triple_dense e.property hn Q hEx).1
  have hhalf := Q.partial_rank 2 (by decide) (by decide)
  rw [two_nsmul] at hhalf
  have heq : e.val + 1 = 3 * ((e.val + 1) / 3) := by
    have hm := e.property
    simp only [tripleOrders, Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have hcard : e.val - (e.val + 1) / 3 ≤ (C + C).card := by omega
  refine ⟨e.val, C, e.property, hsize, Q.zero, hcard, ?_⟩
  filter_upwards [hC, hS] with n hn hs
  exact ⟨hn.1, (triple_dense e.property hs.2 hn.1 hn.2).2⟩

/-- A pure threefold window above the R40 rate has one of six saturated quotient
orders. Every label in the doubled support has a complete physical tail. -/
theorem r40_triple_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a) (ht : 0 ≤ t)
    (hbudget : 3 * t ≤ 1 + a) (hex : (10 / 29) * a < windowMass P a t) :
    ∃ (e : ℕ) (C : Finset (ZMod e)), e ∈ tripleOrders ∧
      C.card = (e + 1) / 3 ∧ 0 ∈ C ∧
      e - (e + 1) / 3 ≤ (C + C).card ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) ∉ (3 : ℕ) • C) ∧
      ∀ c ∈ C + C, LabelTail U S e c (2 * t - 3 * a / 2) := by
  classical
  let x := fun n => leastPositive (S n)
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, _, hT, hbud, hsame, hmass⟩ := Shared.inwardTrim U S P x a (fun n => n) 1 3 (fun _ => t)
    hP.toIsProfile hx hone (by linarith only [ha]) (fun _ => ht)
    (by simpa [nsmul_eq_mul] using hbudget)
  let i : Fin 3 := 0
  have hTbud : ∀ᶠ n in U, 3 * T i n + 1 ≤ n + x n := by
    filter_upwards [hbud] with n hn
    have heq (j : Fin 3) : T j n = T i n := le_antisymm (hsame j i le_rfl n) (hsame i j le_rfl n)
    simpa only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id] using hn
  have hlarge := (hx.tendsto.const_mul (10 / 29 : ℝ)).eventually_lt (hmass i) hex
  have hlarge' : ∀ᶠ n in U, pureRate 3 * (x n : ℝ) < (rowResidues (S n) (x n) (T i n)).card := by
    filter_upwards [hlarge, hP.le_atTop (eventually_gt_atTop 0)] with n hln hn
    change (10 / 29 : ℝ) * ((x n : ℝ) / n) <
      (rowResidues (S n) (x n) (T i n)).card / (n : ℝ) at hln
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at hln
    simpa only [pureRate_three] using hln
  obtain ⟨e, C, he, hsize, hz, hcard, hC⟩ := r40_triple_quotient_atCutoffs hS hP.omits hTbud hlarge'
  obtain ⟨_, Q, _⟩ := hC.exists
  refine ⟨e, C, he, hsize, hz, hcard, hC.mono (fun _ hn => hn.1.omits), ?_⟩
  apply r40_denseWindow_tails hP.le_atTop Q.order_pos hx (hT i)
  exact hC.mono fun _ hn => ⟨hn.1.order_dvd, hn.1.projection, hn.2⟩

end Erdos361.Row16
