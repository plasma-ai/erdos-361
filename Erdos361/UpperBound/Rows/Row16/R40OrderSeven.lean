module

public import Erdos361.UpperBound.Rows.Row16.R40OrderSevenWidths
public import Erdos361.UpperBound.Rows.Row16.R40Pure
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.Outer.Kneser
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical elimination of the fourth and fifth pure quotient exceptions -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row16

open Shared T2
open Certificates.Row16R40Rates (physicalException)

private theorem quarter_le_r40_rate {h : ℕ} (hh : h = 4 ∨ h = 5) : (1 / 4 : ℝ) ≤ pureRate h := by
  rcases hh with rfl | rfl <;> norm_num [pureRate, Certificates.Row16R40Rates.rate,
    Certificates.Row16R40Rates.rateAt, Certificates.Row16R40Rates.records, Certificates.NQ.val,
    Certificates.NQ.den]

private theorem seven_pair_halfFull {S : AddSubmonoid ℕ} {x T : ℕ} {r : ZMod 7}
    (hxS : x ∈ S) (hx : 0 < x) (h7 : 7 ∣ x) (hr : r ≠ 0)
    (hprojection : ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 7)) = {0, r})
    (hdense : (x : ℝ) / 4 < (rowResidues S x T).card) :
    ∀ u ∈ ({0, r} : Finset (ZMod 7)), x / 7 < 2 * (windowFiber S x 7 T u).card := by
  classical
  have hsum := Shared.sum_card_windowFiber (T := T) hxS hx h7
  rw [hprojection, Finset.sum_pair hr.symm] at hsum
  have hA := Shared.card_windowFiber_le_div (S := S) (by decide : 0 < 7) h7 T (0 : ZMod 7)
  have hB := Shared.card_windowFiber_le_div (S := S) (by decide : 0 < 7) h7 T r
  have hdiv : (x / 7) * 7 = x := Nat.div_mul_cancel h7
  have hR : (x : ℝ) = ((x / 7 : ℕ) : ℝ) * 7 := by exact_mod_cast hdiv.symm
  have hDenseNat : 7 * (x / 7) < 4 * (rowResidues S x T).card := by
    exact_mod_cast (show (7 : ℝ) * ((x / 7 : ℕ) : ℝ) < 4 * (rowResidues S x T).card by
      linarith only [hR, hdense])
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | huv
  · omega
  · obtain rfl := Finset.mem_singleton.mp huv
    omega

private theorem orderSeven_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t B : ℝ} {T : ℕ → ℕ} {r : ZMod 7}
    (hP : StandingProfile U S P a) (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hr : r ≠ 0)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (hbound : 2 * t - a ≤ B)
    (hraw : ∀ᶠ n in U,
      7 ∣ leastPositive (S n) ∧ (((rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 7)) = {0, r}) ∧
      ((leastPositive (S n) : ℝ) / 4 < (rowResidues (S n) (leastPositive (S n)) (T n)).card)) :
    ∀ q : ℕ, q ≤ 2 → LabelTail U S 7 ((q : ZMod 7) * r) B := by
  have hlim : Tendsto (fun n => ((T n : ℝ) + T n - leastPositive (S n)) / n) U (𝓝 (2 * t - a)) := by
    simpa only [add_div, sub_div, two_mul] using (hT.add hT).sub hP.scale
  have hpair {u v : ZMod 7} (hu : u ∈ ({0, r} : Finset (ZMod 7)))
      (hv : v ∈ ({0, r} : Finset (ZMod 7))) : LabelTail U S 7 (u + v) B := by
    intro ε hε
    filter_upwards [hraw, hx, hlim.eventually (gt_mem_nhds (show 2 * t - a < B + ε by linarith)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hxn hstart hn₀
    intro z hz hzbound
    obtain ⟨hdvd, hproj, hden⟩ := hn
    have hxs := Row2.leastPositive_mem hxn
    have hhalf := seven_pair_halfFull hxs hxn hdvd hr hproj hden
    have hcards : leastPositive (S n) / 7 <
        (windowFiber (S n) (leastPositive (S n)) 7 (T n) u).card +
          (windowFiber (S n) (leastPositive (S n)) 7 (T n) v).card := by
      have hU := hhalf u hu
      have hV := hhalf v hv
      omega
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hstart' := ((div_lt_iff₀ hnR).mp hstart).trans_le hzbound
    have hbudget : (T n : ℝ) + T n < z + leastPositive (S n) := by linarith
    exact mem_of_halfFull_windowFibers hxs hxn (by decide) hdvd hcards hz (by exact_mod_cast hbudget)
  intro q hq
  interval_cases q
  · simpa using hpair (u := 0) (v := 0) (by simp) (by simp)
  · simpa using hpair (u := 0) (v := r) (by simp) (by simp)
  · simpa [two_mul] using hpair (u := r) (v := r) (by simp) (by simp)

/-- A fixed exceptional quotient for arity four or five forces the R40 physical ramp.
Only the actual least period must be positive. -/
theorem r40_orderSeven_exception {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} {T : ℕ → ℕ} {h : ℕ} {C : Finset (ZMod 7)}
    (hP : StandingProfile U S P a) (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hlo : 31 / 120 ≤ s) (hhi : s ≤ 8 / 29) (hh : h = 4 ∨ h = 5)
    (hbudget : (h : ℝ) * t ≤ 1 + a) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hQ : ∀ᶠ n in U, PowerQuotient (S n) n (leastPositive (S n)) (T n) h 7 C ∧
      pureRate h * (leastPositive (S n) : ℝ) < (rowResidues (S n) (leastPositive (S n)) (T n)).card) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hdense : ∀ᶠ n in U, (leastPositive (S n) : ℝ) / 4 <
      (rowResidues (S n) (leastPositive (S n)) (T n)).card := by
    filter_upwards [hQ] with n hn
    calc (leastPositive (S n) : ℝ) / 4 = (1 / 4) * leastPositive (S n) := by ring
      _ ≤ pureRate h * leastPositive (S n) :=
        mul_le_mul_of_nonneg_right (quarter_le_r40_rate hh) (Nat.cast_nonneg _)
      _ < _ := hn.2
  obtain ⟨n, ⟨Q, _⟩, hxn, hden⟩ := (hQ.and (hx.and hdense)).exists
  have hcard_le : C.card ≤ 2 := by
    have hr := Q.rank
    rcases hh with rfl | rfl <;> omega
  have hcard_ge : 2 ≤ C.card := by
    by_contra! hh
    have hcap : (((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℕ) : ℝ) * 7 ≤
        (C.card : ℝ) * leastPositive (S n) := by exact_mod_cast Q.capacity
    have hC : (C.card : ℝ) ≤ 1 := by exact_mod_cast (show C.card ≤ 1 by omega)
    have hx' : (0 : ℝ) < leastPositive (S n) := by exact_mod_cast hxn
    have hprod := mul_le_mul_of_nonneg_right hC hx'.le
    linarith only [hprod, hden, hcap, hx']
  obtain ⟨u, v, huv, hC⟩ := Finset.card_eq_two.mp (le_antisymm hcard_le hcard_ge)
  have hz : (0 : ZMod 7) = u ∨ (0 : ZMod 7) = v := by simpa [hC] using Q.zero
  obtain ⟨r, hr, hpair⟩ : ∃ r : ZMod 7, r ≠ 0 ∧ C = {0, r} := by
    rcases hz with rfl | rfl
    · exact ⟨v, Ne.symm huv, hC⟩
    · exact ⟨u, huv, hC.trans (by rw [Finset.pair_comm])⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U 7
  let k := (b / r).val
  have hk : k ≤ 6 := by have := ZMod.val_lt (b / r); dsimp [k]; omega
  have hkr : (k : ZMod 7) * r = b := by
    dsimp only [k]
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hr]
  have hkh : h < k := by
    by_contra! hle
    obtain ⟨m, hm, hmb⟩ := (hQ.and hb).exists
    apply hm.1.omits
    have hword := nsmul_mem_sumFinset Q.zero (show r ∈ C by simp [hpair]) hle
    rw [constant_sumFinset, nsmul_eq_mul, hkr] at hword
    exact hmb.symm ▸ hword
  have hraw : ∀ᶠ n in U,
      7 ∣ leastPositive (S n) ∧ (((rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 7)) = {0, r}) ∧
      ((leastPositive (S n) : ℝ) / 4 < (rowResidues (S n) (leastPositive (S n)) (T n)).card) :=
    (hQ.and hdense).mono fun _ hn => ⟨hn.1.1.order_dvd, hn.1.1.projection.trans hpair, hn.2⟩
  rcases hh with rfl | rfl
  · have hheight : 2 * t - a ≤ 1 / 2 := by norm_num at hbudget; linarith only [hbudget, ha]
    exact r40_four_tailCap hP hlo hhi hr (by omega) (hb.mono fun _ h => h.trans hkr.symm)
      (orderSeven_tails hP hx hr hT hheight hraw)
  · have hheight : 2 * t - a ≤ 2 / 5 := by norm_num at hbudget; linarith only [hbudget, ha]
    have hk₆ : k = 6 := by omega
    rw [hk₆] at hkr
    exact r40_five_tailCap hP hlo hhi hr (hb.mono fun _ h => h.trans hkr.symm)
      (orderSeven_tails hP hx hr hT hheight hraw)

/-- The fourth and fifth pure window rates hold along an excessive R40 profile.
The moving cutoffs need only satisfy the actual integer budget. -/
theorem r40_four_five_cap_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {T : ℕ → ℕ} {h : ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 31 / 120 ≤ s) (hhi : s ≤ 8 / 29) (hh : h = 4 ∨ h = 5)
    (hexcess : (2 * s - 1 / 6) / 7 < P s)
    (hbudget : ∀ᶠ n in U, h * T n + 1 ≤ n + leastPositive (S n)) :
    ∀ᶠ n in U, ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) ≤
      pureRate h * (leastPositive (S n) : ℝ) := by
  rcases U.em (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) ≤
      pureRate h * (leastPositive (S n) : ℝ)) with hcap | hfail
  · exact hcap
  have hQ : ∀ᶠ n in U, ∃ C : Finset (ZMod 7),
      PowerQuotient (S n) n (leastPositive (S n)) (T n) h 7 C ∧
      pureRate h * (leastPositive (S n) : ℝ) < (rowResidues (S n) (leastPositive (S n)) (T n)).card := by
    filter_upwards [hS, hbudget, hP.omits, hfail] with n hSn hBn hOn hfn
    rcases r40_pure_or_exception hSn.1 (Row2.leastPositive_mem hSn.2) hSn.2 hOn
      (by omega : 3 ≤ h) (by omega : h ≤ 15) hBn with h | ⟨e, C, hE, hQ, hden⟩
    · exact (hfn h).elim
    · have he : e = 7 := by rcases hh with rfl | rfl <;> simpa [physicalException] using hE
      subst e
      exact ⟨C, hQ, hden⟩
  obtain ⟨C, hQ⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hQ
  have hn : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hTbound : ∀ᶠ n in U, 0 ≤ (T n : ℝ) / n ∧ (T n : ℝ) / n ≤ a + 2 := by
    filter_upwards [hn, hbudget, hP.scale.eventually (gt_mem_nhds (show a < a + 1 by linarith))]
      with n hn₀ hBn hxn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hTmul := Nat.le_mul_of_pos_left (T n) (by omega : 0 < h)
    have hTle : T n ≤ n + leastPositive (S n) := by omega
    refine ⟨by positivity, ?_⟩
    have hc := div_le_div_of_nonneg_right (Nat.cast_le.mpr hTle)
      (Nat.cast_nonneg (α := ℝ) n)
    change (T n : ℝ) / n ≤ ((n + leastPositive (S n) : ℕ) : ℝ) / n at hc
    rw [Nat.cast_add, add_div, div_self hnR.ne'] at hc
    linarith only [hc, hxn]
  obtain ⟨t, _, _, hT⟩ := boundedTendsto U (fun n => (T n : ℝ) / n) 0 (a + 2) hTbound
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_const_nhds.congr' (hn.mono fun n h => (div_self (Nat.cast_ne_zero.mpr h.ne')).symm)
  have hbreal : (h : ℝ) * t ≤ 1 + a := by
    apply le_of_tendsto_of_tendsto (hT.const_mul (h : ℝ)) (hone.add hP.scale)
    filter_upwards [hbudget] with n hn
    have hle : ((h : ℝ) * T n) ≤ (n : ℝ) + leastPositive (S n) := by
      exact_mod_cast (show h * T n ≤ n + leastPositive (S n) by omega)
    simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)
  exact (hexcess.not_ge (r40_orderSeven_exception hP (hS.mono fun _ h => h.2) hlo hhi hh hbreal hT hQ)).elim

end Erdos361.Row16
