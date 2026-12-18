module

public import Erdos361.Exact.FourthProfileThirteenData
public import Erdos361.UpperBound.Rows.Row25.G22
import all Erdos361.UpperBound.Rows.Row25.G22
import Erdos361.UpperBound.Anchors.HalfFullTail
import Erdos361.UpperBound.Anchors.ReceiverComplete
import Erdos361.UpperBound.General.OccupiedFiberCost
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict receiver bounds on the order-thirteen ramp

On the last two shallow bands, a pair above the cap can yield
receiver data at order 39 or 51. Both checked margins strictly
exceed the difference between the two benchmarks. Hence those
windows are impossible even at equality.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row25
open Row19 (quarterBudget)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Receiver data at either exceptional order give strict loss. -/
private theorem fourth_thirteen_receiver {t : ℝ} {e : ℕ} {T₁ T₂ : ℕ → ℕ}
    (D : FourthThirteenData U S P a s) (he : e = 39 ∨ e = 51)
    (ha : 1 / 50 ≤ a) (ha' : a ≤ 1 / 40)
    (htη : quarterBudget a - s ≤ t) (htH : t ≤ quarterBudget a / 2)
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 (quarterBudget a - t)))
    (hwin : ∀ᶠ n in U, ∃ A B v,
      Row19.ReceiverWindow (S n) n (leastPositive (S n)) (T₁ n) (T₂ n) e A B v) : False := by
  classical
  have hP := D.hP
  have hs := D.hl
  have hs' := D.hr
  have : NeZero e := ⟨by omega⟩
  have he₀ : 0 < e := by omega
  have ha₀ : 0 < a := by linarith
  unfold quarterBudget at htη htH hT₂
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha₀
  have hx₀ : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha₀)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hxS : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n := by
    filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩
  obtain ⟨⟨A, B, v⟩, hABv⟩ := (Ultrafilter.eventually_exists_iff
    (P := fun p n => Row19.ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) e p.1 p.2.1 p.2.2)).mp
    (hwin.mono fun n ⟨A, B, v, h⟩ => ⟨(A, B, v), h⟩)
  change ∀ᶠ n in U, Row19.ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) e A B v at hABv
  obtain ⟨n₀, -, -, -, h0, hBA, hrank, hmiss, haper, -⟩ := hABv.exists
  have hnum : Anchors.receiverDeficitNumerator e ≤ 4 := by
    rcases he with rfl | rfl <;> decide
  have hat : a ≤ t := by
    refine le_of_tendsto_of_tendsto hx.tendsto hT₁ ?_
    filter_upwards [hABv] with n h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2.1) (Nat.cast_nonneg n)
  have hcost {T : ℕ → ℕ} {w : ℝ} (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 w)) {c : ZMod e}
      (hholes : ∀ᶠ n in U, 11 * windowHoles (S n) (x n) e (T n) c ≤
        Anchors.receiverDeficitNumerator e * (x n / e)) : LabelCost U S e c w := by
    obtain ⟨m, hm, hmw⟩ := labelCost_of_halfFullWindow (S := S) hP.le_atTop he₀ hx.tendsto hT
      (c := c) (by
        filter_upwards [hABv, hholes, hx₀] with n h hn hxn
        have hq : 0 < x n / e := Nat.div_pos (Nat.le_of_dvd hxn h.1) he₀
        have hf := Shared.card_windowFiber_le_div (S := S n) he₀ h.1 (T n) c
        have hnq := Nat.mul_le_mul_right (x n / e) hnum
        unfold windowHoles at hn
        exact ⟨h.1, by omega⟩)
    refine ⟨m, hm, fun ε hε => ?_⟩
    filter_upwards [hmw ε hε] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hbranch : Anchors.ReceiverBranch U S e v A B a t ((1 + a) / 4 - t) :=
    Anchors.receiverBranch_of_windowHoles (x := x) he hP.le_atTop ha₀.le hat (by linarith) hxS
      hx.tendsto hT₁ hT₂ (hABv.mono fun _ h => h.1) (hABv.mono fun _ h => h.2.2.1)
      (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.1) (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.1)
      (fun r hr => hcost hT₂ (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.2 r hr))
      (fun r hr => hcost hT₁ (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.1 r hr))
      (fun r hr => hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.2 r hr)
      (fun r hr => hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.1 r hr)
  have hlong : A.card ≤ Anchors.receiverLongRank e := by
    have hB := Finset.card_pos.mpr ⟨0, h0⟩
    rcases he with rfl | rfl
    · change A.card + B.card = 11 at hrank
      change A.card ≤ 10
      omega
    · change A.card + B.card = 14 at hrank
      change A.card ≤ 13
      omega
  have h := Anchors.g22Receiver_checked (s := s) hP he ha (by linarith) hat (by linarith)
    (by ring) (by linarith) (by linarith) (by linarith) h0 hBA hrank hlong hmiss haper hbranch
  have hmargin : 1 / 550 < Anchors.receiverMargin e := by
    rcases he with rfl | rfl <;> norm_num [Anchors.receiverMargin]
  have hbench : Anchors.subquarterBenchmark s ≤ bound s + 1 / 550 :=
    max_le (by unfold bound; linarith) (by unfold bound; linarith)
  linarith only [hmargin, hbench, h, D.hm]

/-- A strict violation of the cap produces a forbidden tail or
one of the two exceptional receivers. -/
private theorem fourth_thirteen_paired {t θ : ℝ} {E F : Finset ℕ} {p q : ℕ → ℕ}
    (D : FourthThirteenData U S P a s) (ha : 1 / 50 ≤ a) (ha' : a ≤ 1 / 40)
    (htη : quarterBudget a - s ≤ t) (htH : t ≤ quarterBudget a / 2)
    (hpq : ∀ e ∈ F, 2 * p e < q e) (hcases : ReceiverCases θ E F p q)
    (hguard : ∀ e ∈ E, LabelTail U S e 0 (quarterBudget a - a) → False)
    (hfilled : ∀ e ∈ F, LabelTail U S e 0 (quarterBudget a - (2 - p e / q e) * a) → False) :
    windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * θ := by
  by_contra! hmass
  have hP := D.hP
  have hs' := D.hr
  have h4620 := D.hS.mono fun _ h => h.1
  have ha₀ : 0 < a := by linarith
  have hb : 0 < quarterBudget a - s := by
    unfold quarterBudget
    linarith
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha₀
  obtain ⟨T₁, T₂, hT₁, hT₂, hT, htrim⟩ := exists_halfWordTrim (m := 2) hP hx (by norm_num)
    (show 0 ≤ t by linarith) (show t ≤ quarterBudget a - t by linarith)
    (by unfold quarterBudget; push_cast; linarith)
  have hR₁ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₁ t hT₁
  have hR₂ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₂ _ hT₂
  have hgap : ∀ᶠ n in U, 0 < ((rowResidues (S n) (x n) (T₁ n)).card : ℝ) / n +
      ((rowResidues (S n) (x n) (T₂ n)).card : ℝ) / n - (x n : ℝ) / n * θ :=
    ((hR₁.add hR₂).sub (hx.tendsto.mul tendsto_const_nhds)).eventually
      (lt_mem_nhds (by linarith))
  have hxinf : Tendsto (fun n => (x n : ℝ)) U atTop := by
    refine (hx.tendsto.pos_mul_atTop ha₀ (tendsto_natCast_atTop_atTop.mono_left
      hP.le_atTop)).congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    field_simp
  have hx₀ : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha₀)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hcases' : ∀ᶠ n in U, (∃ e ∈ E, 0 < e ∧ e ∣ x n ∧
      x n / e < (windowFiber (S n) (x n) e (T₁ n) 0).card +
        (windowFiber (S n) (x n) e (T₂ n) 0).card) ∨
      (∃ e ∈ F, 0 < e ∧ e ∣ x n ∧ q e * (windowHoles (S n) (x n) e (T₁ n) 0 +
        windowHoles (S n) (x n) e (T₂ n) 0) ≤ p e * (x n / e)) ∨
      (∃ A B v, Row19.ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) 39 A B v) ∨
      ∃ A B v, Row19.ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) 51 A B v := by
    filter_upwards [hgap, htrim, hP.omits, hx.mem, h4620, hxinf.eventually_ge_atTop 102,
      hP.le_atTop (eventually_gt_atTop 0)] with n hn htn hno hxn hdn hx102 hn₀
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hstrict : (x n : ℝ) * θ < (rowResidues (S n) (x n) (T₁ n)).card +
        (rowResidues (S n) (x n) (T₂ n)).card := by
      rw [← add_div, div_mul_eq_mul_div, sub_pos, div_lt_div_iff_of_pos_right hn'] at hn
      exact hn
    exact receiverWindow_cases hxn (by exact_mod_cast hx102)
      (fun z hz hz₀ => Nat.sInf_le ⟨hz₀, hz⟩) hno hdn (hT n) (by omega) hstrict hcases
  have hxS : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n := by
    filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩
  rcases Ultrafilter.eventually_or.mp hcases' with hE' | hrest
  · obtain ⟨e, hE, he⟩ := (Ultrafilter.eventually_exists_mem_iff E.finite_toSet).mp hE'
    obtain ⟨n, hn⟩ := he.exists
    have htail := Anchors.labelTail_of_halfFull_windowFibers (α := 0) (β := 0) hP.le_atTop hxS
      hn.1 hx.tendsto hT₁ hT₂ (by filter_upwards [he] with n hn using hn.2)
    rw [add_zero] at htail
    exact hguard e hE (Row19.labelTail_mono htail (by ring_nf; rfl))
  rcases Ultrafilter.eventually_or.mp hrest with hF' | hR
  · obtain ⟨e, hF, he⟩ := (Ultrafilter.eventually_exists_mem_iff F.finite_toSet).mp hF'
    obtain ⟨n, hn⟩ := he.exists
    have htail := Row19.labelTail_of_filled_windowHoles (α := 0) (β := 0) hP.le_atTop hxS hn.1
      (hpq e hF) hx.tendsto hT₁ hT₂ (by filter_upwards [he] with n hn using hn.2)
    rw [add_zero] at htail
    exact hfilled e hF (Row19.labelTail_mono htail (by ring_nf; rfl))
  rcases Ultrafilter.eventually_or.mp hR with h39 | h51
  · exact fourth_thirteen_receiver D (Or.inl rfl) ha ha' htη htH hT₁ hT₂ h39
  · exact fourth_thirteen_receiver D (Or.inr rfl) ha ha' htη htH hT₁ hT₂ h51

/-- The paired cap for the two bands with receiver orders. -/
theorem fourth_thirteen_receiver_band {a₀ t : ℝ} {c d : ℕ} {E F R : Finset ℕ} {p : ℕ → ℕ}
    (D : FourthThirteenData U S P a s) (ha₀ : 1 / 50 ≤ a₀) (ha : a₀ ≤ a) (ha' : a ≤ 1 / 40)
    (htη : quarterBudget a - s ≤ t) (htH : t ≤ quarterBudget a / 2) (hd : 0 < d)
    (hc : 69 * d ≤ 256 * c) (hband : BandCases c d E F R p) (hR : R ⊆ {39, 51})
    (hpq : ∀ e ∈ F, 2 * p e < d) (hE : ∀ e ∈ E, G22Guarded e (1 / 4 - 3 * a₀ / 4))
    (hF : ∀ e ∈ F, G22Guarded e (1 / 4 - (7 / 4 - p e / d) * a₀))
    (hguard : G22Guards U S) :
    windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * (c / d) :=
  fourth_thirteen_paired (q := fun _ => d) D (by linarith) ha' htη htH hpq
    (fun e k hpair => by
      rcases pairCases_of_band hd hc hband hpair with h | h | h | ⟨he, hk, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · refine Or.inr (Or.inr (Or.inr ⟨?_, hk, h⟩))
        simpa using hR he)
    (fun e he htail => hguard e (quarterBudget a - a)
      ((hE e he).mono (by unfold quarterBudget; linarith)) htail)
    (fun e he htail => hguard e (quarterBudget a - (2 - p e / d) * a)
      ((hF e he).mono (filledHeight_le hd (hpq e he) ha)) htail)

end Erdos361.Reciprocal
