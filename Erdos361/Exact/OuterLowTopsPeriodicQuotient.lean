module

public import Erdos361.Exact.OuterLowData
public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Proper quotients of shifted sums in bands six through nine -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

/-- The orders with their own shifted estimates. -/
def outerLowExceptional (k d : ℕ) : Prop :=
  (k = 6 ∧ (d = 8 ∨ d = 11 ∨ d = 13)) ∨
  (k = 7 ∧ (d = 9 ∨ d = 11 ∨ d = 13)) ∨
  (k = 8 ∧ (d = 11 ∨ d = 13)) ∨
  (k = 9 ∧ (d = 13 ∨ d = 17))

private theorem periodic_divisibility :
    ∀ k ∈ List.range 10, 6 ≤ k → 420 ∣ outerLowMod k ∧
      ∀ e ∈ List.range 11, 0 < e → e ≤ k + 1 → e ∣ outerLowMod k := by
  decide +kernel

/-- Proper divisors above the arity in the shifted range. -/
private theorem periodic_order_list :
    ∀ d ∈ List.range 32, ¬ d ∣ 420 → ∀ e ∈ List.range 32, 6 < e → e < d → e ∣ d →
      e = 8 ∨ e = 9 ∨ (e = 11 ∧ d = 22) ∨ (e = 12 ∧ d = 24) ∨ (e = 13 ∧ d = 26) := by
  decide +kernel

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
  {a t : ℝ} {k d e : ℕ}

/-- The order of a proper quotient either divides the targets or lies
in the two-class range. -/
theorem periodic_orders (D : OuterLowData U S P a t k) (hd : ∀ᶠ n : ℕ in U, ¬ d ∣ n)
    (hl : d < (if k ≤ 7 then 32 else 30)) (hed : e ∣ d) (he : e < d) (hke : k < e) :
    ((e = 8 ∨ e = 9 ∨ (e = 12 ∧ k = 6)) ∧ (∀ᶠ n : ℕ in U, e ∣ n)) ∨
      (k + 2 ≤ e ∧ e ≤ outerPrimeLimit k ∧ (e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13) ∧
        ∀ᶠ n : ℕ in U, ¬ e ∣ n) := by
  have hk := D.hk
  have hk' := D.hk'
  have hd32 : d < 32 := by split at hl <;> omega
  have hdv := periodic_divisibility k (List.mem_range.mpr (by omega)) hk
  have h420 := D.hdiv.mono fun _ h => hdv.1.trans h
  obtain ⟨n, hn, hdn⟩ := (h420.and hd).exists
  have hlist := periodic_order_list d (List.mem_range.mpr hd32) (fun h => hdn (h.trans hn))
    e (List.mem_range.mpr (by omega)) (by omega) he hed
  have h12 (he12 : e = 12) : k = 6 := by
    have hd24 : d = 24 := by omega
    obtain ⟨m, hm, hdm⟩ := (D.hdiv.and hd).exists
    by_contra h
    have h24 : 24 ∣ outerLowMod k := by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 by omega) with rfl | rfl | rfl <;> decide
    exact hdm (hd24 ▸ h24.trans hm)
  rcases U.em fun n => e ∣ n with hen | hen
  · left
    refine ⟨?_, hen⟩
    obtain ⟨m, hm, hdm, hem⟩ := (h420.and (hd.and hen)).exists
    have h2 := (by decide : 2 ∣ 420).trans hm
    rcases hlist with h | h | ⟨rfl, rfl⟩ | ⟨h, _⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (hdm ((by decide : Nat.Coprime 2 11).mul_dvd_of_dvd_of_dvd h2 hem)).elim
    · exact Or.inr (Or.inr ⟨h, h12 h⟩)
    · exact (hdm ((by decide : Nat.Coprime 2 13).mul_dvd_of_dvd_of_dvd h2 hem)).elim
  right
  have hnot : ¬ e ∣ outerLowMod k := by
    obtain ⟨m, hm, hem⟩ := (D.hdiv.and hen).exists
    exact fun h => hem (h.trans hm)
  have hne : e ≠ 12 := by
    obtain ⟨m, hm, hem⟩ := (h420.and hen).exists
    rintro rfl
    exact hem ((by decide : 12 ∣ 420).trans hm)
  refine ⟨?_, ?_, by omega, hen⟩
  · by_contra! h
    exact hnot (hdv.2 e (List.mem_range.mpr (by omega)) (by omega) (by omega))
  · rw [outerPrimeLimit, ite_eq_left hk']
    omega

/-- A periodic shifted sum misses a target in a proper aperiodic
quotient. Smaller orders dividing the target would hit it by repetition. -/
theorem periodic_quotient (D : OuterLowData U S P a t k) [NeZero d]
    (hd : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n) {r : ZMod d}
    (hfib : ∀ᶠ n in U, leastPositive (S n) / d <
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card)
    (hc : ∀ᶠ n in U, ¬ Support d (k - 2) (rowResidues (S n) d ⌊t * n⌋₊)) :
    ∃ (e : ℕ) (c : ZMod e), e ∣ d ∧ e < d ∧ k < e ∧
      ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧
        Support e (k - 2) (rowResidues (S n) e ⌊t * n⌋₊) ∧
        c ∈ rowResidues (S n) e ⌊t * n⌋₊ ∧
        ¬ WordSum (rowResidues (S n) e ⌊t * n⌋₊) (k - 2) ((n : ZMod e) - (c + c)) := by
  classical
  have hk := D.hk
  have hk' := D.hk'
  have ht : 0 ≤ t := (show 0 ≤ bandJoin k by unfold bandJoin bandBaseline; positivity).trans D.hl
  have hkt : ((↑(k - 2) : ℝ) + 2) * t ≤ 1 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat, sub_add_cancel, mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k))).mp D.hu.le
  have hmiss := eventually_not_wordSum_of_halfFull D.hP ht (NeZero.pos d) hkt
    ((D.hx.and (hd.and hfib)).mono fun _ h => ⟨h.1, h.2.1.1, h.2.2⟩)
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U fun n =>
    rowResidues (S n) d ⌊t * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨n, hn, hAn, hbn, hfn, hcn, hdiv⟩ :=
    (hmiss.and (hA.and (hb.and (hfib.and (hc.and D.hdiv))))).exists
  have hr : r ∈ rowResidues (S n) d ⌊t * n⌋₊ :=
    mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
      have := (Nat.zero_le _).trans_lt hfn
      omega)
  obtain ⟨e, hed, he0, hS, hW⟩ :=
    exists_supportQuotient (by omega) (zero_mem_rowResidues _ _ _) hn
  rw [image_cast_rowResidues hed] at hS hW
  rw [ZMod.cast_sub hed, ZMod.cast_add hed, ZMod.cast_natCast hed] at hW
  have he : e < d := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos d) hed) (by
    rintro rfl
    exact hcn hS)
  have he2 : 2 ≤ e := by have := hS.card; omega
  have hr' : (ZMod.cast r : ZMod e) ∈ rowResidues (S n) e ⌊t * n⌋₊ := by
    rw [← image_cast_rowResidues hed]
    exact Finset.mem_image_of_mem _ hr
  have hke : k < e := by
    by_contra! h
    have hdiv' := (periodic_divisibility k (List.mem_range.mpr (by omega)) hk).2
      e (List.mem_range.mpr (by omega)) he0 (by omega)
    exact hW (wordSum_sub_two_of_dvd he2 (by omega) hr' (hdiv'.trans hdiv))
  refine ⟨e, ZMod.cast r, hed, he, hke, ?_⟩
  filter_upwards [hA, hb, hd] with m hAm hbm hdm
  have hrow : rowResidues (S m) e ⌊t * m⌋₊ = rowResidues (S n) e ⌊t * n⌋₊ := by
    rw [← image_cast_rowResidues hed, ← image_cast_rowResidues hed, hAm, hAn]
  have hcast : (m : ZMod e) = (n : ZMod e) := by
    rw [← ZMod.cast_natCast hed, hbm, ← hbn, ZMod.cast_natCast hed]
  rw [hrow, hcast]
  exact ⟨hed.trans hdm.1, hS, hr', hW⟩

end Erdos361.Reciprocal
