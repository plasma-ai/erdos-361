module

public import Erdos361.Exact.OuterLowTopsPeriodicQuotient
public import Erdos361.UpperBound.Outer.LowBands.Band6Join
import Erdos361.UpperBound.Outer.LowBands.SpanDense
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict comparison on small quotients of shifted sums -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
  {a t : ℝ} {k e : ℕ}

/-- For a quotient of order eight or nine dividing the target, zero
has mass at most half the cutoff. The other label would be dense in
its span, and copies of it would reach the target. -/
theorem periodic_dividing (D : OuterLowData U S P a t k) (he : e = 8 ∨ e = 9)
    (hke : k < e) (hn : ∀ᶠ n : ℕ in U, e ∣ n) {c : ZMod e}
    (hrow : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧
      Support e (k - 2) (rowResidues (S n) e ⌊t * n⌋₊) ∧
      c ∈ rowResidues (S n) e ⌊t * n⌋₊ ∧
      ¬ WordSum (rowResidues (S n) e ⌊t * n⌋₊) (k - 2) ((n : ZMod e) - (c + c))) : False := by
  have he0 : 0 < e := by omega
  have he8 : (8 : ℝ) ≤ e := by exact_mod_cast (show 8 ≤ e by omega)
  have he9 : (e : ℝ) ≤ 9 := by exact_mod_cast (show e ≤ 9 by omega)
  let : NeZero e := ⟨he0.ne'⟩
  have hk := D.hk
  have ht : 0 < t := (show 0 < bandJoin k by unfold bandJoin bandBaseline; positivity).trans_le D.hl
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) e ⌊t * n⌋₊
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht.le e
  have hex := hrow.mono fun _ h => h.1
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = 0 :=
    hn.mono fun n h => (ZMod.natCast_eq_zero_iff n e).mpr h
  obtain ⟨n, hn0, ⟨-, hS, hcA, hW⟩, hAn⟩ := (hb.and (hrow.and hA)).exists
  rw [hAn] at hS hcA hW
  rw [hn0, zero_sub] at hW
  have hrows := packingRows_of_profile D.hP he0 ht.le D.hs hex hL hA hb
  have hcc0 : c + c ≠ 0 := fun h => hW ⟨[], by simp, by simp, by rw [h, neg_zero, List.sum_nil]⟩
  have hc0 : c ≠ 0 := fun h => hcc0 (by rw [h, add_zero])
  have hsub : A ⊆ {0, c} := by
    have heq : ({0, c} : Finset (ZMod e)) = A := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hS.zero_mem (Finset.singleton_subset_iff.mpr hcA)) (by
        rw [Finset.card_pair (Ne.symm hc0)]
        have hcard := (Nat.mul_le_mul_right (A.card - 1) (show 4 ≤ k - 2 by omega))
        have := hS.card
        omega)
    exact heq.ge
  have hsum := (sum_labelMass D.hP.toIsProfile hL).symm.trans (sum_eq_of_twoLabels hrows hsub hc0)
  have h0 : 2 * μ 0 ≤ t := by
    by_contra! hdense
    have h := hrows.zero hdense [] (by simp) (by simp)
    simp only [List.map_nil, List.sum_nil, List.length_nil] at h
    push_cast at h
    have hh : t < 1 := D.hu.trans_le (div_le_self (by norm_num) (by
      exact_mod_cast (show 1 ≤ k by omega)))
    linarith
  have hscore : t < 4 * μ c ∧ 9 * (t - μ c) < 1 := by
    have hm := D.hm
    have hu := D.hu
    rcases (show (k = 6 ∧ e = 8) ∨ (k = 6 ∧ e = 9) ∨ (k = 7 ∧ e = 8) ∨
        (k = 7 ∧ e = 9) ∨ (k = 8 ∧ e = 9) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at hm hu hsum <;> constructor <;> linarith only [hm, hu, hsum, ht, h0]
  have hμ : 0 < μ c := by linarith [hscore.1]
  have hκ : labelCostScale t μ lam c = lam c := ite_eq_left hμ
  have hcc : c + c ∉ A := by
    intro hin
    rcases Finset.mem_insert.mp (hsub hin) with h | h
    · exact hcc0 h
    · exact hc0 (by simpa using Finset.mem_singleton.mp h)
  have hclos := closure_cost_le D.hP he0 ht.le hL hA ![c, c]
    (fun i => by fin_cases i <;> exact hcA) (by simpa [Fin.sum_univ_two] using hcc)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hκ] at hclos
  obtain ⟨hpack, -⟩ := labelPacking he0 D.hP ht.le hL hμ
  have hwide : a < e * μ c := by
    linarith [mul_le_mul_of_nonneg_right he8 hμ.le, hscore.1, D.hs]
  have hδ : 0 < (1 - 9 * (t - μ c)) / 2 := by linarith [hscore.2]
  have htail := spanDense_labelTail D.hP he0 ht.le hex hL hμ (by linarith [hscore.1])
    (h := e) (by omega) hwide hδ
  rw [hκ] at htail
  have hC : 0 ≤ ((e : ℝ) - 2) * lam c + 2 * (t - μ c) + (1 - 9 * (t - μ c)) / 2 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ e - 2) (by linarith : 0 ≤ lam c)
    linarith [hrows.le c]
  have hrow := shiftedRows_of_labelTail D.hP he0 ht.le hL hA hb hC htail [] (by simp)
    (by rw [List.sum_nil, add_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  simp only [List.map_nil, List.sum_nil, List.length_nil] at hrow
  push_cast at hrow
  have h1 : ((e : ℝ) - 2) * lam c ≤ ((e : ℝ) - 2) * (t - μ c) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (e : ℝ) * (t - μ c) ≤ 9 * (t - μ c) :=
    mul_le_mul_of_nonneg_right he9 (by linarith [hrows.le c])
  linarith

/-- For a quotient allowing three labels, sparse fibers force a strict
loss by pairing the nonzero labels. -/
theorem periodic_sparse (D : OuterLowData U S P a t k)
    (he : e = 11 ∨ e = 12 ∨ e = 13) (hk : k = 6 ∨ (k = 7 ∧ e = 13))
    (hrow : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧
      Support e (k - 2) (rowResidues (S n) e ⌊t * n⌋₊))
    (hfib : ∀ᶠ n in U, ∀ r : ZMod e,
      2 * (windowFiber (S n) (leastPositive (S n)) e ⌊t * n⌋₊ r).card ≤
        leastPositive (S n) / e) : False := by
  classical
  have he0 : 0 < e := by omega
  let : NeZero e := ⟨he0.ne'⟩
  have ht : 0 < t := (show 0 < bandJoin k by unfold bandJoin bandBaseline; positivity).trans_le D.hl
  have hlt : 15 * t / (13 * e) < P t := by
    refine lt_of_lt_of_le ?_ D.hm
    rcases hk with rfl | ⟨rfl, rfl⟩
    · rcases he with rfl | rfl | rfl <;> norm_num <;> linarith
    · norm_num
      linarith
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) e ⌊t * n⌋₊
  obtain ⟨n, ⟨-, hS⟩, hAn⟩ := (hrow.and hA).exists
  rw [hAn] at hS
  by_cases h2 : A.card ≤ 2
  · have h := profile_le_of_sparse D.hP.toIsProfile ht.le (m := 2) he0
      ((D.hx.and (hrow.and (hA.and hfib))).mono fun n h =>
        ⟨h.1, h.2.1.1, h.2.2.1 ▸ h2, h.2.2.2⟩)
    rcases he with rfl | rfl | rfl <;> norm_num at h hlt <;> linarith
  have hcard := hS.card
  have h3 : A.card = 3 := by
    have := Nat.mul_le_mul_right (A.card - 1) (show 4 ≤ k - 2 by omega)
    omega
  have h0 := hS.zero_mem
  obtain ⟨c₁, c₂, hc12, hpair⟩ := Finset.card_eq_two.mp
    (show (A.erase 0).card = 2 by rw [Finset.card_erase_of_mem h0, h3])
  have hc₁ : c₁ ≠ 0 := Finset.ne_of_mem_erase (hpair ▸ Finset.mem_insert_self _ _)
  have hc₂ : c₂ ≠ 0 :=
    Finset.ne_of_mem_erase (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hAeq : A = {0, c₁, c₂} := by rw [← hpair, Finset.insert_erase h0]
  have hcases : c₁ + c₂ ∉ A ∨ (c₁ + c₁ ∉ A ∧ c₂ + c₂ ∉ A) := by
    rcases pair_or_addClosed he c₁ c₂ hc₁ hc₂ hc12 with h | h
    · rwa [hAeq]
    · exact absurd (eq_zero_of_addClosed_of_support (by omega) hS (by rw [hAeq]; exact h)
        (by rw [hAeq]; simp)) hc₁
  exact hlt.not_ge (profile_le_of_pairStrips D.hP.toIsProfile ht.le hc₁ hc₂ hc12 hAeq.subset
    hcases ((D.hx.and (hrow.and (hA.and hfib))).mono fun _ h =>
      ⟨h.1, h.2.1.1, h.2.2.1, h.2.2.2⟩))

end Erdos361.Reciprocal
