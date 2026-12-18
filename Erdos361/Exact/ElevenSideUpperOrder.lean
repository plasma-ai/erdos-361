module

public import Erdos361.Exact.ElevenRampOrderDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import all Erdos361.Exact.ElevenRampOrderCounts
import all Erdos361.Exact.ElevenRampOrderSums
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# The first nonzero class on both sides of three tenths

The two lower bounds on the prefix size control the sum of the
tenth-term thresholds for two or three rich classes respectively.
With four rich classes the first one, two, three and four choices
already cover the target, forcing the sum of thresholds too high.
Rounding the cutoff up to a multiple of three costs at most three
sites and allows the same tenth-term estimate on both sides.
-/

@[expose] public section

open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

/-- Discard the zero class and at most nine terms per sparse class. -/
private theorem eleven_side_rich {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    11 * A.card ≤ 11 * (∑ z ∈ elevenRich A, (elevenOrderClass A z).card) + N + 1200 := by
  let P (z : ZMod 11) := z ≠ 0 ∧ 10 ≤ (elevenOrderClass A z).card
  let f (z : ZMod 11) := (elevenOrderClass A z).card
  have hc : A.card = ∑ z : ZMod 11, f z :=
    Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod 11))
      (fun _ _ => Finset.mem_univ _)
  have htop : A ⊆ Finset.Icc 1 (3 * (N / 3 + 1)) :=
    hA.trans (Finset.Icc_subset_Icc le_rfl (by omega))
  have hz : f 0 ≤ N / 11 + 2 := by
    apply eleven_tail htop (Finset.Subset.refl _)
    intro x hx
    have := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hx).1)).1
    omega
  have hbound (z : ZMod 11) (_ : z ∈ Finset.univ) :
      f z ≤ (if P z then f z else 0) + (if z = 0 then f 0 else 0) + 9 := by
    by_cases h : z = 0
    · subst z
      simp [P]
    by_cases hp : P z
    · simp [hp, h]
    have hsmall : f z < 10 := Nat.lt_of_not_ge (fun hl => hp ⟨h, hl⟩)
    rw [ite_eq_right hp, ite_eq_right h]
    omega
  have hs := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hs
  simp only [Finset.mem_univ, ite_true] at hs
  change (∑ z, f z) ≤ (∑ z ∈ elevenRich A, (elevenOrderClass A z).card) + f 0 + 11 * 9 at hs
  omega

/-- Cauchy–Davenport and distinct representatives with a variable
allowance for the missing multiples. -/
private theorem eleven_side_sum {v D m : ℕ} {A : Finset ℕ}
    (hforbid : ∀ B ⊆ A, (∀ x ∈ B, ¬ 11 ∣ x) → (∑ x ∈ B, x) ≡ 10 * v [MOD 11] →
      (∑ x ∈ B, x) + D ≤ 10 * v → False)
    (S : Fin m → Finset (ZMod 11)) (T : Fin m → ℕ) (hm : 1 ≤ m) (hm' : m ≤ 10)
    (hcard : 10 ≤ ∑ i, (S i).card) (hzero : ∀ i, 0 ∉ S i)
    (hsmall : ∀ i, ∀ z ∈ S i, 10 ≤ ((elevenOrderClass A z).filter fun x => x ≤ T i).card) :
    10 * v < (∑ i, T i) + D := by
  let X (i : Fin m) := insert (0 : ZMod 11) (S i)
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcd := Shared.cauchyDavenportMulti 11 m X hm (fun i => ⟨0, Finset.mem_insert_self _ _⟩)
  have hsum : (∑ i, (X i).card) = (∑ i, (S i).card) + m := by
    simp [X, Finset.card_insert_of_notMem (hzero _), Finset.sum_add_distrib]
  have hfull : sumFinset X = Finset.univ := by
    apply Finset.eq_univ_of_card
    have htop := Finset.card_le_univ (sumFinset X)
    rw [ZMod.card] at htop ⊢
    omega
  have hhit : ((10 * v : ℕ) : ZMod 11) ∈ sumFinset X := by simp [hfull]
  obtain ⟨r, hr, htarget⟩ := (mem_sumFinset_iff _ _).mp hhit
  obtain ⟨B, hB, _, hne, hsum, hle⟩ := eleven_lift (r := r) (T := T) (A := A) hm'
    (fun i hi => hsmall i _ ((Finset.mem_insert.mp (hr i)).resolve_left hi)) Finset.univ
  by_contra! h
  exact hforbid B hB hne ((ZMod.natCast_eq_natCast_iff _ _ _).mp (hsum.trans htarget)) (by omega)

/-- Ten terms of the same nonzero residue occur by v + 10D. -/
theorem eleven_ramp_order {v N D : ℕ} {A : Finset ℕ} (hD : 10000 ≤ D) (hDv : 10000 * D ≤ v)
    (hN₀ : 220 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 390 * v) (hA : A ⊆ Finset.Icc 1 N)
    (hsize₂ : 3 * N ≤ 11 * A.card + 3 * v + 200) (hsize₃ : 4 * N ≤ 11 * A.card + 6 * v + 200)
    (hforbid : ∀ B ⊆ A, (∀ x ∈ B, ¬ 11 ∣ x) → (∑ x ∈ B, x) ≡ 10 * v [MOD 11] →
      (∑ x ∈ B, x) + D ≤ 10 * v → False) :
    ∃ (x : ℕ) (B : Finset ℕ), ¬ 11 ∣ x ∧ 10 ≤ B.card ∧ B ⊆ A ∧
      ∀ y ∈ B, y ≡ x [MOD 11] ∧ y ≤ v + 10 * D := by
  let M := 3 * (N / 3 + 1)
  have hM : N ≤ M ∧ M ≤ N + 3 := by unfold M; omega
  have htop : A ⊆ Finset.Icc 1 (3 * (N / 3 + 1)) :=
    hA.trans (Finset.Icc_subset_Icc le_rfl hM.1)
  let R := elevenRich A
  let c (z : ZMod 11) := (elevenOrderClass A z).card
  let T (z : ZMod 11) := M + 110 - 11 * c z
  have hz : (0 : ZMod 11) ∉ R := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hsmall {z : ZMod 11} (hr : z ∈ R) {u : ℕ} (hu : T z ≤ u) :
      10 ≤ ((elevenOrderClass A z).filter fun x => x ≤ u).card := by
    apply (eleven_tenth htop hr).trans
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx, hxt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, hxt.trans hu⟩
  by_contra hfail
  have hcost (z : ZMod 11) (hr : z ∈ R) :
      T z + 11 * c z = M + 110 ∧ v + 10 * D < T z := by
    have hlt : v + 10 * D < T z := by
      by_contra! h
      apply hfail
      refine ⟨z.val, _, ?_, hsmall hr h, ?_, ?_⟩
      · intro hd
        exact (Finset.mem_filter.mp hr).2.1
          ((ZMod.natCast_zmod_val z).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
      · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      · intro y hy
        obtain ⟨hy, yle⟩ := Finset.mem_filter.mp hy
        exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp
          ((Finset.mem_filter.mp hy).2.trans (ZMod.natCast_zmod_val z).symm), yle⟩
    exact ⟨by unfold T at *; omega, hlt⟩
  have htotal : 11 * A.card ≤ 11 * (∑ z ∈ R, c z) + N + 1200 := eleven_side_rich hA
  have hmany : 2 ≤ R.card := by
    by_contra! h
    have hsum : 11 * (∑ z ∈ R, c z) ≤ R.card * (M + 110 - v) := by
      rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun z hr => by have := hcost z hr; omega
    have hle := Nat.mul_le_mul_right (M + 110 - v) (by omega : R.card ≤ 1)
    omega
  have hfew : R.card ≤ 4 := by
    by_contra! h
    have h := eleven_side_sum hforbid (fun _ : Fin 2 => R) (fun _ => M) (by decide)
      (by decide) (by simp; omega) (fun _ => hz) fun _ z hr =>
        hsmall hr (by have := (Finset.mem_filter.mp hr).2.2; unfold T c; omega)
    simp at h
    omega
  obtain ⟨z, hzR, hzmax⟩ := Finset.exists_max_image R T (Finset.card_pos.mp (by omega))
  let P := R.erase z
  have hP : P ⊆ R := Finset.erase_subset _ _
  have hcardP : P.card = R.card - 1 := Finset.card_erase_of_mem hzR
  have hsum : (∑ y ∈ P, c y) + c z = ∑ y ∈ R, c y := Finset.sum_erase_add _ _ hzR
  have hcostz := hcost z hzR
  by_cases htwo : R.card = 2
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : P.card = 1)
    have hcostx := hcost x (hP (by simp [hx]))
    rw [hx, Finset.sum_singleton] at hsum
    have h := eleven_side_sum hforbid (fun _ : Fin 5 => R) (fun _ => T z) (by decide)
      (by decide) (by simp [htwo]) (fun _ => hz) fun _ y hr => hsmall hr (hzmax y hr)
    simp at h
    omega
  obtain ⟨y, hyP, hymax⟩ := Finset.exists_max_image P T (Finset.card_pos.mp (by omega))
  have hcosty := hcost y (hP hyP)
  have hsum' := Finset.sum_erase_add P c hyP
  have hcard := Finset.card_erase_of_mem hyP
  have hzP : 0 ∉ P := fun h => hz (hP h)
  have hthree : R.card = 3 := by
    by_contra hne
    let Q := P.erase y
    have hQ : Q ⊆ P := Finset.erase_subset _ _
    have hzQ : 0 ∉ Q := fun h => hzP (hQ h)
    have hcardQ : Q.card = 2 := by unfold Q; omega
    obtain ⟨x, hxQ, hxmax⟩ := Finset.exists_max_image Q T (Finset.card_pos.mp (by omega))
    have hcostx := hcost x (hP (hQ hxQ))
    have hsum'' := Finset.sum_erase_add Q c hxQ
    have hlast := Finset.card_erase_of_mem hxQ
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by omega : (Q.erase x).card = 1)
    have hwQ := Finset.mem_of_mem_erase (by simp [hw] : w ∈ Q.erase x)
    have hcostw := hcost w (hP (hQ hwQ))
    rw [hw, Finset.sum_singleton] at hsum''
    have hzw : (0 : ZMod 11) ∉ ({w} : Finset (ZMod 11)) := by
      rw [← hw]
      exact fun h => hzQ (Finset.mem_of_mem_erase h)
    have h := eleven_side_sum hforbid (![{w}, Q, P, R] : Fin 4 → Finset (ZMod 11))
      ![T w, T x, T y, T z] (by decide) (by decide) (by
        rw [Fin.sum_univ_four]
        change 10 ≤ ({w} : Finset (ZMod 11)).card + Q.card + P.card + R.card
        rw [Finset.card_singleton]
        omega) (by intro i; fin_cases i <;> first | exact hzw | exact hzQ | exact hzP | exact hz)
      (by
        intro i
        fin_cases i
        · intro r hr
          have he : r = w := Finset.mem_singleton.mp hr
          subst r
          exact hsmall (hP (hQ hwQ)) le_rfl
        · exact fun r hr => hsmall (hP (hQ hr)) (hxmax r hr)
        · exact fun r hr => hsmall (hP hr) (hymax r hr)
        · exact fun r hr => hsmall hr (hzmax r hr))
    rw [Fin.sum_univ_four] at h
    change 10 * v < T w + T x + T y + T z + D at h
    unfold Q at hsum''
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (P.erase y).card = 1)
  have hcostx := hcost x (hP (Finset.mem_of_mem_erase (by simp [hx] : x ∈ P.erase y)))
  rw [hx, Finset.sum_singleton] at hsum'
  have h := eleven_side_sum hforbid (![P, P, R, R] : Fin 4 → Finset (ZMod 11))
    ![T y, T y, T z, T z] (by decide) (by decide) (by
      rw [Fin.sum_univ_four]
      change 10 ≤ P.card + P.card + R.card + R.card
      omega) (by intro i; fin_cases i <;> first | exact hzP | exact hz) (by
      intro i
      fin_cases i
      · exact fun w hr => hsmall (hP hr) (hymax w hr)
      · exact fun w hr => hsmall (hP hr) (hymax w hr)
      · exact fun w hr => hsmall hr (hzmax w hr)
      · exact fun w hr => hsmall hr (hzmax w hr))
  rw [Fin.sum_univ_four] at h
  change 10 * v < T y + T y + T z + T z + D at h
  omega

/-- The two cutoffs adjacent to three tenths lie in the order-eleven range. -/
theorem eleven_side_order {v N D : ℕ} {A : Finset ℕ} (hD : 10000 ≤ D) (hDv : 10000 * D ≤ v)
    (hN₀ : 295 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 308 * v) (hA : A ⊆ Finset.Icc 1 N)
    (hsize₂ : 3 * N ≤ 11 * A.card + 3 * v + 200) (hsize₃ : 4 * N ≤ 11 * A.card + 6 * v + 200)
    (hforbid : ∀ B ⊆ A, (∀ x ∈ B, ¬ 11 ∣ x) → (∑ x ∈ B, x) ≡ 10 * v [MOD 11] →
      (∑ x ∈ B, x) + D ≤ 10 * v → False) :
    ∃ (x : ℕ) (B : Finset ℕ), ¬ 11 ∣ x ∧ 10 ≤ B.card ∧ B ⊆ A ∧
      ∀ y ∈ B, y ≡ x [MOD 11] ∧ y ≤ v + 10 * D :=
  eleven_ramp_order hD hDv (by omega) (by omega) hA hsize₂ hsize₃ hforbid

end Erdos361.Reciprocal
