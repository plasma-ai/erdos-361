module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-! # One and two physical windows at large minimum in row 13 -/

@[expose] public section

open scoped BigOperators Pointwise

namespace Erdos361.Row13

/-- The image of the projected prefix at cutoff `E` in the cyclic quotient of order `e`. -/
noncomputable def largeSupport (S : AddSubmonoid ℕ) (x E e : ℕ) : Finset (ZMod e) :=
  (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod e)

private theorem mem_largeSupport {S : AddSubmonoid ℕ} {x E e z : ℕ}
    (he : e ∣ x) (hz : z ∈ S) (hzE : z ≤ E) : (z : ZMod e) ∈ largeSupport S x E e :=
  Finset.mem_image.mpr ⟨(z : ZMod x), natCast_mem_rowResidues hz hzE, ZMod.cast_natCast he z⟩

/-- The stabilizer quotient for a word with two top slots and one shorter slot.
Its ranks, nested supports, reflected omission and individual projected capacities all
come from the same quotient. -/
theorem large_projection {S : AddSubmonoid ℕ} {n x E V : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hVE : V ≤ E) (hbudget : 2 * E + V < n + x) :
    ∃ e : ℕ, let A := largeSupport S x E e; let B := largeSupport S x V e
      0 < e ∧ e ∣ x ∧ ¬ e ∣ n ∧ B ⊆ A ∧ (n : ZMod e) ∉ A + A ∧
        2 * A.card + B.card ≤ e + 1 ∧
        (rowResidues S x E).card * e ≤ A.card * x ∧
        (rowResidues S x V).card * e ≤ B.card * x := by
  classical
  have : NeZero x := ⟨hx.ne'⟩
  let T : Fin 3 → ℕ := ![E, E, V]
  let D (i : Fin 3) := rowResidues S x (T i)
  have hT : ∑ i, T i + 1 ≤ n + x := by
    simp only [T, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    omega
  have hmiss : (n : ZMod x) ∉ OpenMathAgents.sumFinset D :=
    Shared.wordOmission S n x 3 T hn hxS hx hT
  obtain ⟨e, hex, hep, hiff, -, -, hrank, hcap⟩ :=
    Shared.kneserZModQuotient x 3 D (by decide) fun _ => ⟨0, zero_mem_rowResidues _ _ _⟩
  let A := largeSupport S x E e
  let B := largeSupport S x V e
  have hfun : (fun i => (D i).image (ZMod.cast : ZMod x → ZMod e)) = ![A, A, B] := by
    funext i; fin_cases i <;> rfl
  have hmiss' := hmiss
  rw [hiff, ZMod.cast_natCast hex n, hfun] at hmiss'
  change (n : ZMod e) ∉ ((0 + A) + A) + B at hmiss'
  rw [zero_add] at hmiss'
  have hsub : B ⊆ A := Finset.image_subset_image (rowResidues_mono S x hVE)
  have hB0 : (0 : ZMod e) ∈ B := by
    simpa using (mem_largeSupport (e := e) hex S.zero_mem (Nat.zero_le V))
  have hA0 := hsub hB0
  have hmissA : (n : ZMod e) ∉ A + A := fun h => hmiss' (by simpa using Finset.add_mem_add h hB0)
  have hent : ¬ e ∣ n := by
    intro h
    apply hmissA
    rw [(ZMod.natCast_eq_zero_iff n e).mpr h]
    simpa using Finset.add_mem_add hA0 hA0
  have hr := hrank n hmiss
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hr
  change A.card + (A.card + B.card) + 2 ≤ e + 3 at hr
  exact ⟨e, hep, hex, hent, hsub, hmissA, by change 2 * A.card + B.card ≤ e + 1; omega, hcap 0, hcap 2⟩

private theorem physical_prefix_cap {S : AddSubmonoid ℕ} {x E e : ℕ}
    (he : 0 < e) (hex : e ∣ x) (hmin : x = leastPositive S) :
    semigroupPrefixCard S E * e ≤ (largeSupport S x E e).card * (E - x + e) := by
  classical
  let A := largeSupport S x E e
  let X := (Finset.Icc 1 E).filter (· ∈ S)
  have hX : ∀ z ∈ X, (z : ZMod e) ∈ A := fun z hz =>
    let ⟨hzE, hzS⟩ := Finset.mem_filter.mp hz
    mem_largeSupport hex hzS (Finset.mem_Icc.mp hzE).2
  change X.card * e ≤ A.card * _
  rw [Finset.card_eq_sum_card_fiberwise hX, Finset.sum_mul]
  have hf (r : ZMod e) (_ : r ∈ A) :
      (X.filter (fun z : ℕ => (z : ZMod e) = r)).card * e ≤ E - x + e := by
    rw [Nat.mul_comm]
    apply card_mul_le_of_same_label he _ r
    intro z hz
    obtain ⟨hzX, hzr⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp (show z ∈ X from hzX)
    have hz' := Finset.mem_Icc.mp hzI
    rw [hmin]
    exact ⟨Nat.sInf_le (show z ∈ {v | 0 < v ∧ v ∈ S} from ⟨hz'.1, hzS⟩), hz'.2, hzr⟩
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_sum hf

private theorem one_window_card {S : AddSubmonoid ℕ} {x E : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hmin : x = leastPositive S) (hE : x ≤ E) (hE' : E < 2 * x) :
    (rowResidues S x E).card = semigroupPrefixCard S E := by
  have hz : semigroupPrefixCard S (E - x) = 0 := by
    by_contra h
    have hle := (Shared.leastPositive_le_of_semigroupPrefixCard_pos (Nat.pos_of_ne_zero h)).2
    omega
  simpa [hz, Nat.not_lt_of_ge hE] using Shared.card_rowResidues_add hxS hx (T := E)

/-- With just one occupied window, the projected count is bounded by a third of the
period with its order correction. Physical packing charges the same support only for
the width from the least positive member to the cutoff. -/
theorem large_one_window {S : AddSubmonoid ℕ} {n x E : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hmin : x = leastPositive S) (hn : n ∉ S)
    (hE : x ≤ E) (hE' : E < 2 * x) (hbudget : 3 * E < n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧ ¬ e ∣ n ∧ 3 * (semigroupPrefixCard S E * e) ≤ (e + 1) * x ∧
      semigroupPrefixCard S E * e ≤ ((e + 1) / 3) * (E - x + e) := by
  obtain ⟨e, he, hex, hen, -, -, hr, hcap, -⟩ :=
    large_projection hxS hx hn (V := E) le_rfl (by omega)
  have heq := one_window_card hxS hx hmin hE hE'
  rw [heq] at hcap
  let k := (largeSupport S x E e).card
  change 2 * k + k ≤ e + 1 at hr
  have hthree := Nat.mul_le_mul_right x (show 3 * k ≤ e + 1 by omega)
  have hxcap := Nat.mul_le_mul_left 3 hcap
  have hfixed := physical_prefix_cap (E := E) he hex hmin
  refine ⟨e, he, hex, hen, ?_, hfixed.trans (Nat.mul_le_mul_right _ (show k ≤ (e + 1) / 3 by omega))⟩
  simpa only [Nat.mul_assoc] using hxcap.trans (by simpa only [Nat.mul_assoc, k] using hthree)

private theorem four_prefix {S : AddSubmonoid ℕ} {x E n : ℕ}
    (hex : 4 ∣ x) (hx : 0 < x) (hE : x ≤ E) (hn30 : 30 ∣ n)
    (hmiss : (n : ZMod 4) ∉ largeSupport S x E 4 + largeSupport S x E 4) :
    4 * semigroupPrefixCard S E ≤ E := by
  classical
  let A := largeSupport S x E 4
  have hA0 : (0 : ZMod 4) ∈ A := by
    simpa using (mem_largeSupport hex S.zero_mem (Nat.zero_le E))
  have htwo := (Shared.halfWordZMod 4 n A hmiss).2 (by decide) (even_iff_two_dvd.mpr
    ((by decide : 2 ∣ 30).trans hn30))
  have hsub : A ⊆ {0} := fun r hr => by
    rw [Finset.mem_singleton]
    exact Finset.card_le_one.mp (by omega : A.card ≤ 1) r hr 0 hA0
  let X := (Finset.Icc 1 E).filter (· ∈ S)
  have hpack := card_mul_le_of_same_label (lo := 4) (hi := E) (by decide : 0 < 4) X 0
    (fun z hz => by
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp (show z ∈ X from hz)
      have ⟨hz₀, hzE⟩ := Finset.mem_Icc.mp hzI
      have hz0 := Finset.mem_singleton.mp (hsub (mem_largeSupport hex hzS hzE))
      have hd := (ZMod.natCast_eq_zero_iff z 4).mp hz0
      exact ⟨Nat.le_of_dvd hz₀ hd, hzE, hz0⟩)
  have hx4 := Nat.le_of_dvd hx hex
  change 4 * X.card ≤ E
  omega

/-- With two occupied windows, nesting and the triple-word budget give the uniform
projected estimate and the sharper bound at fixed orders. At four the whole positive
prefix consists of multiples of four, and at seven the top rank is at most three. -/
theorem large_two_windows {S : AddSubmonoid ℕ} {n x E : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hmin : x = leastPositive S) (hn : n ∉ S) (hn30 : 30 ∣ n)
    (hE : 2 * x ≤ E) (hE' : E < 3 * x) (hbudget : 2 * E + (E - x) < n + x) :
    ∃ e k j : ℕ, 0 < e ∧ e ∣ x ∧ ¬ e ∣ n ∧ j ≤ k ∧ 2 * k + j ≤ e + 1 ∧
      3 * (semigroupPrefixCard S E * e) ≤ 2 * (e + 1) * x ∧
      semigroupPrefixCard S E * e ≤ k * x + j * (E - 2 * x + e) ∧
      (e = 4 → 4 * semigroupPrefixCard S E ≤ E) ∧ (e = 7 → k ≤ 3) := by
  obtain ⟨e, he, hex, hen, hsub, hmiss, hr, hcap, hcap'⟩ :=
    large_projection hxS hx hn (Nat.sub_le E x) hbudget
  let k := (largeSupport S x E e).card
  let j := (largeSupport S x (E - x) e).card
  have hjk : j ≤ k := Finset.card_le_card hsub
  change 2 * k + j ≤ e + 1 at hr
  have htop := Shared.card_rowResidues_add (T := E) hxS hx
  rw [ite_eq_right (by omega), Nat.add_zero] at htop
  have hbottom := one_window_card hxS hx hmin (show x ≤ E - x by omega) (by omega)
  have hsum : semigroupPrefixCard S E * e =
      (rowResidues S x E).card * e + semigroupPrefixCard S (E - x) * e := by rw [← htop, Nat.add_mul]
  rw [hbottom] at hcap'
  have hbound := Nat.add_le_add hcap hcap'
  have htotal := Nat.mul_le_mul_right x (show 3 * (k + j) ≤ 2 * (e + 1) by omega)
  have hphys := physical_prefix_cap (E := E - x) he hex hmin
  rw [show E - x - x = E - 2 * x by omega] at hphys
  refine ⟨e, k, j, he, hex, hen, hjk, hr, ?_, ?_, ?_, ?_⟩
  · rw [hsum]
    exact (Nat.mul_le_mul_left 3 hbound).trans (by
      simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, k, j] using htotal)
  · rw [hsum]
    exact Nat.add_le_add hcap hphys
  · rintro rfl
    exact four_prefix hex hx (by omega) hn30 hmiss
  · rintro rfl
    have h := (Shared.halfWordZMod 7 n _ hmiss).1 (by decide)
    change 2 * k + 1 ≤ 7 at h
    omega

end Erdos361.Row13
