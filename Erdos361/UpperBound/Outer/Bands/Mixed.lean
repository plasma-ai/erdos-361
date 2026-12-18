module

public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Kneser bounds for a word with two row heights

For a budgeted word of `r` copies of one row and `u` copies of another row, the same
stabilizer quotient bounds both ranks. When its index is at least `D`, its weighted
density bound can be relaxed to one independent of the index. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

open OpenMathAgents (sumFinset)

/-- A family sumset is the pointwise sum of the family of finsets. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

open Classical in
/-- A budgeted mixed word has a missing quotient where the projected word is aperiodic. -/
theorem exists_mixedRowRanks_aperiodic {S : AddSubmonoid ℕ} {n x Y Z r u : ℕ} (hn : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hr : 0 < r) (hu : 0 < u) (hbudget : r * Y + u * Z < n + x) :
    ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ 0 < d ∧
      let B := (rowResidues S x Y).image (ZMod.cast : ZMod x → ZMod d)
      let C := (rowResidues S x Z).image (ZMod.cast : ZMod x → ZMod d)
      let j := B.card
      let j' := C.card
      1 ≤ j ∧ 1 ≤ j' ∧ r * (j - 1) + u * (j' - 1) + 2 ≤ d ∧
        (rowResidues S x Y).card * d ≤ j * x ∧ (rowResidues S x Z).card * d ≤ j' * x ∧
        Aperiodic (r • B + u • C) ∧ (n : ZMod d) ∉ r • B + u • C := by
  let : NeZero x := ⟨hx.ne'⟩
  let T : Fin (r + u) → ℕ := Fin.addCases (fun _ => Y) (fun _ => Z)
  let A (i : Fin (r + u)) := rowResidues S x (T i)
  have hT : ∑ i, T i = r * Y + u * Z := by
    rw [Fin.sum_univ_add]
    simp [T]
  have hmiss : (n : ZMod x) ∉ sumFinset A :=
    Shared.wordOmission S n x (r + u) T hn hxS hx (by omega)
  have hzero (i : Fin (r + u)) : (0 : ZMod x) ∈ A i := zero_mem_rowResidues S x (T i)
  obtain ⟨d, hdx, hd, hpre, hap, _, hrank, hcard⟩ := Shared.kneserZModQuotient x (r + u) A
    (by omega) (fun i => ⟨0, hzero i⟩)
  have hdn : ¬ d ∣ n := by
    intro hdn
    apply hmiss
    apply (hpre _).mpr
    rw [ZMod.cast_natCast hdx, (ZMod.natCast_eq_zero_iff _ _).mpr hdn]
    exact (OpenMathAgents.mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => by simpa using Finset.mem_image_of_mem ZMod.cast (hzero i), by simp⟩
  refine ⟨d, hdx, hdn, hd, ?_⟩
  let B := (rowResidues S x Y).image (ZMod.cast : ZMod x → ZMod d)
  let C := (rowResidues S x Z).image (ZMod.cast : ZMod x → ZMod d)
  let j := B.card
  let j' := C.card
  have hj : 1 ≤ j := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues S x Y)⟩
  have hj' : 1 ≤ j' := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues S x Z)⟩
  have hsum := hrank _ hmiss
  rw [Fin.sum_univ_add] at hsum
  simp only [A, T, Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  change r * j + u * j' + 2 ≤ d + (r + u) at hsum
  have hleft : r * (j - 1) + r = r * j := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  have hright : u * (j' - 1) + u = u * j' := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj']
  have hword : sumFinset (fun i => (A i).image (ZMod.cast : ZMod x → ZMod d)) =
      r • B + u • C := by
    simp only [B, C, sumFinset_eq_sum, Fin.sum_univ_add, A, T, Fin.addCases_left,
      Fin.addCases_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  change 1 ≤ j ∧ 1 ≤ j' ∧ r * (j - 1) + u * (j' - 1) + 2 ≤ d ∧ _
  refine ⟨hj, hj', by omega, ?_, ?_, hword ▸ hap, ?_⟩
  · simpa only [A, T, Fin.addCases_left] using hcard ((⟨0, hr⟩ : Fin r).castAdd u)
  · simpa only [A, T, Fin.addCases_right] using hcard ((⟨0, hu⟩ : Fin u).natAdd r)
  · intro hn'
    apply hmiss ((hpre _).mpr ?_)
    rwa [ZMod.cast_natCast hdx, hword]

/-- A budgeted mixed word gives a missing divisor of `x` and two projected ranks. -/
theorem exists_mixedRowRanks {S : AddSubmonoid ℕ} {n x Y Z r u : ℕ} (hn : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hr : 0 < r) (hu : 0 < u) (hbudget : r * Y + u * Z < n + x) :
    ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ 0 < d ∧
      let j := ((rowResidues S x Y).image (ZMod.cast : ZMod x → ZMod d)).card
      let j' := ((rowResidues S x Z).image (ZMod.cast : ZMod x → ZMod d)).card
      1 ≤ j ∧ 1 ≤ j' ∧ r * (j - 1) + u * (j' - 1) + 2 ≤ d ∧
        (rowResidues S x Y).card * d ≤ j * x ∧ (rowResidues S x Z).card * d ≤ j' * x := by
  obtain ⟨d, hdx, hdn, hd, hj, hj', hrank, hY, hZ, -, -⟩ :=
    exists_mixedRowRanks_aperiodic hn hxS hx hr hu hbudget
  exact ⟨d, hdx, hdn, hd, hj, hj', hrank, hY, hZ⟩

/-- In an even quotient, the half-word avoids both fixed points of reflection about an even
target. For even multiplicities this adds two to the mixed rank penalty. -/
theorem mixedRowRanks_even {n d r u : ℕ} [NeZero d] {B C : Finset (ZMod d)}
    (hn : Even n) (hd : d % 2 = 0) (hr : r % 2 = 0) (hu : u % 2 = 0) (hru : 0 < r + u)
    (hB : 1 ≤ B.card) (hC : 1 ≤ C.card) (hap : Aperiodic (r • B + u • C))
    (hmiss : (n : ZMod d) ∉ r • B + u • C) : r * (B.card - 1) + u * (C.card - 1) + 4 ≤ d := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + s := ⟨r / 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, u = t + t := ⟨u / 2, by omega⟩
  let A : Fin (s + t) → Finset (ZMod d) := Fin.addCases (fun _ => B) (fun _ => C)
  let H := sumFinset A
  have hH : H = s • B + t • C := by
    simp only [H, A, sumFinset_eq_sum, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hword : (s + s) • B + (t + t) • C = H + H := by
    rw [hH, add_nsmul, add_nsmul]
    ac_rfl
  rw [hword] at hap hmiss
  have hA (i : Fin (s + t)) : (A i).Nonempty := by
    refine Fin.addCases ?_ ?_ i <;> intro j
    · simpa only [A, Fin.addCases_left] using Finset.card_pos.mp hB
    · simpa only [A, Fin.addCases_right] using Finset.card_pos.mp hC
  have hK := Shared.sum_card_le_of_aperiodic (by omega : 1 ≤ s + t) A hA
    (Shared.Aperiodic.of_add hap)
  simp only [A, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hK
  have hhalf := (Shared.halfWordZMod d n H hmiss).2 (Nat.even_iff.mpr hd) hn
  have hB' : s * (B.card - 1) + s = s * B.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hB]
  have hC' : t * (C.card - 1) + t = t * C.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hC]
  change s * B.card + t * C.card ≤ H.card + (s + t - 1) at hK
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- A common index `d ≥ D` bounds the weighted sum of the two normalized row masses. -/
theorem mixedRowMass_le_indexTail {d D r u j j' : ℕ} {a X Y : ℝ}
    (hD : 0 < D) (hd : D ≤ d) (hr : 0 < r) (hu : 0 < u) (ha : 0 ≤ a)
    (hj : 1 ≤ j) (hj' : 1 ≤ j') (hrank : r * (j - 1) + u * (j' - 1) + 2 ≤ d)
    (hX : (d : ℝ) * X ≤ a * j) (hY : (d : ℝ) * Y ≤ a * j') :
    (r : ℝ) * X + u * Y ≤ a * (1 + ((r : ℝ) + u - 2) / D) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hd' : (D : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := hD'.trans_le hd'
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hrank' : (r : ℝ) * j + u * j' ≤ d + (r + u - 2) := by
    have h : (((r * (j - 1) + u * (j' - 1) + 2 : ℕ)) : ℝ) ≤ d := by exact_mod_cast hrank
    push_cast [Nat.cast_sub hj, Nat.cast_sub hj'] at h
    linarith
  have hweighted : (d : ℝ) * ((r : ℝ) * X + u * Y) ≤ a * ((d : ℝ) + (r + u - 2)) :=
    calc (d : ℝ) * ((r : ℝ) * X + u * Y) = r * (d * X) + u * (d * Y) := by ring
      _ ≤ r * (a * j) + u * (a * j') :=
        add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
          (mul_le_mul_of_nonneg_left hY (by positivity))
      _ = a * ((r : ℝ) * j + u * j') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrank' ha
  have hratio : ((r : ℝ) + u - 2) / d ≤ ((r : ℝ) + u - 2) / D :=
    div_le_div_of_nonneg_left (by linarith) hD' hd'
  calc (r : ℝ) * X + u * Y ≤ a * (1 + ((r : ℝ) + u - 2) / d) := by
        refine le_of_mul_le_mul_left ?_ hd0
        calc (d : ℝ) * ((r : ℝ) * X + u * Y) ≤ a * ((d : ℝ) + (r + u - 2)) := hweighted
          _ = (d : ℝ) * (a * (1 + ((r : ℝ) + u - 2) / d)) := by
            field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hratio) ha

/-- The mixed tail budget bounds the sum by filling the less costly row first. -/
theorem mixedRowMass_le_of_budget {r u C L R X Y : ℝ}
    (hr : 0 < r) (hru : r ≤ u) (hX : X ≤ L) (hY : Y ≤ R) (hY0 : 0 ≤ Y)
    (hbudget : r * X + u * Y ≤ C) :
    let X' := min L (C / r)
    X + Y ≤ X' + min R ((C - r * X') / u) := by
  intro X'
  have hu : 0 < u := hr.trans_le hru
  have hX' : X ≤ X' := le_min hX ((le_div_iff₀ hr).mpr (by nlinarith [mul_nonneg hu.le hY0]))
  rw [add_min]
  refine le_min (add_le_add hX' hY) ?_
  rw [← sub_le_iff_le_add', le_div_iff₀ hu]
  nlinarith [mul_nonneg (sub_nonneg.mpr hru) (sub_nonneg.mpr hX')]

end Erdos361
