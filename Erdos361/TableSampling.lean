module

public import Erdos361.ComputableMaximum
public import Erdos361.RealParameters
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith

/-!
# Sampling a certified gcd table

The period and cutoff suffice for computing entries. Evaluate the finite
maximum once in each gcd class represented on the tail.
-/

@[expose] public section

namespace Erdos361

/-- For a positive period, this modulus lies in the residue class of `g`
strictly beyond the cutoff. -/
def gcdRepresentative (Q N g : ℕ) : ℕ := g + Q * (N / Q + 1)

private theorem gcdRepresentative_gt {Q : ℕ} (hQ : 0 < Q) (N g : ℕ) :
    N < gcdRepresentative Q N g := by
  have hmod := Nat.mod_lt N hQ
  have hdiv := Nat.div_add_mod N Q
  unfold gcdRepresentative
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Sample the normalized maximum at one large argument for each gcd index. -/
def sampleGcdTable (c : NonnegRatCode) (bounds : ℕ × ℕ) : List NonnegRatCode :=
  (List.range (bounds.1 + 1)).map fun g =>
    let n := gcdRepresentative bounds.1 bounds.2 g
    (computedMaximum c n, n - 1)

/-- Table sampling is primitive recursive in the code and bounds. -/
theorem primrec_sampleGcdTable : Primrec₂ sampleGcdTable := by
  have hp : Primrec (fun p : (NonnegRatCode × (ℕ × ℕ)) × ℕ =>
      gcdRepresentative p.1.2.1 p.1.2.2 p.2) := by
    let hQ := Primrec.fst.comp (Primrec.snd.comp
      (Primrec.fst : Primrec (Prod.fst : (NonnegRatCode × (ℕ × ℕ)) × ℕ → _)))
    let hN := Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst : Primrec (Prod.fst : (NonnegRatCode × (ℕ × ℕ)) × ℕ → _)))
    exact Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp hQ (Primrec.succ.comp (Primrec.nat_div.comp hN hQ)))
  have hindices : Primrec (fun p : NonnegRatCode × (ℕ × ℕ) => List.range (p.2.1 + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
  have hentry : Primrec₂ (fun (p : NonnegRatCode × (ℕ × ℕ)) (g : ℕ) =>
      (computedMaximum p.1 (gcdRepresentative p.2.1 p.2.2 g),
        gcdRepresentative p.2.1 p.2.2 g - 1)) :=
    ((primrec_computedMaximum.comp (Primrec.fst.comp Primrec.fst) hp).pair
      (Primrec.nat_sub.comp hp (Primrec.const 1))).to₂
  exact (Primrec.list_map hindices hentry).to₂

@[simp] theorem sampleGcdTable_length (c : NonnegRatCode) (Q N : ℕ) :
    (sampleGcdTable c (Q, N)).length = Q + 1 := by
  simp [sampleGcdTable]

private theorem sampleGcdTable_at (c : NonnegRatCode) {Q N g : ℕ}
    (hQ : 0 < Q) (hg : g ≤ Q) :
    computedTableAt (sampleGcdTable c (Q, N)) g =
      (maximumSize c.decode (gcdRepresentative Q N g) : ℚ) / gcdRepresentative Q N g := by
  have hpos := (Nat.zero_le N).trans_lt (gcdRepresentative_gt hQ N g)
  have heq : gcdRepresentative Q N g - 1 + 1 = gcdRepresentative Q N g := by omega
  have hin : g < Q + 1 := Nat.lt_succ_of_le hg
  unfold computedTableAt sampleGcdTable
  simp only [List.getElem?_map, List.getElem?_range hin, Option.map_some, Option.getD_some,
    NonnegRatCode.decode, computedMaximum_eq]
  have hcast : ((gcdRepresentative Q N g - 1 : ℕ) : ℚ) + 1 = gcdRepresentative Q N g := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun a : ℕ => (a : ℚ)) heq
  rw [hcast]

/-- If a table works at tolerance `ε`, samples at the same cutoff give an
explicit table at tolerance `2 * ε`. -/
theorem sampleGcdTable_correct (c : NonnegRatCode) {Q N : ℕ} {ε : ℚ} (hQ : 0 < Q)
    (h : ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSize c.decode n : ℚ) / n - table (n.gcd Q)| ≤ ε) :
    ∀ n ≥ N, |(maximumSize c.decode n : ℚ) / n -
      computedTableAt (sampleGcdTable c (Q, N)) (n.gcd Q)| ≤ 2 * ε := by
  obtain ⟨table, htable⟩ := h
  intro n hn
  let g := n.gcd Q
  have hg : g ∣ Q := Nat.gcd_dvd_right n Q
  have hrepg : (gcdRepresentative Q N g).gcd Q = g := by
    rw [gcdRepresentative, Nat.gcd_add_mul_left_left, Nat.gcd_eq_left hg]
  have hm := htable _ (gcdRepresentative_gt hQ N g).le
  rw [hrepg] at hm
  rw [sampleGcdTable_at c hQ (Nat.le_of_dvd hQ hg)]
  calc
    _ ≤ |(maximumSize c.decode n : ℚ) / n - table g| +
          |table g - (maximumSize c.decode (gcdRepresentative Q N g) : ℚ) /
            gcdRepresentative Q N g| := abs_sub_le _ _ _
    _ ≤ ε + ε := add_le_add (htable n hn) (by rwa [abs_sub_comm])
    _ = 2 * ε := (two_mul ε).symm

/-- Transferring a rational table to a real parameter costs the endpoint
distance and the rounding term `1 / n`. -/
theorem real_table_error_of_rat {c : ℝ} {q ε b : ℚ} {n : ℕ} (hc : 0 ≤ c)
    (hq : 0 ≤ q) (hn : 0 < n) (hround : (1 : ℝ) / n ≤ (ε : ℝ) / 3)
    (hclose : |c - (q : ℝ)| ≤ (ε : ℝ) / 3)
    (happrox : |(maximumSize q n : ℚ) / n - b| ≤ ε / 3) :
    |(maximumSizeReal c n : ℝ) / n - (b : ℝ)| ≤ (ε : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hshift := abs_maximumSizeReal_sub_le (d := (q : ℝ)) hc (by exact_mod_cast hq) n
  rw [maximumSizeReal_ratCast] at hshift
  have hnorm : |(maximumSizeReal c n : ℝ) / n - (maximumSize q n : ℝ) / n| ≤
      |c - (q : ℝ)| + 1 / n := by
    rw [← sub_div, abs_div, abs_of_pos hn']
    calc
      _ ≤ (|c - (q : ℝ)| * n + 1) / n := div_le_div_of_nonneg_right hshift hn'.le
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hn'.ne']
  have hb : |(maximumSize q n : ℝ) / n - (b : ℝ)| ≤ (ε : ℝ) / 3 := by
    have h := (Rat.cast_le (K := ℝ)).mpr happrox
    push_cast at h
    exact h
  calc
    _ ≤ |(maximumSizeReal c n : ℝ) / n - (maximumSize q n : ℝ) / n| +
        |(maximumSize q n : ℝ) / n - (b : ℝ)| := abs_sub_le _ _ _
    _ ≤ (ε : ℝ) := by linarith

end Erdos361
