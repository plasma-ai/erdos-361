module

public import Erdos361.BoundedPhaseTable
public import Erdos361.ComputableTableBounds
public import Erdos361.GridTable
public import Erdos361.TableSampling

/-!
# Assembly of the computable gcd table

The analytic and arithmetic bounds give the period and cutoff. The table
entries are normalized maxima at representatives of those gcd classes.
-/

@[expose] public section

namespace Erdos361

private theorem numerator_pos {x : NonnegRatCode} (h : 0 < x.decode) : 1 ≤ x.1 := by
  by_contra! hnum
  have hzero : x.1 = 0 := by omega
  simp [NonnegRatCode.decode, hzero] at h

private theorem decode_tableGridInput (x : ComputedTableInput) :
    (tableGridInput x).2.decode = x.2.decode / 12 := by
  have hden : 12 * (x.2.2 + 1) - 1 + 1 = 12 * (x.2.2 + 1) := by omega
  have hcast := congrArg (fun a : ℕ => (a : ℚ)) hden
  push_cast at hcast
  simp only [tableGridInput, NonnegRatCode.decode]
  rw [hcast, div_div, mul_comm (12 : ℚ)]

private theorem padding_error (x : ComputedTableInput) {n : ℕ}
    (hε : 0 < x.2.decode) (hn : tablePadding x ≤ n) :
    (1 : ℚ) / n ≤ x.2.decode / 9 := by
  have hden : 9 * (x.2.2 + 1) ≤ n := by
    unfold tablePadding at hn
    omega
  have hnum : (1 : ℚ) ≤ x.2.1 := by exact_mod_cast (numerator_pos hε)
  calc
    _ ≤ 1 / (9 * ((x.2.2 : ℚ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hden)
    _ ≤ x.2.decode / 9 := by
      rw [NonnegRatCode.decode, div_div, mul_comm ((x.2.2 : ℚ) + 1)]
      exact div_le_div_of_nonneg_right hnum (by positivity)

private theorem tableScorePrecision_pos (x : ComputedTableInput) :
    0 < tableScorePrecision x := by
  unfold tableScorePrecision
  positivity

private theorem tableScorePrecision_le (x : ComputedTableInput) (hε : 0 < x.2.decode) :
    (1 : ℝ) / (tableScorePrecision x : ℝ) ≤ (x.2.decode : ℝ) / 12 ∧
    (1 : ℝ) / (tableScorePrecision x : ℝ) ≤
      (1 / (computableGridGammaDen (tableGridInput x) : ℝ)) / 8 := by
  let d : ℝ := (x.2.2 : ℝ) + 1
  let u : ℝ := computableGridGammaDen (tableGridInput x)
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg x.2.2)
  have hu : 0 < u := Nat.cast_pos.mpr (computableGridGammaDen_pos _)
  have hp : (tableScorePrecision x : ℝ) = 24 * d * (u + 1) := by
    simp only [tableScorePrecision, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, d, u]
  have hnum : (1 : ℝ) ≤ x.2.1 := by exact_mod_cast (numerator_pos hε)
  rw [hp]
  constructor
  · calc
      _ ≤ 1 / (12 * d) := by
        apply one_div_le_one_div_of_le (by positivity)
        calc
          12 * d ≤ 24 * d := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ 24 * d * (u + 1) := by
            exact le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ (x.2.decode : ℝ) / 12 := by
        have he : (x.2.decode : ℝ) = (x.2.1 : ℝ) / d := by
          simp [NonnegRatCode.decode, d]
        rw [he, div_div, mul_comm d 12]
        exact div_le_div_of_nonneg_right hnum (by positivity)
  · rw [div_div, mul_comm u 8]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      8 * u ≤ 24 * (u + 1) := by linarith
      _ ≤ 24 * d * (u + 1) := by
        rw [mul_right_comm]
        exact le_mul_of_one_le_right (by positivity) hd

private theorem computedTableBounds_correct (x : ComputedTableInput)
    (hc : 0 < x.1.decode) (hε : 0 < x.2.decode) :
    let (Q, N) := computedTableBounds x
    0 < Q ∧ 0 < N ∧ tablePadding x ≤ N ∧
      ∃ table : ℕ → ℚ, ∀ n ≥ N,
        |(maximumSize x.1.decode n : ℚ) / n - table (n.gcd Q)| ≤ x.2.decode / 6 := by
  have hpad : 0 < tablePadding x := Nat.succ_pos _
  have hcast : ((x.1.2 : ℚ) + 1) = ((x.1.2 + 1 : ℕ) : ℚ) := by push_cast; rfl
  dsimp only
  unfold computedTableBounds
  split_ifs with hbranch
  · have hc1 : 1 ≤ x.1.decode := by
      rw [NonnegRatCode.decode, le_div_iff₀ (by positivity), one_mul, hcast]
      exact_mod_cast hbranch
    refine ⟨Nat.one_pos, hpad, le_rfl, fun _ => x.1.decode - 1 / 2, ?_⟩
    intro n hn
    apply (normalized_error_of_one_le hc1 (hpad.trans_le hn)).trans
    calc
      _ = (3 / 2) * ((1 : ℚ) / n) := by rw [← mul_div_assoc, mul_one]
      _ ≤ (3 / 2) * (x.2.decode / 9) :=
        mul_le_mul_of_nonneg_left (padding_error x hε hn) (by norm_num)
      _ = _ := by ring
  · have hc1 : x.1.decode < 1 := by
      rw [NonnegRatCode.decode, div_lt_iff₀ (by positivity), one_mul, hcast]
      exact_mod_cast (lt_of_not_ge hbranch)
    let p := tableGridInput x
    let D := computableGridD p
    let H := computableGridH p
    let d := computableGridDim p
    let K := computableGridK p
    let L := tableRowBound x
    let P := tableScorePrecision x
    have hδ : p.2.decode = x.2.decode / 12 := decode_tableGridInput x
    have hδpos : 0 < p.2.decode := hδ.symm ▸ div_pos hε (by norm_num)
    obtain ⟨hγ, hN, hcover, hrepair⟩ := computable_uniform_grid_masks p hc hc1 hδpos
    obtain ⟨tests, htests, hrows, mean, corr, hscores⟩ :=
      exists_grid_mask_scores_bounded D H d K P (tableScorePrecision_pos x)
    obtain ⟨hρε, hργ⟩ := tableScorePrecision_le x hε
    have hbudget : (p.2.decode : ℝ) + 1 / (P : ℝ) ≤ ((x.2.decode / 6 : ℚ) : ℝ) := by
      rw [hδ]
      push_cast
      linarith
    obtain ⟨models, hmodels, hcover', hrepair'⟩ := exists_grid_scored_mask_candidates
      x.1.decode (x.2.decode / 6) hbudget hγ hργ hN tests mean corr hscores hcover hrepair
    obtain ⟨table, htable⟩ := table_of_bounded_phase_scores (L := L)
      x.1.decode (x.2.decode / 6) tests models hrows htests hmodels hcover' hrepair'
    exact ⟨affinePatternPeriod_pos d L, hpad.trans_le (le_max_left _ _), le_max_left _ _,
      table, fun n hn => htable n ((le_max_right _ _).trans hn)⟩

/-- Compute the period, cutoff and sampled table from the input codes. -/
def computedGcdTable (x : ComputedTableInput) : ComputedTableOutput :=
  let bounds := computedTableBounds x
  (bounds.1, bounds.2, sampleGcdTable x.1 bounds)

private theorem computable_computedGcdTable : Computable computedGcdTable :=
  ((Primrec.fst.comp primrec_computedTableBounds).pair
    ((Primrec.snd.comp primrec_computedTableBounds).pair
      (primrec_sampleGcdTable.comp Primrec.fst primrec_computedTableBounds))).to_comp

private theorem computedGcdTable_correct (x : ComputedTableInput)
    (hc : 0 < x.1.decode) (hε : 0 < x.2.decode) :
    let (Q, N, table) := computedGcdTable x
    0 < Q ∧ 0 < N ∧ tablePadding x ≤ N ∧ table.length = Q + 1 ∧
      ∀ n : ℕ, N ≤ n →
        |(maximumSize x.1.decode n : ℚ) / n - computedTableAt table (n.gcd Q)| ≤
          x.2.decode / 3 := by
  have h := computedTableBounds_correct x hc hε
  rcases hb : computedTableBounds x with ⟨Q, N⟩
  rw [hb] at h
  obtain ⟨hQ, hN, hpad, htable⟩ := h
  rw [computedGcdTable, hb]
  refine ⟨hQ, hN, hpad, sampleGcdTable_length _ _ _, fun n hn => ?_⟩
  calc
    _ ≤ 2 * (x.2.decode / 6) := sampleGcdTable_correct x.1 hQ htable n hn
    _ = _ := by ring

/-- One primitive recursive construction supplies both rational and relative
real gcd tables on the returned tail. -/
theorem computed_gcd_tables_proved :
    ∃ run : ComputedTableInput → ComputedTableOutput, Computable run ∧
      (∀ x : ComputedTableInput, 0 < x.1.decode → 0 < x.2.decode →
        let (Q, N, table) := run x
        0 < Q ∧ 0 < N ∧ table.length = Q + 1 ∧
          ∀ n : ℕ, N ≤ n →
            |(maximumSize x.1.decode n : ℚ) / n - computedTableAt table (n.gcd Q)| ≤
              x.2.decode) ∧
      (∀ (c : ℝ) (x : ComputedTableInput), 0 < c → 0 < x.1.decode → 0 < x.2.decode →
        |c - (x.1.decode : ℝ)| ≤ (x.2.decode : ℝ) / 3 →
        let (Q, N, table) := run x
        0 < Q ∧ 0 < N ∧ table.length = Q + 1 ∧
          ∀ n : ℕ, N ≤ n →
            |(maximumSizeReal c n : ℝ) / n - (computedTableAt table (n.gcd Q) : ℝ)| ≤
              (x.2.decode : ℝ)) := by
  refine ⟨computedGcdTable, computable_computedGcdTable, ?_, ?_⟩
  · intro x hc hε
    have h := computedGcdTable_correct x hc hε
    rcases hr : computedGcdTable x with ⟨Q, N, table⟩
    rw [hr] at h
    obtain ⟨hQ, hN, _, ht, hbound⟩ := h
    exact ⟨hQ, hN, ht, fun n hn => (hbound n hn).trans (by linarith)⟩
  · intro c x hc hx hε hclose
    have h := computedGcdTable_correct x hx hε
    rcases hr : computedGcdTable x with ⟨Q, N, table⟩
    rw [hr] at h
    obtain ⟨hQ, hN, hpad, ht, hbound⟩ := h
    refine ⟨hQ, hN, ht, fun n hn => ?_⟩
    have hroundQ := (padding_error x hε (hpad.trans hn)).trans
      (show x.2.decode / 9 ≤ x.2.decode / 3 by linarith)
    have hround := (Rat.cast_le (K := ℝ)).mpr hroundQ
    push_cast at hround
    exact real_table_error_of_rat hc.le hx.le (hN.trans_le hn) hround hclose (hbound n hn)

end Erdos361
