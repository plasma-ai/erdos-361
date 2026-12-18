module

public import Erdos361.UpperBound.Anchors.A15.DonorGeometry
import Erdos361.Certificates.T6HighShell.Second
import Erdos361.Certificates.T6HighShell.Third
import Erdos361.Certificates.T6HighShell.TrimCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Translated Lev intervals at equality on the two-sevenths plateau

All four comparisons use closed affine constraints. The only surviving
brackets are the unit and step-three donors of the third interval.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open A15 Row20 Shared Certificates.T6HighShell

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t p : ℝ}

private theorem donor_size (D : DonorGeometry U S a t p) (hp : 0 ≤ p) {N : ℕ}
    (ht : t - a < ((N : ℝ) + 1) * p) : D.step * D.parameter ≤ N := by
  by_contra! h
  have hN : (N : ℝ) + 1 ≤ (D.step : ℝ) * D.parameter := by exact_mod_cast h
  exact ht.not_ge ((mul_le_mul_of_nonneg_right hN hp).trans (D.packing.1.trans D.packing.2.2))

/-- The three variables in every shell are the maximum height, least scale and mass. -/
private theorem donor_rows (D : DonorGeometry U S a t p) {lo hi c u r f : ℚ}
    (hh : a ≤ (hi : ℝ)) (hl : (lo : ℝ) ≤ a) (ht : t + (c : ℝ) * a ≤ u)
    (hp : (r : ℝ) * a - p ≤ f) :
    ∀ R ∈ ([⟨![0, 1, 0], hi⟩, ⟨![0, -1, 0], -lo⟩, ⟨![1, c, 0], u⟩,
      ⟨![-1, 1, (D.step : ℚ) * D.parameter], 0⟩,
      ⟨![1, -1, -(D.step * ((D.parameter : ℚ) + 1))], 0⟩,
      ⟨![0, r, -1], f⟩] : List (Bound 3)), R.Holds ![a + D.span, a, p] := by
  intro R hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Bound.Holds, Fin.sum_univ_three, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  · exact hh
  · linarith only [hl]
  · linarith only [ht, D.packing.2.2]
  · linarith only [D.packing.1]
  · linarith only [D.packing.2.1]
  · linarith only [hp]

/-- Excluding the first compatible lower endpoint leaves two consecutive arities.
The actual donor realizes the closed rows at this bracket. -/
private theorem donor_bracket (D : DonorGeometry U S a t p)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a) (hp : 0 ≤ p)
    (hdk : D.step * D.parameter ≤ 7) {s : ℕ}
    (hs : s = D.step ∨ (s = 1 ∧ D.residue = 0)) {rows : List (Bound 3)}
    (hbase : ∀ r ∈ rows, r.Holds ![a + D.span, a, p])
    (hstart : infeasible (leftRow D.step D.parameter (firstArity s D.parameter) :: rows) = true) :
    ∃ h : ℕ, firstArity s D.parameter ≤ h ∧ (h : ℝ) * a ≤ 1 ∧ s ∣ h ∧
      infeasible (rightRow D.step D.parameter h ::
        leftRow D.step D.parameter (h + s) :: rows) ≠ true ∧
      (h : ℝ) * a + ((h : ℝ) - 2 * D.parameter) * D.span +
        (D.parameter : ℝ) * (D.parameter + 1) * D.step * p ≤ 1 ∧
      1 ≤ ((h : ℝ) + s) * a + 2 * D.parameter * D.span -
        (D.parameter : ℝ) * (D.parameter + 1) * D.step * p := by
  let d := D.step
  let k := D.parameter
  let f := firstArity s k
  have hd : 0 < d := D.positive.1
  have hk : 0 < k := D.positive.2
  have hd₇ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk₇ := (Nat.le_mul_of_pos_left k hd).trans hdk
  have hsteps : ∀ i : Fin 8, 0 < i.val → i.val ∣ 420 := by decide +kernel
  have hd420 : d ∣ 420 := hsteps ⟨d, by omega⟩ hd
  have hs₀ : 0 < s := hs.elim (fun h => by rw [h]; exact hd) (fun h => by rw [h.1]; decide)
  have hs₇ : s ≤ 7 := hs.elim (fun h => by rw [h]; exact hd₇) (fun h => by rw [h.1]; decide)
  have hfirst : 2 * k ≤ f := firstArity_ge_seven hs₀ hs₇ hk₇
  have hdiv (m : ℕ) : s ∣ f + m * s := Nat.dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hcompat (m : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod d) = ((f + m * s : ℕ) : ZMod d) * D.residue := by
    filter_upwards [hS] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn.1)]
    rcases hs with h | h
    · change s = d at h
      rw [(ZMod.natCast_eq_zero_iff _ d).mpr (h ▸ hdiv m), zero_mul]
    · rw [h.2, mul_zero]
  let q : Fin 3 → ℝ := ![a + D.span, a, p]
  have hleft {h : ℕ} (hh : 1 ≤ (h : ℝ) * a + 2 * k * D.span -
      (k : ℝ) * (k + 1) * d * p) : (leftRow d k h).Holds q := by
    norm_num [leftRow, Bound.Holds, Fin.sum_univ_three, q, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast]
    nlinarith only [hh]
  have hright {h : ℕ} (hh : (h : ℝ) * a + ((h : ℝ) - 2 * k) * D.span +
      (k : ℝ) * (k + 1) * d * p ≤ 1) : (rightRow d k h).Holds q := by
    norm_num [rightRow, Bound.Holds, Fin.sum_univ_three, q, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast]
    nlinarith only [hh]
  rcases D.bracket ha hp hfirst hs₀ hcompat with hfirstrow | ⟨m, hm, hbefore, hafter⟩
  · exfalso
    apply infeasible_sound hstart q
    simpa only [List.mem_cons] using fun r hr => hr.elim (fun e => e ▸ hleft hfirstrow) (hbase r)
  let h := f + m * s
  have hbefore' : (h : ℝ) * a + ((h : ℝ) - 2 * k) * D.span +
      (k : ℝ) * (k + 1) * d * p ≤ 1 := by exact_mod_cast hbefore
  have heq : (f : ℝ) + ((m : ℝ) + 1) * s = (h : ℝ) + s := by dsimp [h]; push_cast; ring
  rw [heq] at hafter
  refine ⟨h, Nat.le_add_right _ _, by exact_mod_cast hm, hdiv m, ?_, hbefore', hafter⟩
  intro hbad
  apply infeasible_sound hbad q
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hright hbefore'
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hleft (by push_cast; exact hafter)
  exact hbase r hr

/-- Through `1/20` all arities are available below the first-period change. -/
theorem two_band_mid_donor_first (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : highStart ≤ a) (har : a ≤ 1 / 20)
    (hpf : benchmark - (41 / 44) * a ≤ P (anchor - 4 * a)) : False := by
  have ha : 0 < a := (by norm_num [highStart] : 0 < highStart).trans_le hal
  have hp : 0 < P (anchor - 4 * a) := by norm_num [benchmark] at hpf; linarith
  obtain ⟨D, hzero⟩ := exists_donorGeometry_at_cutoff hP
    (by norm_num [anchor]; linarith : 0 ≤ anchor - 4 * a) hp (hS.mono fun _ hn => hn.2)
  have hdk : D.step * D.parameter ≤ 7 := by
    apply donor_size D hp.le
    norm_num [anchor, benchmark] at hpf ⊢
    linarith
  let early : Bool := decide (a ≤ 307 / 6160)
  have hs : firstShellPeriod early D.step = D.step ∨
      (firstShellPeriod early D.step = 1 ∧ D.residue = 0) := by
    by_cases he : a ≤ 307 / 6160
    · exact Or.inr ⟨by simp [firstShellPeriod, early, he], hzero (by norm_num [anchor]; linarith)⟩
    · exact Or.inl (by simp [firstShellPeriod, early, he])
  have hbase : ∀ r ∈ firstShellRows early D.step D.parameter,
      r.Holds ![a + D.span, a, P (anchor - 4 * a)] := by
    unfold firstShellRows
    apply donor_rows D
    · by_cases he : a ≤ 307 / 6160
      · simp [early, he]
      · simpa [early, he] using har
    · norm_num [highStart] at hal
      by_cases he : a ≤ 307 / 6160 <;> norm_num [early, he] <;> linarith
    · norm_num [anchor]
    · norm_num [benchmark] at hpf ⊢; linarith
  obtain ⟨h, hmin, htop, hdiv, hgood, -⟩ := donor_bracket D hS ha hp.le hdk hs hbase
    (firstShell_left D.positive.1 D.positive.2 hdk)
  have hh : h ≤ firstShellCap early := by
    by_contra! hbad
    have hrange : ((firstShellCap early : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast hbad
    have hmul := mul_le_mul_of_nonneg_right hrange ha.le
    by_cases he : a ≤ 307 / 6160
    · norm_num [firstShellCap, early, he, highStart] at hmul hal
      linarith only [hmul, htop, hal]
    · norm_num [firstShellCap, early, he] at hmul
      linarith only [hmul, htop, he]
  exact hgood (firstShell_seam D.positive.1 D.positive.2 hdk hmin hh hdiv)

/-- The seventh-power floor excludes the second interval. -/
theorem two_band_mid_donor_second (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1 / 20 ≤ a) (har : a ≤ 1223 / 23100)
    (hpf : benchmark - (11 / 12) * a ≤ P (anchor - 4 * a)) : False := by
  have ha : 0 < a := by linarith
  have hp : 0 < P (anchor - 4 * a) := by norm_num [benchmark] at hpf; linarith
  obtain ⟨D, -⟩ := exists_donorGeometry_at_cutoff hP
    (by norm_num [anchor]; linarith : 0 ≤ anchor - 4 * a) hp (hS.mono fun _ hn => hn.2)
  have hdk : D.step * D.parameter ≤ 6 := by
    apply donor_size D hp.le
    norm_num [anchor, benchmark] at hpf ⊢
    linarith
  have hbase : ∀ r ∈ secondShellRows D.step D.parameter,
      r.Holds ![a + D.span, a, P (anchor - 4 * a)] := by
    unfold secondShellRows
    apply donor_rows D
    · simpa using har
    · simpa using hal
    · norm_num [anchor]
    · norm_num [benchmark] at hpf ⊢; linarith
  obtain ⟨h, hmin, htop, hdiv, hgood, -⟩ := donor_bracket D hS ha hp.le
    (hdk.trans (by decide)) (Or.inl rfl) hbase (secondShell_left D.positive.1 D.positive.2 hdk)
  have hh : h ≤ 20 := by
    by_contra! hbad
    have hrange : (21 : ℝ) ≤ h := by exact_mod_cast hbad
    linarith only [mul_le_mul_of_nonneg_right hrange ha.le, htop, hal]
  exact hgood (secondShell_seam D.positive.1 D.positive.2 hdk hmin hh hdiv)

/-- The third interval retains precisely the two brackets used by the reflection trees. -/
theorem two_band_mid_donor_third (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5)
    (hpf : benchmark - 7 * a / 8 ≤ P (anchor - 4 * a)) :
    let p := P (anchor - 4 * a)
    ∃ (D : DonorGeometry U S a (anchor - 4 * a) p) (h : ℕ),
      D.parameter = 1 ∧ ((D.step = 1 ∧ h = 16) ∨ (D.step = 3 ∧ h = 15)) ∧
      (h : ℝ) * a + ((h : ℝ) - 2) * D.span + 2 * D.step * p ≤ 1 ∧
      1 ≤ ((h : ℝ) + D.step) * a + 2 * D.span - 2 * D.step * p := by
  have ha : 0 < a := by linarith
  have hp : 0 < P (anchor - 4 * a) := by norm_num [benchmark, anchor] at hpf har ⊢; linarith
  obtain ⟨D, -⟩ := exists_donorGeometry_at_cutoff hP (by linarith : 0 ≤ anchor - 4 * a)
    hp (hS.mono fun _ hn => hn.2)
  have hdk : D.step * D.parameter ≤ 4 := by
    apply donor_size D hp.le
    norm_num [anchor, benchmark] at hpf ⊢
    linarith
  have hbase : ∀ r ∈ thirdShellRows D.step D.parameter,
      r.Holds ![a + D.span, a, P (anchor - 4 * a)] := by
    unfold thirdShellRows
    apply donor_rows D
    · norm_num [anchor] at har ⊢; linarith
    · simpa using hal
    · norm_num [anchor]
    · norm_num [benchmark] at hpf ⊢; linarith
  obtain ⟨h, hmin, htop, hdiv, hgood, hbefore, hafter⟩ := donor_bracket D hS ha hp.le
    (hdk.trans (by decide)) (Or.inl rfl) hbase (thirdShell_left D.positive.1 D.positive.2 hdk)
  have hh : h ≤ 18 := by
    by_contra! hbad
    have hrange : (19 : ℝ) ≤ h := by exact_mod_cast hbad
    linarith only [mul_le_mul_of_nonneg_right hrange ha.le, htop, hal]
  have hcase := (thirdShell_seam D.positive.1 D.positive.2 hdk hmin hh hdiv).resolve_right hgood
  simp only [thirdSeam, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hcase
  have hk : D.parameter = 1 := hcase.elim (fun h => h.2.1) (fun h => h.2.1)
  refine ⟨D, h, hk, hcase.imp (fun h => ⟨h.1, h.2.2⟩) (fun h => ⟨h.1, h.2.2⟩), ?_, ?_⟩
  · norm_num [hk] at hbefore ⊢
    linarith only [hbefore]
  · norm_num [hk] at hafter ⊢
    linarith only [hafter]

/-- The shifted lower bound excludes the last scale interval. -/
theorem two_band_mid_donor_trim (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1223 / 20020 ≤ a) (har : a ≤ exteriorStart)
    (hpf : benchmark - (anchor - 1 / 4) + 3 * a / 44 ≤ P (1 / 2 - anchor - 3 * a / 2)) :
    False := by
  have ha : 0 < a := by linarith
  let t := 1 / 2 - anchor - 3 * a / 2
  have hp : 0 < P t := by norm_num [t, benchmark, anchor] at hpf ⊢; linarith
  obtain ⟨D, -⟩ := exists_donorGeometry_at_cutoff hP
    (by norm_num [t, anchor, exteriorStart] at har ⊢; linarith : 0 ≤ t)
    hp (hS.mono fun _ hn => hn.2)
  have hdk : D.step * D.parameter ≤ 5 := by
    apply donor_size D hp.le
    norm_num [t, anchor, benchmark] at hpf ⊢
    linarith
  have hbase : ∀ r ∈ trimBase D.step D.parameter, r.Holds ![a + D.span, a, P t] := by
    unfold trimBase
    apply donor_rows D
    · simpa [exteriorStart] using har
    · simpa using hal
    · norm_num [t, anchor]; linarith
    · norm_num [t, anchor, benchmark] at hpf ⊢; linarith
  obtain ⟨h, hmin, htop, hdiv, hgood, -⟩ := donor_bracket D hS ha hp.le
    (hdk.trans (by decide)) (Or.inl rfl) hbase (trim_first D.positive.1 D.positive.2 hdk)
  have hh : h ≤ 16 := by
    by_contra! hbad
    have hrange : (17 : ℝ) ≤ h := by exact_mod_cast hbad
    linarith only [mul_le_mul_of_nonneg_right hrange ha.le, htop, hal]
  exact hgood (trim_seam D.positive.1 D.positive.2 hdk hmin hh hdiv)

end Erdos361.Reciprocal
