module

public import Erdos361.UpperBound.Outer.Bands.ProjectionCounts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Scalar bounds for physical rows

Keep the large-index slack proportional to the spacing in each row. Only the
terminal row pays the lattice rounding loss, so the total error is uniform
even when the number of rows tends to infinity. -/

@[expose] public section

namespace Erdos361

/-- The rank bound gives a density of at most (1/h+1/d). -/
theorem rankRatio_le_recip_add {h j d : ℕ} (hh : 0 < h) (hd : 0 < d)
    (hj : 1 ≤ j) (hrank : h * (j - 1) + 2 ≤ d) :
    (j : ℝ) / d ≤ 1 / (h : ℝ) + 1 / (d : ℝ) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (h : ℝ) * ((j : ℝ) - 1) ≤ d := by
    have hnat : h * (j - 1) ≤ d := by omega
    have hcast : (h : ℝ) * ((j - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hnat
    rwa [Nat.cast_sub hj, Nat.cast_one] at hcast
  rw [← sub_le_iff_le_add, ← sub_div, div_le_div_iff₀ hd' hh']
  linarith

/-- At an occupied row on the mesh at the join the numerical arity is at least the band index. -/
theorem bandIndex_le_sampleArity {k n x E i : ℕ} (hk : 0 < k) (hn : 0 < n) (hx : 0 < x)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hi : i < E / x) :
    k ≤ scalarArity ((x : ℝ) / n) (bandJoin k - i * ((x : ℝ) / n)) := by
  let a := (x : ℝ) / n
  let t := bandJoin k - i * a
  have ha : 0 < a := by dsimp [a]; positivity
  have ht : 0 < t := by
    have hM := (show i < ⌊bandJoin k / a⌋₊ from hi.trans_le (div_le_bandJoin_floor hn hx hE))
    have hfloor : (⌊bandJoin k / a⌋₊ : ℝ) ≤ bandJoin k / a := Nat.floor_le (by
      unfold bandJoin bandBaseline
      positivity)
    have hi' : (i : ℝ) < ⌊bandJoin k / a⌋₊ := by exact_mod_cast hM
    exact sub_pos.mpr ((lt_div_iff₀ ha).mp (hi'.trans_le hfloor))
  have htk : t ≤ 1 / (k : ℝ) :=
    (sub_le_self _ (by positivity)).trans (bandJoin_mem hk).2
  have hrec : (k : ℝ) ≤ 1 / t := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ ht]
    have h := (le_div_iff₀ hk').mp htk
    simpa only [mul_comm] using h
  exact (Nat.le_floor hrec).trans (floor_recip_le_scalarArity ha ht)

/-- Normalize the full-row quotient count, optionally with the half-density condition. -/
theorem bandRowMass_le_rank {S : AddSubmonoid ℕ} {n x E i d J : ℕ} (hn : 0 < n)
    (hx : 0 < x) (hd : 0 < d) (hdx : d ∣ x)
    (hJ : (projectedBandRow S x (E - i * x) d).card ≤ J) :
    bandRowMass S n x E i ≤ ((x : ℝ) / n) * ((J : ℝ) / d) := by
  by_cases hi : i < E / x
  swap
  · rw [bandRowMass, ite_eq_right hi]
    positivity
  rw [bandRowMass, ite_eq_left hi]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := (row_card_mul_le_projectedBandRow (S := S) (Y := E - i * x) hx hd hdx).trans
    (Nat.mul_le_mul_right x hJ)
  have h' : ((rowResidues S x (E - i * x)).card : ℝ) * d ≤ (J : ℝ) * x := by exact_mod_cast h
  exact (div_le_iff₀ hn').2 (by calc
    _ ≤ (J : ℝ) * x / d := (le_div_iff₀ hd').2 h'
    _ = _ := by field_simp)

/-- Normalize the sparse full-row count at a small missing index. -/
theorem bandRowMass_le_halfRank {S : AddSubmonoid ℕ} {n x E E₀ i d J : ℕ} (hn : 0 < n)
    (hx : 0 < x) (hd : 0 < d) (hdx : d ∣ x) (hdn : ¬ d ∣ n) (hdJ : d < J)
    (hE : E ≤ E₀) (hsparse : SparsePhases S n x E₀ J) :
    bandRowMass S n x E i ≤ ((x : ℝ) / n) *
      (((projectedBandRow S x (E - i * x) d).card : ℝ) / d) / 2 := by
  by_cases hi : i < E / x
  swap
  · rw [bandRowMass, ite_eq_right hi]
    positivity
  rw [bandRowMass, ite_eq_left hi]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := two_mul_row_card_mul_le_projectedBandRow hx hd hdx hdn hdJ hsparse
    ((Nat.sub_le E (i * x)).trans hE)
  have h' : 2 * ((rowResidues S x (E - i * x)).card : ℝ) * d ≤
      ((projectedBandRow S x (E - i * x) d).card : ℝ) * x := by exact_mod_cast h
  rw [div_le_iff₀ hn']
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 * d by positivity)
  calc _ ≤ ((projectedBandRow S x (E - i * x) d).card : ℝ) * x := by linarith
       _ = _ := by field_simp

/-- Subtracting an allowed error from a nonnegative mass preserves every nonnegative
upper cap that held up to that error. -/
private theorem max_sub_error_le {mass err cap : ℝ} (hcap : 0 ≤ cap)
    (h : mass ≤ cap + err) : max 0 (mass - err) ≤ cap :=
  max_le hcap (by linarith)

/-- Physical masses with one uniform density correction and one terminal rounding correction. -/
noncomputable def correctedBandRowMass (S : AddSubmonoid ℕ) (k n x E D i : ℕ) : ℝ :=
  let a := (x : ℝ) / n
  let M := ⌊bandJoin k / a⌋₊
  max 0 (bandRowMass S n x E i - (a / D + if i = M - 1 then (D : ℝ) / n else 0))

/-- Bounded indices pay at most (D/n) in the terminal strip; larger indices use
the reciprocal density cap up to (a/D). The top rank contributes its own
density and strip caps. Missing indices below `J` use the half condition, and every
budgeted pure row has a missing index whose rank bound carries the saving `ν h d`. -/
theorem scalarRowModel_of_physicalRanks {S : AddSubmonoid ℕ} {k n x E E₀ D J : ℕ}
    {P L : ℕ → ℝ} {cap strip : ℝ} (ν : ℕ → ℕ → ℕ)
    (hk : 0 < k) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hD : 1 ≤ D)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hE₀ : E ≤ E₀)
    (hsparse : SparsePhases S n x E₀ J)
    (hsupply : ∀ Y h : ℕ, k ≤ h → h * Y < n + x → ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ 0 < d ∧
      let j := (projectedBandRow S x Y d).card
      1 ≤ j ∧ h * (j - 1) + 2 + ν h d ≤ d)
    (hP : ∀ h, 0 ≤ P h) (hL : ∀ h, 0 ≤ L h ∧ 1 / (h : ℝ) ≤ L h)
    (hsmall : ∀ h d j : ℕ, k ≤ h → 0 < d → ¬ d ∣ n → d < J → 1 ≤ j →
      h * (j - 1) + 2 + ν h d ≤ d → (j : ℝ) / d ≤ P h)
    (hlarge : ∀ h d j : ℕ, k ≤ h → 0 < d → ¬ d ∣ n → J ≤ d → 1 ≤ j →
      h * (j - 1) + 2 + ν h d ≤ d → (j : ℝ) / d ≤ L h)
    (hcap : 0 ≤ cap) (hstrip : 0 ≤ strip)
    (hdensity : ∀ i, bandRowMass S n x E i ≤ ((x : ℝ) / n) * cap + ((x : ℝ) / n) / D)
    (hterminal : let a := (x : ℝ) / n; let M := ⌊bandJoin k / a⌋₊
      bandRowMass S n x E (M-1) ≤ (bandJoin k - M*a) * strip + (D : ℝ) / n) :
    ScalarRowModel k ((x : ℝ) / n) P L cap strip (correctedBandRowMass S k n x E D) := by
  let a := (x : ℝ) / n
  let M := ⌊bandJoin k / a⌋₊
  let w := bandJoin k - M * a
  let h (i : ℕ) := scalarArity a (bandJoin k - i * a)
  let X (i : ℕ) := bandRowMass S n x E i
  have ha : 0 < a := by dsimp [a]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hw : 0 ≤ w := sub_nonneg.mpr ((le_div_iff₀ ha).mp (Nat.floor_le (by
    unfold bandJoin bandBaseline
    positivity)))
  have hrank (i : ℕ) (hi : i < E / x) :
      ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ 0 < d ∧
        let j := (projectedBandRow S x (E - i * x) d).card
        1 ≤ j ∧ h i * (j - 1) + 2 + ν (h i) d ≤ d :=
    hsupply _ _ (bandIndex_le_sampleArity hk hn hx hE hi)
      (scalarArity_mul_physicalHeight_lt hn hx hE hi)
  have hown (i : ℕ) : X i ≤ a * max (P (h i) / 2) (L (h i)) := by
    by_cases hi : i < E / x
    swap
    · simp only [X, bandRowMass, ite_eq_right hi]
      exact mul_nonneg ha.le ((hL _).1.trans (le_max_right _ _))
    obtain ⟨d, hdx, hdn, hd, hj, hr⟩ := hrank i hi
    have hh := bandIndex_le_sampleArity hk hn hx hE hi
    rcases lt_or_ge d J with hs | hs
    · calc X i ≤ a * (((projectedBandRow S x (E - i*x) d).card : ℝ) / d) / 2 :=
            bandRowMass_le_halfRank hn hx hd hdx hdn hs hE₀ hsparse
         _ ≤ a * max (P (h i) / 2) (L (h i)) := by
            rw [mul_div_assoc]
            gcongr
            exact (div_le_div_of_nonneg_right (hsmall _ _ _ hh hd hdn hs hj hr) (by norm_num)).trans
              (le_max_left _ _)
    · exact (bandRowMass_le_rank hn hx hd hdx le_rfl).trans
        (mul_le_mul_of_nonneg_left
          ((hlarge _ _ _ hh hd hdn hs hj hr).trans (le_max_right _ _)) ha.le)
  change (∀ i < M-1, correctedBandRowMass S k n x E D i ≤
      a * scalarDensity P L cap (h i)) ∧
    (0 < M → correctedBandRowMass S k n x E D (M-1) ≤ scalarLast P L cap strip a w (h (M-1)))
  constructor
  · intro i hi
    unfold correctedBandRowMass
    change max 0 (X i - (a / D + if i = M-1 then (D : ℝ) / n else 0)) ≤ _
    rw [ite_eq_right hi.ne, add_zero, scalarDensity, mul_min_of_nonneg _ _ ha.le]
    exact le_min
      (max_sub_error_le (mul_nonneg ha.le ((hL _).1.trans (le_max_right _ _)))
        ((hown i).trans (le_add_of_nonneg_right (by positivity))))
      (max_sub_error_le (mul_nonneg ha.le hcap) (hdensity i))
  · intro _
    let i := M - 1
    let err := a / D + (D : ℝ) / n
    have herr : 0 ≤ err := by dsimp [err]; positivity
    unfold correctedBandRowMass
    change max 0 (X i - (a / D + if i = M-1 then (D : ℝ) / n else 0)) ≤ _
    rw [ite_eq_left (show i = M-1 from rfl)]
    change max 0 (X i - err) ≤ scalarLast P L cap strip a w (h i)
    unfold scalarLast
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · have hsite : X i ≤ w + 1/(n : ℝ) := bandRowMass_last_le_site hn hx hxS hmin hE
      have hround : (1 : ℝ)/n ≤ (D : ℝ)/n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hD) hn'.le
      exact max_sub_error_le hw (hsite.trans (by dsimp [err]; linarith [show 0 ≤ a / (D : ℝ) by positivity]))
    · by_cases hi : i < E / x
      swap
      · simp only [X, bandRowMass, ite_eq_right hi, zero_sub, max_eq_left (neg_nonpos.mpr herr)]
        exact (mul_nonneg hw (hL _).1).trans ((le_max_left _ _).trans (le_max_right _ _))
      obtain ⟨d, hdx, hdn, hd, hj, hr⟩ := hrank i hi
      let j := (projectedBandRow S x (E - i * x) d).card
      change 1 ≤ j at hj
      change h i * (j - 1) + 2 + ν (h i) d ≤ d at hr
      have hh := bandIndex_le_sampleArity hk hn hx hE hi
      change k ≤ h i at hh
      have hjd : j ≤ d := by
        let : NeZero d := ⟨hd.ne'⟩
        exact (Finset.card_le_univ _).trans_eq (ZMod.card d)
      have hproj : X i ≤ w * ((j : ℝ) / d) + (j : ℝ) / n :=
        bandRowMass_last_le_projection hn hx hxS hmin hd hdx hE (J := j) le_rfl
      rcases lt_or_ge d D with hdD | hdD
      · have hround : (j : ℝ) / n ≤ err := by
          have hjD : (j : ℝ) ≤ D := by exact_mod_cast hjd.trans hdD.le
          exact (div_le_div_of_nonneg_right hjD hn'.le).trans (le_add_of_nonneg_left (by positivity))
        rcases lt_or_ge d J with hs | hs
        · have hp := hsmall _ _ _ hh hd hdn hs hj hr
          refine (le_min ?_ ?_).trans (le_max_left _ _)
          · apply max_sub_error_le (div_nonneg (mul_nonneg ha.le (hP _)) (by norm_num))
            have hmass : X i ≤ a * ((j : ℝ) / d) / 2 :=
              bandRowMass_le_halfRank (i := i) hn hx hd hdx hdn hs hE₀ hsparse
            have h' := mul_le_mul_of_nonneg_left hp ha.le
            linarith
          · exact max_sub_error_le (mul_nonneg hw (hP _))
              (hproj.trans (add_le_add (mul_le_mul_of_nonneg_left hp hw) hround))
        · have hp := hlarge _ _ _ hh hd hdn hs hj hr
          exact (max_sub_error_le (mul_nonneg hw (hL _).1)
            (hproj.trans (add_le_add (mul_le_mul_of_nonneg_left hp hw) hround))).trans
              ((le_max_left _ _).trans (le_max_right _ _))
      · have htail := rankRatio_le_recip_add (hk.trans_le hh) hd hj (by omega)
        have hrec : (1 : ℝ) / d ≤ 1 / D := one_div_le_one_div_of_le hD' (by exact_mod_cast hdD)
        have hmass := bandRowMass_le_rank (i := i) hn hx hd hdx (J := j) le_rfl
        refine (max_sub_error_le (show 0 ≤ a / (h i : ℝ) by positivity) ?_).trans
          ((le_max_right _ _).trans (le_max_right _ _))
        have hbound : X i ≤ a / (h i : ℝ) + a / D := by
          rw [div_eq_mul_one_div a (h i : ℝ), div_eq_mul_one_div a (D : ℝ), ← mul_add]
          exact hmass.trans (mul_le_mul_of_nonneg_left
            (htail.trans (add_le_add_right hrec (1 / (h i : ℝ)))) ha.le)
        exact hbound.trans (by dsimp [err]; linarith [show 0 ≤ (D : ℝ) / n by positivity])
    · have hterm : X i ≤ w * strip + (D : ℝ) / n := hterminal
      exact max_sub_error_le (mul_nonneg hw hstrip)
        (hterm.trans (by dsimp [err]; linarith [show 0 ≤ a / (D : ℝ) by positivity]))
    · have hcap' : X i ≤ a*cap + a/D := hdensity i
      exact max_sub_error_le (mul_nonneg ha.le hcap)
        (hcap'.trans (by dsimp [err]; linarith [show 0 ≤ (D : ℝ) / n by positivity]))

/-- The physical model with the half condition below `2k - 2` and the plain Kneser ranks. -/
theorem scalarRowModel_of_physical {S : AddSubmonoid ℕ} {k n x E E₀ D : ℕ}
    {P L : ℕ → ℝ} {cap strip : ℝ}
    (hk : 0 < k) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S) (hD : 1 ≤ D)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hE₀ : E ≤ E₀)
    (hsparse : SparsePhases S n x E₀ (2 * k - 2))
    (hP : ∀ h, 0 ≤ P h) (hL : ∀ h, 0 ≤ L h ∧ 1 / (h : ℝ) ≤ L h)
    (hsmall : ∀ h d j : ℕ, k ≤ h → 0 < d → ¬ d ∣ n → d < 2*k-2 → 1 ≤ j →
      h * (j - 1) + 2 ≤ d → (j : ℝ) / d ≤ P h)
    (hlarge : ∀ h d j : ℕ, k ≤ h → 0 < d → ¬ d ∣ n → 2*k-2 ≤ d → 1 ≤ j →
      h * (j - 1) + 2 ≤ d → (j : ℝ) / d ≤ L h)
    (hcap : 0 ≤ cap) (hstrip : 0 ≤ strip)
    (hdensity : ∀ i, bandRowMass S n x E i ≤ ((x : ℝ) / n) * cap + ((x : ℝ) / n) / D)
    (hterminal : let a := (x : ℝ) / n; let M := ⌊bandJoin k / a⌋₊
      bandRowMass S n x E (M-1) ≤ (bandJoin k - M*a) * strip + (D : ℝ) / n) :
    ScalarRowModel k ((x : ℝ) / n) P L cap strip (correctedBandRowMass S k n x E D) :=
  scalarRowModel_of_physicalRanks (fun _ _ => 0) hk hn hx hxS hmin hD hE hE₀ hsparse
    (fun _ _ hh hY => exists_pureRowRank hmiss hxS hx (hk.trans_le hh) hY) hP hL
    hsmall hlarge hcap hstrip hdensity hterminal

end Erdos361
