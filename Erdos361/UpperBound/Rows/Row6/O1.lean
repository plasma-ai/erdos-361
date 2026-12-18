module

public import Erdos361.Certificates.Row6O1.Sound
public import Erdos361.UpperBound.Rows.Row6.Mid
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row 6 on O1 = `[783/10000, 4/49]`

Split on saturated triples of index `4`. With a saturated triple, the twenty D4 cells (the
tiling `o1d4` of `Row6Mid`) cover the range. Without one, the cases of the certificate
`Row6O1` cover it; their profile rows hold by the lemmas `o1_site` to `o1_g31`. -/

@[expose] public section

namespace Erdos361.Row6

open Shared Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **O1 with a saturated triple.** Under excess at `37/84`, on multiples of `4620`, a least
scale in `[783/10000, 4/49]` has no saturated triple of index `4`. -/
theorem o1_noSat (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49) :
    NoSat P a 4 := by
  by_contra h4
  refine tiling_false hP hclass hexcess (by linarith) Row6Mid.tiling_o1d4_ok
    (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
    (fun _ h => nomatch h) ?_
  rintro _ ⟨⟩
  exact h4

/-! ## The profile rows of the cases without a saturated triple -/

section Rows

open Certificates.Row6O1

/-- The value of a window term list. -/
theorem o1_win (P : ℝ → ℝ) (a : ℝ) (t : Pt) (m : ℕ) (c : SQ) :
    termsReal P a (win t m c) = c.val * windowMass P (m * a) (t.real a) := by
  simp [win, termsReal, windowMass, SQ.val_negate]
  ring

/-- A site row: `P v - P u ≤ (v - u)₊`. -/
theorem o1_site (hP : StandingProfile U S P a) (prm : ℕ × ℕ × ℕ) (u v : Pt) :
    (Row.site u v).Holds P a prm := by
  simp [Row.Holds, Row.terms, Row.cost, termsReal, costReal, partReal, SQ.val_ofNat]
  rw [max_comm]
  linarith [profile_sub_le_max hP.toIsProfile (u.real a) (v.real a)]

/-- A zero row: `P u ≤ (u - a)₊`, since `P` vanishes up to `a`. -/
theorem o1_zero (hP : StandingProfile U S P a) (prm : ℕ × ℕ × ℕ) (u : Pt) :
    (Row.zero u).Holds P a prm := by
  simp [Row.Holds, Row.terms, Row.cost, termsReal, costReal, partReal, SQ.val_ofNat]
  have h0 := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  rcases le_or_gt (u.real a) a with h | h
  · exact Or.inr (h0 _ h).le
  · have := profile_sub_le hP.toIsProfile h.le
    rw [h0 a le_rfl] at this
    exact Or.inl (by linarith)

/-- A sign row: `P u ≥ 0`. -/
theorem o1_pos (hP : StandingProfile U S P a) (prm : ℕ × ℕ × ℕ) (u : Pt) :
    (Row.pos u).Holds P a prm := by
  simp [Row.Holds, Row.terms, Row.cost, termsReal, costReal, SQ.val_ofNat]
  exact profile_nonneg hP.toIsProfile _

/-- A translate row: translating `(u, v]` by `m x_n` keeps its members. -/
theorem o1_translate (hP : StandingProfile U S P a) (ha : 0 < a) (prm : ℕ × ℕ × ℕ) {m : ℕ}
    {u v : Pt} (hg : ∀ g ∈ (Row.translate m u v).gates, 0 ≤ g.real a) :
    (Row.translate m u v).Holds P a prm := by
  simp [Row.gates] at hg
  simp [Row.Holds, Row.terms, Row.cost, termsReal, costReal, SQ.val_ofNat]
  have := growthLimit hP.toIsProfile (leastPositive_actualPeriod hP ha) le_rfl m hg.1
    (by linarith [hg.2])
  simp only [Nat.cast_one, one_mul] at this
  linarith

/-- A sum row: the `h`-fold sums of `(u, v]`, shifted by `m x_n`, are members. -/
theorem o1_sumgrowth (hP : StandingProfile U S P a) (ha : 0 < a) {kd : Kind} (prm : ℕ × ℕ × ℕ) {h m : ℕ}
    {u v : Pt} (hst : (Row.sumgrowth h m u v).static kd = true)
    (hg : ∀ g ∈ (Row.sumgrowth h m u v).gates, 0 ≤ g.real a) :
    (Row.sumgrowth h m u v).Holds P a prm := by
  simp [Row.static] at hst
  simp [Row.gates] at hg
  simp [Row.Holds, Row.terms, Row.cost, termsReal, costReal, SQ.val_ofNat, SQ.val_negate]
  have := growthLimit hP.toIsProfile (leastPositive_actualPeriod hP ha) hst m hg.1
    (by linarith [hg.2])
  linarith

/-- A reflect row: `(u, v]` translated by `m x_n` and reflected in `n`. -/
theorem o1_reflect (hP : StandingProfile U S P a) (ha : 0 < a) (prm : ℕ × ℕ × ℕ) {m : ℕ}
    {u v : Pt} (hg : ∀ g ∈ (Row.reflect m u v).gates, 0 ≤ g.real a) :
    (Row.reflect m u v).Holds P a prm := by
  simp [Row.gates] at hg
  simp [Row.Holds, Row.terms, Row.cost, termsReal, costReal]
  have := reflectRow hP.toIsProfile hP.omits (leastPositive_actualPeriod hP ha) le_rfl m
    (bot := u.real a) (top := v.real a) (b := 1 - m * a - v.real a)
    (t := 1 - m * a - u.real a) hg.1 (by linarith [hg.2.1]) (by linarith [hg.2.2])
    (by linarith [hg.2.1])
  simp only [Nat.cast_one, one_mul] at this
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at this
  linarith

/-- A reflected sum row: the `h`-fold sums of `(u, v]`, shifted by `m x_n`, reflected in `n`. -/
theorem o1_sumreflect (hP : StandingProfile U S P a) (ha : 0 < a) {kd : Kind} (prm : ℕ × ℕ × ℕ) {h m : ℕ}
    {u v : Pt} (hst : (Row.sumreflect h m u v).static kd = true)
    (hg : ∀ g ∈ (Row.sumreflect h m u v).gates, 0 ≤ g.real a) :
    (Row.sumreflect h m u v).Holds P a prm := by
  simp [Row.static] at hst
  simp [Row.gates] at hg
  simp [Row.Holds, Row.terms, Row.cost, termsReal, costReal, SQ.val_ofNat, SQ.val_negate]
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast hst
  have := reflectRow hP.toIsProfile hP.omits (leastPositive_actualPeriod hP ha) hst m
    (bot := u.real a) (top := v.real a) (b := 1 - (h * v.real a + m * a))
    (t := 1 - (h * u.real a + m * a)) hg.1 (by linarith [hg.2.1]) (by linarith [hg.2.2])
    (by nlinarith [hg.2.1])
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at this
  linarith

/-- A window row: the window mass at the period `a` is monotone. -/
theorem o1_wmon (hP : StandingProfile U S P a) (ha : 0 < a) (prm : ℕ × ℕ × ℕ) {t u : Pt}
    (hg : ∀ g ∈ (Row.wmon t u).gates, 0 ≤ g.real a) :
    (Row.wmon t u).Holds P a prm := by
  simp [Row.gates] at hg
  simp only [Row.Holds, Row.terms, Row.cost, termsReal_append, o1_win]
  obtain ⟨hmono, -, -⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP ha)
  have := hmono (show t.real a ≤ u.real a by linarith)
  simp [costReal, SQ.val_ofNat]
  linarith

/-- **The trimmed pair cap.** The pair cap at an actual period `Y`, trimmed to the budget `(1 + Y)/2` at unit cost per
unit of length. -/
theorem pairTrimAt {Y : ℝ} (hY : 0 ≤ Y) (hcap : WindowPairCap P Y)
    (hLip : ∀ t t' : ℝ, t ≤ t' → windowMass P Y t' - windowMass P Y t ≤ t' - t) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 + max 0 (u + v - (1 + Y) / 2) := by
  rcases le_or_gt (u + v) ((1 + Y) / 2) with h | h
  · rw [max_eq_left (by linarith)]
    linarith [hcap u v hu hv (by linarith)]
  · set τ := u + v - (1 + Y) / 2 with hτ
    have hmin0 : 0 ≤ min u τ := le_min hu (by linarith)
    have h₁ := hLip (u - min u τ) u (by linarith)
    have h₂ := hLip (v - (τ - min u τ)) v (by linarith [min_le_left u τ, min_le_right u τ])
    have h₃ := hcap (u - min u τ) (v - (τ - min u τ)) (by linarith [min_le_left u τ])
      (by rcases min_choice u τ with hm | hm <;> rw [hm] <;> linarith) (by linarith)
    rw [max_eq_right (by linarith)]
    linarith

/-- A pair row: the pair cap at the period `m a < 1`, trimmed to its budget. -/
theorem o1_pair (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha₁ : 1 / 25 ≤ a) (ha₂ : a ≤ 4 / 49)
    {kd : Kind} (prm : ℕ × ℕ × ℕ) {m : ℕ} {t u : Pt} (hst : (Row.pair m t u).static kd = true)
    (hg : ∀ g ∈ (Row.pair m t u).gates, 0 ≤ g.real a) :
    (Row.pair m t u).Holds P a prm := by
  simp [Row.static] at hst
  simp [Row.gates] at hg
  simp only [Row.Holds, Row.terms, Row.cost, termsReal_append, o1_win]
  have hm : (m : ℝ) ≤ 12 := by exact_mod_cast hst.2
  have hy := Cert8A.actualPeriod_mul hP (by linarith) hst.1
  obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P _ _ hP.toIsProfile hy
  have := pairTrimAt (by positivity) (windowPairCap hP hclass hexcess ha₁ hy (by nlinarith)) hLip _ _ hg.1 hg.2
  simp [costReal, partReal]
  rw [max_comm]
  simp only [div_eq_inv_mul] at this
  linarith

/-- A `T4` row: without a saturated triple of index `4`, three windows with tops at least `a`
carry at most `a`, plus the excess of their total over `σ₄ = 3 · 37/84 - 4a`. -/
theorem o1_T4 (hP : StandingProfile U S P a) (ha₁ : 1 / 25 ≤ a) (ha₂ : a ≤ 4 / 49)
    (h4 : NoSat P a 4) (prm : ℕ × ℕ × ℕ) {t u v : Pt}
    (hg : ∀ g ∈ (Row.T4 t u v).gates, 0 ≤ g.real a) :
    (Row.T4 t u v).Holds P a prm := by
  simp [Row.gates] at hg
  obtain ⟨ht, hu, hv⟩ := hg
  simp only [Row.Holds, Row.terms, Row.cost, termsReal_append, o1_win]
  simp [costReal, partReal, SQ.val_ofNat, SQ.val_mul]
  obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P _ _ hP.toIsProfile
    (leastPositive_actualPeriod hP (by linarith))
  set x := t.real a
  set y := u.real a
  set z := v.real a
  have hσ : 7 * a ≤ 3 * (37 / 84) := by linarith
  rcases le_or_gt (x + y + z) (3 * (37 / 84) - 4 * a) with h | h
  · have := h4 x y z (by linarith) (by linarith) (by linarith) (by linarith)
    rw [max_eq_right (by linarith)]
    linarith
  · -- Move each top toward `a` by the share `λ` of the excess.
    set τ := x + y + z - (3 * (37 / 84) - 4 * a) with hτ
    set μ := τ / (x + y + z - 3 * a) with hμ
    have hD : 0 < x + y + z - 3 * a := by linarith
    have hμ₀ : 0 ≤ μ := div_nonneg (by linarith) hD.le
    have hμ₁ : μ ≤ 1 := (div_le_one hD).mpr (by linarith)
    have hμτ : μ * (x + y + z - 3 * a) = τ := div_mul_cancel₀ _ hD.ne'
    have h₁ := hLip (x - μ * (x - a)) x (by nlinarith)
    have h₂ := hLip (y - μ * (y - a)) y (by nlinarith)
    have h₃ := hLip (z - μ * (z - a)) z (by nlinarith)
    have h₄ := h4 (x - μ * (x - a)) (y - μ * (y - a)) (z - μ * (z - a)) (by nlinarith)
      (by nlinarith) (by nlinarith) (by nlinarith)
    rw [max_eq_left (by linarith)]
    nlinarith

/-- A G31 row: the repeated-slot triple at the period `m a`, with the minimum
`min(m a, t - a)` bounded by `m a`. -/
theorem o1_g31 (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 1 / 25 ≤ a) {kd : Kind} (prm : ℕ × ℕ × ℕ) {m j : ℕ} {t v : Pt}
    (hst : (Row.g31 m j t v).static kd = true)
    (hg : ∀ g ∈ (Row.g31 m j t v).gates, 0 ≤ g.real a) :
    (Row.g31 m j t v).Holds P a prm := by
  have ha0 : 0 < a := by linarith
  have h420 : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun n h => (by norm_num : 420 ∣ 4620).trans h
  simp [Row.static] at hst
  obtain ⟨⟨hm, -⟩, hj⟩ := hst
  have h3 : ((3 - j : ℕ) : ℝ) = 3 - j := by rcases hj with rfl | rfl <;> norm_num
  simp only [Row.gates, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
  have hg₁ := hg _ (Or.inl (Or.inl rfl))
  have hg₂ := hg _ (Or.inl (Or.inr (Or.inl rfl)))
  have hg₃ := hg _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hg₄ := hg _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  simp [SQ.val_ofNat, h3] at hg₁ hg₂ hg₃ hg₄
  have hj2 : j = 2 → 2 * v.real a ≤ 1 + m * a := by
    rintro rfl
    have := hg _ (Or.inr (by simp only [↓reduceIte]; exact List.mem_singleton_self _))
    simp [SQ.val_ofNat] at this
    linarith
  simp only [Row.Holds, Row.terms, Row.cost, termsReal_append, o1_win]
  simp [costReal, partReal, SQ.val_ofNat, SQ.val_sub, h3]
  have hL := repeatedSlotTriple U S P a _ _ (t.real a) (v.real a) j hP h420
    (Cert8A.actualPeriod_mul hP ha0 hm) hj (by linarith) (by linarith) hg₃ (by linarith) hj2
  have hmin : (j : ℝ) * min ((m : ℝ) * a) (t.real a - a) ≤ j * (m * a) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  have key (X X' : ℝ) (h : X ≤ X') :
      max 0 (X / (j + 1)) / 8 ≤ max ((j + 1 : ℝ)⁻¹ * 8⁻¹ * X') 0 := by
    have h1 : X / (j + 1) / 8 ≤ (j + 1 : ℝ)⁻¹ * 8⁻¹ * X' := by
      rw [show (j + 1 : ℝ)⁻¹ * 8⁻¹ * X' = X' / (j + 1) / 8 by ring]
      gcongr
    rw [max_comm _ (0 : ℝ), ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 8), zero_div]
    exact max_le_max le_rfl h1
  refine le_trans (le_of_eq (by ring)) (hL.trans (add_le_add le_rfl (key _ _ ?_)))
  linarith

end Rows

end Erdos361.Row6
