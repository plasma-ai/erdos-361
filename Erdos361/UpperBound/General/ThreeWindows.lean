module

public import Erdos361.UpperBound.General.LeastWindows
import Erdos361.UpperBound.General.ConsecutiveTriple
import Erdos361.UpperBound.General.OrderNine
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.RepeatedSlots
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Three windows

In the three-window range `3 a ≤ s ≤ 4 a`, `P(s) = z₀ + z₁ + z₂` with `z₂ = P(s - 2 a)`. The
pair cap bounds `Q = z₁ + z₂` by `a/2`, and the repeated-slot triple bounds `U₂ = 2 z₀ + z₂` by
`L̄ = a + (5 s - 1 - 10 a)₊/16`. If `U₁ = z₀ + 2 z₁ = a + δ > a`, the saturated triple
`(t₀, t₁, t₁)` gives an order `e ≥ 8` and nested supports `Γ₁ ⊆ Γ₀` with
`|Γ₀| + 2 |Γ₁| = e + 1`, and the last window packs into `Γ₁` with purity height `η = H₄ + e δ`.
`profile_le_of_threeWindowsLow` forces `e ≥ 16` by ranks, so `η > t₂`.
`profile_le_of_threeWindowsHigh` bounds the saturated case by the arms `c₁`, `c₂`, and the
unsaturated case by the five-slot word `(t₁, t₂, t₂, t₂, t₂)`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared
open OpenMathAgents (sumFinset)

/-- The cap `L̄ = a + (5 s - 1 - 10 a)₊/16` on `U₂ = 2 z₀ + z₂`. -/
noncomputable def threeWindowCap (s a : ℝ) : ℝ := a + max 0 (5 * s - 1 - 10 * a) / 16

/-- The saturated arm `c₁(e, a) = 3 a/4 + 3 (H₄ - a)/(4 e) + 3 χ/4`, with
`H₄ - a = 1 - 3 s + 3 a` and `χ = 4 s - 1 - 6 a`. -/
noncomputable def threeSatLeft (s a : ℝ) (e : ℕ) : ℝ :=
  3 * a / 4 + 3 * (1 - 3 * s + 3 * a) / (4 * e) + 3 * (4 * s - 1 - 6 * a) / 4

/-- The saturated arm `c₂(e, a) = 3 a/4 + (3 s - 7 a)/(4 e)`. -/
noncomputable def threeSatRight (s a : ℝ) (e : ℕ) : ℝ := 3 * a / 4 + (3 * s - 7 * a) / (4 * e)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A window above `α a` inside a support of rank `k` at order `e` forces `α e < k`. -/
theorem lt_card_of_window {α z : ℝ} {k e : ℕ} (ha : 0 < a) (he : (0 : ℝ) < e)
    (hz : α * a < z) (hk : z ≤ k * a / e) : α * e < k := by
  rw [le_div_iff₀ he] at hk
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right hz he, mul_le_mul_of_nonneg_right h ha.le]

/-- An order whose target label is eventually nonzero does not divide 420. -/
theorem not_dvd_of_label {e : ℕ} {b : ZMod e} {D : ℕ} (hb0 : b ≠ 0)
    (hbn : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hD : ∀ᶠ n in U, D ∣ n) : ¬ e ∣ D := fun h => by
  obtain ⟨n, hn, hDn⟩ := (hbn.and hD).exists
  exact hb0 (hn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (h.trans hDn)))

/-- In the three-window range `3 a ≤ s ≤ 4 a`, with the pair cap, `4 s - 1 ≤ 7 a` and the triple
budget `3 s - 2 a ≤ 1 + a`, the least windows satisfy `P(s) = z₀ + z₁ + z₂`, `z₂ = P(s - 2 a)`,
`z₁ + z₂ ≤ a/2` and `2 z₀ + z₂ ≤ L̄`. -/
theorem threeWindows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (ha : 0 < a) {s : ℝ} (hs4 : s ≤ 4 * a) (h3a : 3 * a ≤ s)
    (hpair : 4 * s - 1 ≤ 7 * a) (hbudget : 3 * s - 2 * a ≤ 1 + a) :
    P s = leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 ∧
      leastWindow P s a 2 = P (s - 2 * a) ∧
      leastWindow P s a 1 + leastWindow P s a 2 ≤ a / 2 ∧
      2 * leastWindow P s a 0 + leastWindow P s a 2 ≤ threeWindowCap s a := by
  obtain ⟨-, hz₂, hsum⟩ := threeLeastWindows hP ha.le hs4
  refine ⟨hsum, ?_, leastWindow_pair hcap ha.le (by linarith) hpair, ?_⟩
  · rw [hz₂, leastWindowTop]
    norm_num
  · have hU₂ := repeatedSlotTriple U S P a (fun n => leastPositive (S n)) a (s - 2 * a) s 1 hP
      h420 (leastPositive_actualPeriod hP ha) (Or.inl rfl) (by linarith) (by linarith)
      (by linarith) (by push_cast; linarith) (fun h => absurd h (by norm_num))
    have hmin := min_le_right a (s - 2 * a - a)
    have hmax : max 0 (((1 - 2 * ((1 : ℕ) : ℝ)) * a + ((1 : ℕ) : ℝ) * min a (s - 2 * a - a) +
        ((1 : ℕ) : ℝ) * (s - 2 * a - (1 - ((1 : ℕ) : ℝ) * (s - 2 * a) -
          (3 - ((1 : ℕ) : ℝ)) * s + 2 * a))) / (((1 : ℕ) : ℝ) + 1)) ≤
        max 0 (5 * s - 1 - 10 * a) / 2 := by
      push_cast
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), max_mul_of_nonneg _ _ (by norm_num),
        zero_mul]
      exact max_le_max le_rfl (by linarith)
    simp only [leastWindow, leastWindowTop, threeWindowCap, Nat.cast_zero, Nat.cast_ofNat,
      zero_mul, sub_zero]
    push_cast at hU₂ hmax
    linarith

/-- In the three-window range with the triple budget, on eventual multiples of 420 and of `D`,
suppose `U₁ = z₀ + 2 z₁ = a + δ` with `δ > 0`. Then there are an order `e ≥ 8` with `e ∤ D`, a
nonzero target label `b` and supports `0 ∈ Γ₁ ⊆ Γ₀` with `b ∉ Γ₀ + Γ₁ + Γ₁` and
`|Γ₀| + 2 |Γ₁| = e + 1`, such that `z₀ ≤ |Γ₀| a/e`, `z₁ ≤ |Γ₁| a/e`, `e δ ≤ a`, and the last
window packs into `Γ₁` above the purity height `H₄ + e δ`:
`e z₂ ≤ s - 3 a + (|Γ₁| - 1)(4 s - 1 - 6 a - e δ)₊`. -/
theorem threeWindows_saturated (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {D : ℕ} (hD : ∀ᶠ n in U, D ∣ n) (ha : 0 < a) {s : ℝ} (hs4 : s ≤ 4 * a)
    (h3a : 3 * a ≤ s) (hbudget : 3 * s - 2 * a ≤ 1 + a)
    (hsat : a < leastWindow P s a 0 + 2 * leastWindow P s a 1) :
    ∃ (e : ℕ) (b : ZMod e) (Γ₀ Γ₁ : Finset (ZMod e)), 8 ≤ e ∧ ¬ e ∣ D ∧ b ≠ 0 ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧ (0 : ZMod e) ∈ Γ₁ ∧ Γ₁ ⊆ Γ₀ ∧
      b ∉ Γ₀ + Γ₁ + Γ₁ ∧ Γ₀.card + 2 * Γ₁.card = e + 1 ∧
      leastWindow P s a 0 ≤ Γ₀.card * a / e ∧ leastWindow P s a 1 ≤ Γ₁.card * a / e ∧
      e * (leastWindow P s a 0 + 2 * leastWindow P s a 1 - a) ≤ a ∧
      e * leastWindow P s a 2 ≤ s - 3 * a + ((Γ₁.card : ℝ) - 1) *
        max 0 (4 * s - 1 - 6 * a - e * (leastWindow P s a 0 + 2 * leastWindow P s a 1 - a)) := by
  classical
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  set t : Fin 3 → ℝ := ![s, s - a, s - a] with htdef
  have hsumt : ∑ i, t i = 3 * s - 2 * a := by
    simp only [htdef, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp [htdef] <;> linarith) (by rw [hsumt]; linarith)
  obtain ⟨-, hz₂, -⟩ := threeLeastWindows hP ha.le hs4
  set δ := leastWindow P s a 0 + 2 * leastWindow P s a 1 - a with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : ∑ i, windowMass P a (t i) = a + δ := by
    simp only [htdef, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, δ, leastWindow, leastWindowTop,
      Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, sub_zero]
    ring
  obtain ⟨e, b, A, θ, he, heδ, hθ, hev, ⟨hb0, he8⟩, ⟨h0, hcardA, hsumA, hnest⟩, ⟨-, hZA⟩, -,
    hpure⟩ := saturatedTriple U S P a y a δ t T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [hsumt] at hpure
  rw [sumFinset_three] at hsumA
  have hbn : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hev.mono fun n hn => hn.2.1
  have h12 : A 1 = A 2 := Finset.Subset.antisymm (hnest 1 2 (by simp [htdef]))
    (hnest 2 1 (by simp [htdef]))
  have h10 : A 1 ⊆ A 0 := hnest 1 0 (by simp [htdef]; linarith)
  rw [Fin.sum_univ_three, ← h12] at hcardA
  have hpack := mul_profile_le_of_support hP he (h0 1) (T := T 1) (τ := s - a)
    (t := s - 2 * a) (hTlim 1) (by linarith) (by linarith) (by linarith) hθ
    (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 1⟩) hpure
  rw [max_eq_right (show 0 ≤ s - 2 * a - a by linarith),
    show s - 2 * a - (1 - (3 * s - 2 * a) + 2 * a + e * δ) = 4 * s - 1 - 6 * a - e * δ by ring,
    show s - 2 * a - a = s - 3 * a by ring] at hpack
  refine ⟨e, b, A 0, A 1, he8, not_dvd_of_label hb0 hbn hD, hb0, hbn, h0 1, h10,
    fun h => (hsumA b).mp (by rw [← h12]; exact h) rfl, by omega, ?_, ?_,
    (le_div_iff₀ hδ).mp heδ, ?_⟩
  · simpa [leastWindow, leastWindowTop, htdef] using hZA 0
  · simpa [leastWindow, leastWindowTop, htdef] using hZA 1
  · rw [hz₂]
    simpa [leastWindowTop] using hpack

/-- The orders from 8 to 15 that do not divide 420. -/
theorem small_orders {e : ℕ} (he8 : 8 ≤ e) (he16 : e < 16) (he420 : ¬ e ∣ 420) :
    e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13 := by
  interval_cases e <;> omega

/-- At order nine on multiples of three, ranks `(4, 3)` with nested supports reach the target,
so the saturated three windows exclude them. -/
theorem threeWindows_not_orderNine (h420 : ∀ᶠ n in U, 420 ∣ n) {b : ZMod 9}
    {Γ₀ Γ₁ : Finset (ZMod 9)} (hb0 : b ≠ 0) (hbn : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b)
    (h0 : (0 : ZMod 9) ∈ Γ₁) (hsub : Γ₁ ⊆ Γ₀) (hb : b ∉ Γ₀ + Γ₁ + Γ₁) (hc : Γ₁.card = 3) :
    False := by
  obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
  have hb36 := eq_three_or_six_of_three_dvd ((by norm_num : 3 ∣ 420).trans h420n) (hn ▸ hb0)
  rw [hn] at hb36
  exact hb (orderNineTripleMem_of_subset h0 hc hsub hb36)

/-- **Three windows at lower scales.** On eventual multiples of 420, in the three-window range
with the pair cap, `4 s - 1 ≤ 7 a`, the triple budget and `3 s ≥ 7 a`, put
`ω = 5 B - 2 L̄ - 5 a/2` and `χ = 4 s - 1 - 6 a`. If `B - a/2 ≥ 5 a/13`,
`2 B - L̄ - a/2 ≥ 4 a/13`, `χ ≤ 16 ω` and `a/2 + L̄/4 + (3 s - 7 a)/64 ≤ B`, then `P(s) ≤ B`.
The first two inequalities imply `ω ≥ 0`. -/
theorem profile_le_of_threeWindowsLow (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hcap : WindowPairCap P a) (ha : 0 < a) {s B : ℝ}
    (hs4 : s ≤ 4 * a) (h3a : 3 * a ≤ s) (hpair : 4 * s - 1 ≤ 7 * a)
    (hbudget : 3 * s - 2 * a ≤ 1 + a) (hT5 : 0 ≤ 3 * s - 7 * a)
    (hG1 : 5 * a / 13 ≤ B - a / 2) (hG2 : 4 * a / 13 ≤ 2 * B - threeWindowCap s a - a / 2)
    (hG4 : 4 * s - 1 - 6 * a ≤ 16 * (5 * B - 2 * threeWindowCap s a - 5 * a / 2))
    (hG5 : a / 2 + threeWindowCap s a / 4 + (3 * s - 7 * a) / 64 ≤ B) : P s ≤ B := by
  by_contra! hm
  obtain ⟨hsum, -, hQ, hU₂⟩ := threeWindows hP h420 hcap ha hs4 h3a hpair hbudget
  obtain ⟨e, b, Γ₀, Γ₁, he8, -, hb0, hbn, h0, hsub, hb, hrank, hz₀e, hz₁e, hδe, hz₂e⟩ :=
    threeWindows_saturated hP h420 h420 ha hs4 h3a hbudget (by linarith)
  set z₀ := leastWindow P s a 0
  set z₁ := leastWindow P s a 1
  set z₂ := leastWindow P s a 2
  set L := threeWindowCap s a
  have hz₀ : 5 / 13 * a < z₀ := by linarith
  have hz₁ : 4 / 13 * a < z₁ := by linarith
  have he' : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hr₀ : 5 * e < 13 * Γ₀.card := by
    have h := lt_card_of_window ha he' hz₀ hz₀e
    have : ((5 * e : ℕ) : ℝ) < ((13 * Γ₀.card : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hr₁ : 4 * e < 13 * Γ₁.card := by
    have h := lt_card_of_window ha he' hz₁ hz₁e
    have : ((4 * e : ℕ) : ℝ) < ((13 * Γ₁.card : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  rcases Nat.lt_or_ge e 16 with he16 | he16
  · -- Orders below sixteen not dividing 420 are excluded by ranks.
    rcases small_orders he8 he16 (not_dvd_of_label hb0 hbn h420) with rfl | rfl | rfl | rfl
    · omega
    · exact threeWindows_not_orderNine h420 hb0 hbn h0 hsub hb (by omega)
    · omega
    · omega
  · -- Order at least sixteen: the purity height lies above `t₂`.
    have he16' : (16 : ℝ) ≤ e := by exact_mod_cast he16
    have hδ : 5 * B - 2 * L - 5 * a / 2 < z₀ + 2 * z₁ - a := by linarith
    have heδ : 16 * (z₀ + 2 * z₁ - a) ≤ e * (z₀ + 2 * z₁ - a) :=
      mul_le_mul_of_nonneg_right he16' (by linarith)
    rw [max_eq_left (by linarith), mul_zero, add_zero] at hz₂e
    have h₁ := mul_le_mul_of_nonneg_left hG5 (by positivity : (0 : ℝ) ≤ 64 * e)
    have h₂ := mul_le_mul_of_nonneg_right he16' hT5
    have h₃ := mul_lt_mul_of_pos_left (hm.trans_eq hsum) he'
    have h₄ := mul_le_mul_of_nonneg_left hU₂ he'.le
    linarith

/-- **The saturated arms.** Under the saturated triple bounds with `U₂ ≤ a`,
`P(s) ≤ max(c₁, c₂)(e, a)`. -/
theorem profile_le_threeSat {s m z₀ z₁ z₂ : ℝ} {e k : ℕ} (he : 2 ≤ e) (hk : k ≤ e)
    (hm : m = z₀ + z₁ + z₂) (hU₂ : 2 * z₀ + z₂ ≤ a) (hδ : 0 < z₀ + 2 * z₁ - a)
    (hδe : e * (z₀ + 2 * z₁ - a) ≤ a)
    (hz₂ : e * z₂ ≤ s - 3 * a + ((k : ℝ) - 1) *
      max 0 (4 * s - 1 - 6 * a - e * (z₀ + 2 * z₁ - a))) :
    m ≤ threeSatLeft s a e ∨ m ≤ threeSatRight s a e := by
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (0 : ℝ) < e := by linarith
  have hk' : (k : ℝ) ≤ e := by exact_mod_cast hk
  have hU := mul_nonneg he0.le (sub_nonneg.mpr hU₂)
  unfold threeSatLeft threeSatRight
  rcases le_or_gt (4 * s - 1 - 6 * a - e * (z₀ + 2 * z₁ - a)) 0 with hχ | hχ
  · right
    rw [max_eq_left hχ, mul_zero, add_zero] at hz₂
    rw [hm, ← sub_nonneg]
    have : 3 * a / 4 + (3 * s - 7 * a) / (4 * e) - (z₀ + z₁ + z₂) =
        (e * (a - (2 * z₀ + z₂)) + 2 * (a - e * (z₀ + 2 * z₁ - a)) +
          3 * (s - 3 * a - e * z₂)) / (4 * e) := by
      field_simp
      ring
    rw [this]
    apply div_nonneg _ (by positivity)
    linarith
  · left
    rw [max_eq_right hχ.le] at hz₂
    have hk1 : ((k : ℝ) - 1) * (4 * s - 1 - 6 * a - e * (z₀ + 2 * z₁ - a)) ≤
        ((e : ℝ) - 1) * (4 * s - 1 - 6 * a - e * (z₀ + 2 * z₁ - a)) :=
      mul_le_mul_of_nonneg_right (by linarith) hχ.le
    rw [hm, ← sub_nonneg]
    have : 3 * a / 4 + 3 * (1 - 3 * s + 3 * a) / (4 * e) + 3 * (4 * s - 1 - 6 * a) / 4 -
        (z₀ + z₁ + z₂) = (e * (a - (2 * z₀ + z₂)) + 3 * (s - 3 * a + ((e : ℝ) - 1) *
          (4 * s - 1 - 6 * a - e * (z₀ + 2 * z₁ - a)) - e * z₂) +
          e * (z₀ + 2 * z₁ - a) * (3 * e - 5)) / (4 * e) := by
      field_simp
      ring
    rw [this]
    apply div_nonneg _ (by positivity)
    have h₅ : 0 ≤ e * (z₀ + 2 * z₁ - a) * (3 * e - 5) :=
      mul_nonneg (mul_nonneg he0.le hδ.le) (by linarith)
    linarith

/-- The arm `c₁(e, a)` decreases in `e` when `H₄ - a ≥ 0`. -/
theorem threeSatLeft_le {s : ℝ} {e f : ℕ} (hT4 : 0 ≤ 1 - 3 * s + 3 * a) (hf : 0 < f)
    (hfe : f ≤ e) : threeSatLeft s a e ≤ threeSatLeft s a f := by
  unfold threeSatLeft
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hfe' : (f : ℝ) ≤ e := by exact_mod_cast hfe
  have : 3 * (1 - 3 * s + 3 * a) / (4 * e) ≤ 3 * (1 - 3 * s + 3 * a) / (4 * f) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  linarith

/-- The arm `c₂(e, a)` decreases in `e` when `3 s - 7 a ≥ 0`. -/
theorem threeSatRight_le {s : ℝ} {e f : ℕ} (hT5 : 0 ≤ 3 * s - 7 * a) (hf : 0 < f)
    (hfe : f ≤ e) : threeSatRight s a e ≤ threeSatRight s a f := by
  unfold threeSatRight
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hfe' : (f : ℝ) ≤ e := by exact_mod_cast hfe
  have : (3 * s - 7 * a) / (4 * e) ≤ (3 * s - 7 * a) / (4 * f) :=
    div_le_div_of_nonneg_left hT5 (by positivity) (by linarith)
  linarith

/-- **Three windows at higher scales.** On eventual multiples of 420 and of `D`, in the
three-window range with the pair cap, `4 s - 1 ≤ 7 a`, the triple budget, `5 s - 1 ≤ 10 a` (so
`L̄ = a`, and the five-slot word is within budget), `H₄ ≥ a`, `3 s ≥ 7 a` and `15 a ≤ 17 B`: if
both arms at order 13 are at most `B`, order 11 is closed by `11 ∣ D`, by `39 a ≤ 44 B` or by
its two arms, and `3 (s + a) ≤ 16 B` and `4 a s ≤ B (13 a + s)`, then `P(s) ≤ B`. -/
theorem profile_le_of_threeWindowsHigh (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) {D : ℕ} (hD : ∀ᶠ n in U, D ∣ n) (hcap : WindowPairCap P a)
    (ha : 0 < a) {s B : ℝ} (hs4 : s ≤ 4 * a) (h3a : 3 * a < s) (hpair : 4 * s - 1 ≤ 7 * a)
    (hbudget : 3 * s - 2 * a ≤ 1 + a) (hL : 5 * s - 1 ≤ 10 * a)
    (hT4 : 0 ≤ 1 - 3 * s + 3 * a) (hT5 : 0 ≤ 3 * s - 7 * a) (hB : 15 * a ≤ 17 * B)
    (h13 : threeSatLeft s a 13 ≤ B ∧ threeSatRight s a 13 ≤ B)
    (h11 : 11 ∣ D ∨ 39 * a ≤ 44 * B ∨ (threeSatLeft s a 11 ≤ B ∧ threeSatRight s a 11 ≤ B))
    (height : 3 * (s + a) ≤ 16 * B) (hfrac : 4 * a * s ≤ B * (13 * a + s)) : P s ≤ B := by
  classical
  by_contra! hm
  have hl := hP.le_atTop
  obtain ⟨hsum, hz₂, hQ, hU₂⟩ := threeWindows hP h420 hcap ha hs4 h3a.le hpair hbudget
  have hLa : threeWindowCap s a = a := by
    rw [threeWindowCap, max_eq_left (by linarith)]
    ring
  rw [hLa] at hU₂
  rcases lt_or_ge a (leastWindow P s a 0 + 2 * leastWindow P s a 1) with hsat | hunsat
  · -- Saturated: ranks exclude orders 8 and 9, and the arms close the rest.
    obtain ⟨e, b, Γ₀, Γ₁, he8, heD, hb0, hbn, h0, hsub, hb, hrank, hz₀e, hz₁e, hδe, hz₂e⟩ :=
      threeWindows_saturated hP h420 hD ha hs4 h3a.le hbudget hsat
    set z₀ := leastWindow P s a 0
    set z₁ := leastWindow P s a 1
    set z₂ := leastWindow P s a 2
    have hz₀ : 13 / 34 * a < z₀ := by linarith
    have hz₁ : 9 / 34 * a < z₁ := by linarith
    have he' : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hr₀ : 13 * e < 34 * Γ₀.card := by
      have h := lt_card_of_window ha he' hz₀ hz₀e
      have : ((13 * e : ℕ) : ℝ) < ((34 * Γ₀.card : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hr₁ : 9 * e < 34 * Γ₁.card := by
      have h := lt_card_of_window ha he' hz₁ hz₁e
      have : ((9 * e : ℕ) : ℝ) < ((34 * Γ₁.card : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have harms := profile_le_threeSat (s := s) (m := P s) (by omega)
      (show Γ₁.card ≤ e by omega) hsum hU₂ (by linarith) hδe hz₂e
    rcases Nat.lt_or_ge e 13 with he13 | he13
    · rcases small_orders he8 (by omega) (not_dvd_of_label hb0 hbn h420) with rfl | rfl | rfl | rfl
      · omega
      · exact threeWindows_not_orderNine h420 hb0 hbn h0 hsub hb (by omega)
      · rcases h11 with h | h | ⟨h₁, h₂⟩
        · exact heD h
        · have hz₁' : 3 / 11 * a < z₁ := by linarith
          have h := lt_card_of_window ha he' hz₁' hz₁e
          have : ((3 * 11 : ℕ) : ℝ) < ((11 * Γ₁.card : ℕ) : ℝ) := by push_cast at h ⊢; linarith
          have : 3 * 11 < 11 * Γ₁.card := by exact_mod_cast this
          omega
        · rcases harms with h | h <;> linarith
      · omega
    · rcases harms with h | h
      · linarith [threeSatLeft_le hT4 (by norm_num) he13, h13.1]
      · linarith [threeSatRight_le hT5 (by norm_num) he13, h13.2]
  · -- Unsaturated: the five-slot word `(t₁, t₂, t₂, t₂, t₂)`.
    set z₀ := leastWindow P s a 0
    set z₁ := leastWindow P s a 1
    set z₂ := leastWindow P s a 2
    rcases le_or_gt (z₁ + 4 * z₂) a with hV | hV
    · have : 17 * P s = 7 * (z₀ + 2 * z₁) + 5 * (2 * z₀ + z₂) + 3 * (z₁ + 4 * z₂) := by
        rw [hsum]
        ring
      linarith
    have hy := leastPositive_actualPeriod hP ha
    set y : ℕ → ℕ := fun n => leastPositive (S n)
    set t : Fin 5 → ℝ := ![s - a, s - 2 * a, s - 2 * a, s - 2 * a, s - 2 * a] with htdef
    have hsumt : ∑ i, t i = 5 * s - 9 * a := by
      simp only [Fin.sum_univ_five, t]
      norm_num
      ring
    obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 5 t
      hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
      (fun i => by fin_cases i <;> simp [t] <;> linarith) (by rw [hsumt]; linarith)
    have hz₂' : windowMass P a (s - 2 * a) = z₂ := by
      simp only [z₂, leastWindow, leastWindowTop]
      norm_num
    have hz₁' : windowMass P a (s - a) = z₁ := by
      simp only [z₁, leastWindow, leastWindowTop]
      norm_num
    have hsum5 : a < ∑ i, windowMass P a (t i) := by
      simp only [Fin.sum_univ_five, t]
      norm_num
      rw [hz₁', hz₂']
      linarith
    obtain ⟨e, b, A, he8, hb0, hev, h0, -, -, hrank, hnest, hZA⟩ :=
      surplusWord hP h420 hy (by norm_num) hTlim hTbud
        (fun i j h => Eventually.of_forall (hTnest i j h)) hsum5
    have : NeZero e := ⟨(by omega : 0 < e).ne'⟩
    have he' : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hA2 : A 2 = A 1 := Finset.Subset.antisymm (hnest 2 1 (by simp [t]))
      (hnest 1 2 (by simp [t]))
    have hA3 : A 3 = A 1 := Finset.Subset.antisymm (hnest 3 1 (by simp [t]))
      (hnest 1 3 (by simp [t]))
    have hA4 : A 4 = A 1 := Finset.Subset.antisymm (hnest 4 1 (by simp [t]))
      (hnest 1 4 (by simp [t]))
    have h10 : A 1 ⊆ A 0 := hnest 1 0 (by simp [t]; linarith)
    set r₁ := (A 0).card
    set r₂ := (A 1).card
    have hr₂ : r₂ ≤ r₁ := Finset.card_le_card h10
    have hsum5' : r₁ + 4 * r₂ ≤ e + 3 := by
      rw [Fin.sum_univ_five, hA2, hA3, hA4] at hrank
      omega
    -- The long slot carries `z₁ ≤ r₁ a/e`; the short slots pack into `Γ₂` at `(s - 3 a)/e`.
    have hz₁e : e * z₁ ≤ r₁ * a := by
      have := hZA 0
      simp only [t, Matrix.cons_val_zero] at this
      rw [hz₁', le_div_iff₀ he'] at this
      linarith
    have hz₂e : e * z₂ ≤ r₂ * (s - 3 * a) := by
      have h := mul_profile_le_of_labels hP (by omega) (h0 1) (T := T 1) (t := s - 2 * a)
        (η := a) (θ := fun n => |(y n : ℝ) - a * n| + 1) (hTlim 1) (by
          have h₁ : Tendsto (fun n : ℕ => |(y n : ℝ) / n - a| + 1 / (n : ℝ)) U
              (𝓝 (|a - a| + 0)) :=
            ((hy.tendsto.sub tendsto_const_nhds).abs).add
              ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl)
          simp only [sub_self, abs_zero, add_zero] at h₁
          refine h₁.congr' ?_
          filter_upwards [hl (eventually_gt_atTop 0)] with n hn
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [show (y n : ℝ) / n - a = ((y n : ℝ) - a * n) / n by field_simp, abs_div,
            abs_of_pos hn']
          field_simp) (by
          filter_upwards [hev] with n hn z hz _ hzT
          have : ZMod.cast (z : ZMod (y n)) ∈ A 1 := by
            rw [← hn.2.2 1]
            exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
          rwa [ZMod.cast_natCast hn.1] at this) (Eventually.of_forall fun n z hz hz0 _ _ => by
          have hyz : y n ≤ z := Nat.sInf_le ⟨hz0, hz⟩
          have h₁ : (y n : ℝ) ≤ z := by exact_mod_cast hyz
          have h₂ := neg_abs_le ((y n : ℝ) - a * n)
          linarith)
      rw [show s - 2 * a - a = s - 3 * a by ring, max_eq_right (by linarith), ← hz₂] at h
      have : ((r₂ : ℝ) - 1) * (s - 3 * a) + (s - 3 * a) = r₂ * (s - 3 * a) := by ring
      linarith
    rcases Nat.lt_or_ge e 9 with he9 | he9
    · -- Order eight: `r₂ ≤ 2`.
      obtain rfl : e = 8 := by omega
      have hr₂2 : r₂ ≤ 2 := by omega
      have hr₂2' : (r₂ : ℝ) ≤ 2 := by exact_mod_cast hr₂2
      have : (r₂ : ℝ) * (s - 3 * a) ≤ 2 * (s - 3 * a) :=
        mul_le_mul_of_nonneg_right hr₂2' (by linarith)
      have : 4 * P s = 2 * (z₀ + 2 * z₁) + (2 * z₀ + z₂) + 3 * z₂ := by
        rw [hsum]
        ring
      push_cast at hz₂e
      linarith
    · -- Orders at least nine: `Ψ = z₁/a + 4 z₂/(s - 3 a) ≤ 4/3`.
      have he9' : (9 : ℝ) ≤ e := by exact_mod_cast he9
      have hsum5'' : (r₁ : ℝ) + 4 * r₂ ≤ e + 3 := by exact_mod_cast hsum5'
      have hW : 0 < s - 3 * a := by linarith
      have hΨ : e * ((s - 3 * a) * z₁ + 4 * a * z₂) ≤ e * (4 / 3 * a * (s - 3 * a)) := by
        have h₁ := mul_le_mul_of_nonneg_left hz₁e hW.le
        have h₂ := mul_le_mul_of_nonneg_left hz₂e (by linarith : (0 : ℝ) ≤ 4 * a)
        have haW : 0 ≤ a * (s - 3 * a) := mul_nonneg ha.le hW.le
        have h₃ : ((r₁ : ℝ) + 4 * r₂) * (a * (s - 3 * a)) ≤ (e + 3) * (a * (s - 3 * a)) :=
          mul_le_mul_of_nonneg_right hsum5'' haW
        have h₄ := mul_nonneg (sub_nonneg.mpr he9') haW
        linarith
      have hΨ' := le_of_mul_le_mul_left hΨ he'
      have hid : (13 * a + s) * P s = (a + s) * (2 * z₀ + z₂) + (11 * a - s) * (z₀ + 2 * z₁) +
          3 * ((s - 3 * a) * z₁ + 4 * a * z₂) := by
        rw [hsum]
        ring
      have h₁ := mul_le_mul_of_nonneg_left hU₂ (by linarith : (0 : ℝ) ≤ a + s)
      have h₂ := mul_le_mul_of_nonneg_left hunsat (by linarith : (0 : ℝ) ≤ 11 * a - s)
      have h₃ := mul_lt_mul_of_pos_left hm (by linarith : (0 : ℝ) < 13 * a + s)
      linarith

end Erdos361
