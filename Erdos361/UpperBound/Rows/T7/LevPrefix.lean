module

public import Erdos361.UpperBound.General.Labels
public import Mathlib.Analysis.Convex.Function
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.Rows.T7.Ceilings
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The Lev prefix at 23/60

At a general cutoff `t`, write `L(t, C) = (2t - C/(k+1))/(k+2)` at `k = ⌊C/t⌋`. On multiples
of `420`, if label `0` has no tail from `C_e` modulo `e = 8, 9, 11, 13`, every difference step
through `15` either divides `n` or is one of these orders, so
`P(t) ≤ max(P_Lev(t), L(t, C₁₁)/11)` with
`P_Lev(t) = max(L(t,1), t/16, L(t,C₈)/8, L(t,C₉)/9, L(t,C₁₃)/13)`. At `C₁₁ = 7/30` the
order-11 term is at most `max(L(t,1), t/16)`, and the zero-label ceilings at `23/60` give
`P(t) ≤ P_Lev(t)` with `C₈ = C₉ = 7/20` and `C₁₃ = 2/15`. Each Lev bound is the largest of the
affine terms `(2t - C/(i+1))/(i+2)`, so `P_Lev` is nondecreasing and convex in `t > 0`.

`levPrefix_elementary` is the bound `max((t - a)/8, L(t,1))`. It needs no ceiling: a
difference step of at least `8` spaces the members from `x_n` through `t n`, and a smaller
step divides `n`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.T7

open Shared

/-- The Lev bound `L(t, C) = (2t - C/(k+1))/(k+2)` at `k = ⌊C/t⌋`. -/
noncomputable def levBound (t C : ℝ) : ℝ :=
  (2 * t - C / (⌊C / t⌋₊ + 1)) / (⌊C / t⌋₊ + 2)

/-- The Lev prefix bound `P_Lev(t) = max(L(t,1), t/16, L(t,C₈)/8, L(t,C₉)/9, L(t,C₁₃)/13)`. -/
noncomputable def levPrefix (C₈ C₉ C₁₃ t : ℝ) : ℝ :=
  max (max (levBound t 1) (t / 16))
    (max (levBound t C₈ / 8) (max (levBound t C₉ / 9) (levBound t C₁₃ / 13)))

/-- The index `k = ⌊C/t⌋` of the Lev bound satisfies `k t ≤ C < (k+1) t`. -/
theorem levBound_index {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) :
    (⌊C / t⌋₊ : ℝ) * t ≤ C ∧ C < ((⌊C / t⌋₊ : ℝ) + 1) * t :=
  ⟨(le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hC ht.le)),
    (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)⟩

/-- The Lev bound lies in `(0, t]`. -/
theorem levBound_pos_le {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) :
    0 < levBound t C ∧ levBound t C ≤ t := by
  obtain ⟨-, hlt⟩ := levBound_index ht hC
  have hk : (0 : ℝ) ≤ ⌊C / t⌋₊ := Nat.cast_nonneg _
  have hq : C / (⌊C / t⌋₊ + 1) < t := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hq0 : 0 ≤ C / (⌊C / t⌋₊ + 1) := by positivity
  refine ⟨div_pos (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith

/-- **The Lev bound is the largest Lev term.** Every term `(2t - C/(i+1))/(i+2)` is at most
`L(t, C)`: consecutive terms increase while `(i + 1) t ≤ C` and decrease after. -/
theorem levTerm_le_levBound {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (i : ℕ) :
    (2 * t - C / (i + 1)) / (i + 2) ≤ levBound t C := by
  obtain ⟨hk₁, hk₂⟩ := levBound_index ht hC
  set k := ⌊C / t⌋₊
  let g (n : ℕ) : ℝ := (2 * t - C / (n + 1)) / (n + 2)
  -- Consecutive terms increase exactly when `t ≤ C/(n+1)`.
  have hstep (n : ℕ) : g n ≤ g (n + 1) ↔ t ≤ C / (n + 1) := by
    have h₂ : (0 : ℝ) < n + 2 := by positivity
    have h₃ : (0 : ℝ) < n + 3 := by positivity
    have e₁ : ((n + 1 : ℕ) : ℝ) + 1 = n + 2 := by push_cast; ring
    have e₂ : ((n + 1 : ℕ) : ℝ) + 2 = n + 3 := by push_cast; ring
    obtain ⟨p, hp⟩ : ∃ p, C / (n + 1) = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, C / (n + 2) = q := ⟨_, rfl⟩
    have hp' : p * (n + 1) = C := by rw [← hp]; field_simp
    have hq' : q * (n + 2) = C := by rw [← hq]; field_simp
    simp only [g]
    rw [e₁, e₂, hp, hq, div_le_div_iff₀ h₂ h₃]
    constructor <;> intro h <;> nlinarith
  have hup : ∀ n, i ≤ n → n ≤ k → g i ≤ g n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n _ ih =>
      intro hnk
      refine (ih (by omega)).trans ((hstep n).mpr ((le_div_iff₀ (by positivity)).mpr ?_))
      have hnk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast hnk
      nlinarith [mul_le_mul_of_nonneg_left hnk' ht.le]
  have hdown : ∀ n, k ≤ n → g n ≤ g k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hkn ih =>
      refine le_trans (not_lt.mp fun h => ?_) ih
      have hle := (le_div_iff₀ (by positivity)).mp ((hstep n).mp h.le)
      have hkn' : (k : ℝ) + 1 ≤ n + 1 := by exact_mod_cast (by omega : k + 1 ≤ n + 1)
      nlinarith [mul_le_mul_of_nonneg_left hkn' ht.le]
  show g i ≤ g k
  rcases le_total i k with h | h
  · exact hup k h le_rfl
  · exact hdown i h

/-- The Lev bound is nondecreasing in `t > 0`. -/
theorem levBound_mono {t t' C : ℝ} (ht : 0 < t) (htt' : t ≤ t') (hC : 0 ≤ C) :
    levBound t C ≤ levBound t' C := by
  refine le_trans ?_ (levTerm_le_levBound (ht.trans_le htt') hC ⌊C / t⌋₊)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The Lev bound is convex in `t > 0`, as the largest of the affine Lev terms. -/
theorem convexOn_levBound {C : ℝ} (hC : 0 ≤ C) :
    ConvexOn ℝ (Set.Ioi 0) (fun t => levBound t C) := by
  refine ⟨convex_Ioi 0, fun x hx y hy θ η hθ hη hθη => ?_⟩
  simp only [smul_eq_mul]
  obtain rfl : η = 1 - θ := by linarith
  set k := ⌊C / (θ * x + (1 - θ) * y)⌋₊
  have h₁ := levTerm_le_levBound (Set.mem_Ioi.mp hx) hC k
  have h₂ := levTerm_le_levBound (Set.mem_Ioi.mp hy) hC k
  have heq : levBound (θ * x + (1 - θ) * y) C =
      θ * ((2 * x - C / (k + 1)) / (k + 2)) + (1 - θ) * ((2 * y - C / (k + 1)) / (k + 2)) := by
    unfold levBound
    ring
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left h₁ hθ, mul_le_mul_of_nonneg_left h₂ hη]

/-- A Lev bound divided by a positive order is convex in `t > 0`. -/
theorem convexOn_levBound_div {C e : ℝ} (hC : 0 ≤ C) (he : 0 < e) :
    ConvexOn ℝ (Set.Ioi 0) (fun t => levBound t C / e) := by
  refine ⟨convex_Ioi 0, fun x hx y hy θ η hθ hη hθη => ?_⟩
  have h := (convexOn_levBound hC).2 hx hy hθ hη hθη
  simp only [smul_eq_mul] at h ⊢
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right h he.le

/-- `P_Lev` is nondecreasing in `t > 0`. -/
theorem levPrefix_mono {C₈ C₉ C₁₃ t t' : ℝ} (hC₈ : 0 ≤ C₈) (hC₉ : 0 ≤ C₉) (hC₁₃ : 0 ≤ C₁₃)
    (ht : 0 < t) (htt' : t ≤ t') : levPrefix C₈ C₉ C₁₃ t ≤ levPrefix C₈ C₉ C₁₃ t' := by
  have hdiv {C e : ℝ} (hC : 0 ≤ C) (he : 0 < e) : levBound t C / e ≤ levBound t' C / e :=
    div_le_div_of_nonneg_right (levBound_mono ht htt' hC) he.le
  unfold levPrefix
  exact max_le_max (max_le_max (levBound_mono ht htt' zero_le_one) (by linarith))
    (max_le_max (hdiv hC₈ (by norm_num))
      (max_le_max (hdiv hC₉ (by norm_num)) (hdiv hC₁₃ (by norm_num))))

/-- `P_Lev` is convex in `t > 0`, as a maximum of convex functions. -/
theorem convexOn_levPrefix {C₈ C₉ C₁₃ : ℝ} (hC₈ : 0 ≤ C₈) (hC₉ : 0 ≤ C₉) (hC₁₃ : 0 ≤ C₁₃) :
    ConvexOn ℝ (Set.Ioi 0) (levPrefix C₈ C₉ C₁₃) := by
  have h16 : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ => t / 16) :=
    ⟨convex_Ioi 0, fun x _ y _ θ η _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  exact ((convexOn_levBound zero_le_one).sup h16).sup ((convexOn_levBound_div hC₈ (by norm_num)).sup
    ((convexOn_levBound_div hC₉ (by norm_num)).sup (convexOn_levBound_div hC₁₃ (by norm_num))))

/-- **The order-11 term at `7/30`**. It is at most `2t/33` for `t ≤ 7/30` and
at most `t/16` up to `28/75`; beyond, `L(t,1) ≥ t/11`. -/
theorem levBound_eleven_le {t : ℝ} (ht : 0 < t) :
    levBound t (7 / 30) / 11 ≤ max (levBound t 1) (t / 16) := by
  obtain ⟨-, hLt⟩ := levBound_pos_le ht (C := 7 / 30) (by norm_num)
  by_cases h28 : t ≤ 28 / 75
  · refine le_max_of_le_right ?_
    obtain ⟨-, hk2⟩ := levBound_index ht (C := 7 / 30) (by norm_num)
    unfold levBound
    obtain ⟨k, hk⟩ : ∃ k, ⌊(7 / 30 : ℝ) / t⌋₊ = k := ⟨_, rfl⟩
    rw [hk] at hk2 ⊢
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · norm_num at hk2 ⊢
      linarith
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
      have hq : 0 ≤ (7 / 30 : ℝ) / (k + 1) := by positivity
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right hk' ht.le]
  · push Not at h28
    refine le_max_of_le_left ((div_le_div_of_nonneg_right hLt (by norm_num)).trans ?_)
    obtain ⟨hm1, hm2⟩ := levBound_index ht (C := 1) zero_le_one
    unfold levBound
    obtain ⟨m, hm⟩ : ∃ m, ⌊(1 : ℝ) / t⌋₊ = m := ⟨_, rfl⟩
    rw [hm] at hm1 hm2 ⊢
    have hm3 : m ≤ 2 := by
      by_contra h
      have h3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
      nlinarith [mul_le_mul_of_nonneg_right h3 ht.le]
    interval_cases m <;> norm_num at hm1 hm2 ⊢ <;> linarith

/-- **The Lev prefix bound on multiples of `420`.** If label `0` has no tail from `C_e` modulo
`e = 8, 9, 11, 13`, then `P(t) ≤ max(P_Lev(t), L(t,C₁₁)/11)`. Every other difference step
through `15` divides `420`, and the steps from `16` give `t/16`. -/
theorem levPrefix_le_of_ceilings {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t C₈ C₉ C₁₁ C₁₃ : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ht : 0 < t) (hC₈ : 0 ≤ C₈) (hC₉ : 0 ≤ C₉) (hC₁₁ : 0 ≤ C₁₁) (hC₁₃ : 0 ≤ C₁₃)
    (h₈ : ¬ LabelTail U S 8 0 C₈) (h₉ : ¬ LabelTail U S 9 0 C₉)
    (h₁₁ : ¬ LabelTail U S 11 0 C₁₁) (h₁₃ : ¬ LabelTail U S 13 0 C₁₃) :
    P t ≤ max (levPrefix C₈ C₉ C₁₃ t) (levBound t C₁₁ / 11) := by
  unfold levPrefix
  apply profile_le_of_levConductors (D := 15) Shared.levLimitingBlock hP ht
    (le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (by norm_num))))
  intro d hd hd₁₅
  have hstep (C : ℝ) (hC : 0 ≤ C) (hle : levBound t C / d ≤
      max (max (max (levBound t 1) (t / 16))
        (max (levBound t C₈ / 8) (max (levBound t C₉ / 9) (levBound t C₁₃ / 13))))
        (levBound t C₁₁ / 11))
      (hex : (C = 1 ∧ ∀ᶠ n : ℕ in U, d ∣ n) ∨ ¬ LabelTail U S d 0 C) :
      ∃ (C' : ℝ) (k : ℕ), (k : ℝ) * t ≤ C' ∧ C' < ((k : ℝ) + 1) * t ∧
        (2 * t - C' / ((k : ℝ) + 1)) / ((k : ℝ) + 2) / (d : ℝ) ≤
          max (max (max (levBound t 1) (t / 16))
            (max (levBound t C₈ / 8) (max (levBound t C₉ / 9) (levBound t C₁₃ / 13))))
            (levBound t C₁₁ / 11) ∧
        ((C' = 1 ∧ ∀ᶠ n : ℕ in U, d ∣ n) ∨ ¬ LabelTail U S d 0 C') :=
    ⟨C, ⌊C / t⌋₊, (levBound_index ht hC).1, (levBound_index ht hC).2, hle, hex⟩
  by_cases hdvd : d ∣ 420
  · refine hstep 1 zero_le_one ?_ (Or.inl ⟨rfl, h420.mono fun _ => hdvd.trans⟩)
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (div_le_self (levBound_pos_le ht zero_le_one).1.le hd').trans
      (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  · interval_cases d <;> norm_num at hdvd
    · exact hstep C₈ hC₈ (by norm_num) (Or.inr h₈)
    · exact hstep C₉ hC₉ (by norm_num) (Or.inr h₉)
    · exact hstep C₁₁ hC₁₁ (by norm_num) (Or.inr h₁₁)
    · exact hstep C₁₃ hC₁₃ (by norm_num) (Or.inr h₁₃)

/-- **The Lev prefix**. On multiples of `420`, if label `0` has no
tail from `C₈, C₉, C₁₃` modulo `8, 9, 13` and none from `7/30` modulo `11`, then
`P(t) ≤ P_Lev(t)`. -/
theorem levPrefix_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t C₈ C₉ C₁₃ : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ht : 0 < t) (hC₈ : 0 ≤ C₈) (hC₉ : 0 ≤ C₉) (hC₁₃ : 0 ≤ C₁₃)
    (h₈ : ¬ LabelTail U S 8 0 C₈) (h₉ : ¬ LabelTail U S 9 0 C₉)
    (h₁₁ : ¬ LabelTail U S 11 0 (7 / 30)) (h₁₃ : ¬ LabelTail U S 13 0 C₁₃) :
    P t ≤ levPrefix C₈ C₉ C₁₃ t := by
  refine (levPrefix_le_of_ceilings hP h420 ht hC₈ hC₉ (by norm_num) hC₁₃ h₈ h₉ h₁₁ h₁₃).trans
    (max_le le_rfl ((levBound_eleven_le ht).trans ?_))
  unfold levPrefix
  exact le_max_left _ _

/-- **The Lev prefix under excess at `23/60`.** On multiples of `420` with `P(23/60) > 1/12`
and least scale at least `1/24`, the zero-label ceilings give `P(t) ≤ P_Lev(t)` with
`C₈ = C₉ = 7/20` and `C₁₃ = 2/15`. -/
theorem levPrefix_le_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hH : 1 / 12 < P (23 / 60)) (ha : 1 / 24 ≤ a) (ht : 0 < t) :
    P t ≤ levPrefix (7 / 20) (7 / 20) (2 / 15) t :=
  levPrefix_le hP h420 ht (by norm_num) (by norm_num) (by norm_num)
    (not_labelTail_zero hP h420 hH ha (Or.inl ⟨rfl, rfl⟩))
    (not_labelTail_zero hP h420 hH ha (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (not_labelTail_zero hP h420 hH ha (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    (not_labelTail_zero hP h420 hH ha (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

/-- **The elementary Lev prefix**. On multiples of `420`, `P(t) ≤ max((t - a)/8, L(t,1))`.
Take the Lev block of zero and the members through `t n`. If its difference step `d` is at
most `7`, then `d ∣ n`, and the inclusive Lev endpoint must exceed `n`. Otherwise `d` divides
the difference step of the members from `x_n`, and the packing bound of their Lev block gives
`8 P(t) ≤ t - a`. -/
theorem levPrefix_elementary {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ht : 0 < t) :
    P t ≤ max ((t - a) / 8) (levBound t 1) := by
  classical
  by_contra! hB
  have hPt : 0 < P t := (levBound_pos_le ht zero_le_one).1.trans ((le_max_right _ _).trans_lt hB)
  let E (n : ℕ) := ⌊t * n⌋₊
  let Y (n : ℕ) := (Finset.Icc 1 (E n)).filter (· ∈ S n)
  let X (n : ℕ) := insert 0 (Y n)
  have hzero (n : ℕ) : 0 ∈ X n := Finset.mem_insert_self _ _
  have hY0 (n : ℕ) : 0 ∉ Y n := by simp [Y]
  let L (n : ℕ) := (X n).max' ⟨0, hzero n⟩
  have hL (n : ℕ) : L n ∈ X n := Finset.max'_mem _ _
  have hmemY (n y : ℕ) (hy : y ∈ Y n) : 1 ≤ y ∧ y ≤ E n ∧ y ∈ S n := by
    obtain ⟨hyE, hyS⟩ := Finset.mem_filter.mp hy
    exact ⟨(Finset.mem_Icc.mp hyE).1, (Finset.mem_Icc.mp hyE).2, hyS⟩
  have hmem (n x : ℕ) (hx : x ∈ X n) : x ≤ E n ∧ x ∈ S n := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨Nat.zero_le _, (S n).zero_mem⟩
    · exact ⟨(hmemY n x hx).2.1, (hmemY n x hx).2.2⟩
  have hX (n : ℕ) : X n ⊆ Finset.Icc 0 (L n) :=
    fun x hx => Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_max' _ _ hx⟩
  have hposn : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hspan (n : ℕ) : (L n : ℝ) ≤ t * n :=
    (Nat.cast_le.mpr (hmem n (L n) (hL n)).1).trans (Nat.floor_le (by positivity))
  obtain ⟨w, _, hwt, hw⟩ := boundedTendsto U (fun n => (L n : ℝ) / n) 0 t (by
    filter_upwards [hposn] with n hn
    exact ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (hspan n)⟩)
  have hYcount : Tendsto (fun n => ((Y n).card : ℝ) / n) U (𝓝 (P t)) :=
    (hP.tendsto t).congr fun _ => rfl
  have hcount : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := by
    have hOne := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
    refine (by simpa only [add_zero] using hYcount.add hOne : Tendsto
      (fun n : ℕ => ((Y n).card : ℝ) / n + 1 / (n : ℝ)) U (𝓝 (P t))).congr fun n => ?_
    simp only [X, Finset.card_insert_of_notMem (hY0 n), Nat.cast_add, Nat.cast_one, add_div]
  have hcard : ∀ᶠ n in U, 3 ≤ (X n).card := by
    have hThree := (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).mono_left hP.le_atTop
    filter_upwards [hposn, hThree.eventually (gt_mem_nhds (show 0 < P t / 2 by positivity)),
      hcount.eventually (lt_mem_nhds (show P t / 2 < P t by linarith))] with n hn h₁ h₂
    have hlt := (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp (h₁.trans h₂)
    exact_mod_cast hlt.le
  obtain ⟨d, j, ρ, hd, _, _, _, hparams, hpack, _, _, hends⟩ := Shared.levLimitingBlock U X
    (fun _ => 0) L (P t) 0 w hP.le_atTop (Eventually.of_forall fun n => ⟨hzero n, hL n, hX n⟩)
    hcount hPt (by simp) (by simpa only [Nat.sub_zero] using hw)
  have hdpos : 0 < d := hd
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  by_cases hd₇ : d ≤ 7
  · -- The step divides `n`, and the inclusive Lev endpoint exceeds `n`.
    have hdvd : ∀ᶠ n : ℕ in U, d ∣ n :=
      h420.mono fun _ hn => (show d ∣ 420 by interval_cases d <;> norm_num).trans hn
    obtain ⟨hkC, hCk⟩ := levBound_index ht zero_le_one
    have hLP : (2 * t - 1 / ((⌊1 / t⌋₊ : ℝ) + 1)) / ((⌊1 / t⌋₊ : ℝ) + 2) < P t :=
      (le_max_right _ _).trans_lt hB
    have hM := hLP.trans_le (le_mul_of_one_le_left hPt.le (by exact_mod_cast hdpos : (1 : ℝ) ≤ d))
    have hpack' : (j : ℝ) * ((d : ℝ) * P t) ≤ w := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hpack
    let γ (n : ℕ) := d * levEndpoint (L n / d) (X n).card
    have hdata : ∀ᶠ n in U, (∀ x ∈ X n, x ∈ S n) ∧ 0 ∈ X n ∧ L n ∈ X n ∧
        X n ⊆ Finset.Icc 0 (L n) ∧ differenceStep (X n) 0 = d ∧ 3 ≤ (X n).card := by
      filter_upwards [hparams, hcard] with n hp hc
      exact ⟨fun x hx => (hmem n x hx).2, hzero n, hL n, hX n, hp.1, hc⟩
    have hlevel : ∀ᶠ n in U, (γ n : ℝ) ≤ 1 * n := by
      rcases levParameter_le_or_endpoint_lt ht hCk hwt hpack' hM with hj | ⟨_, hgap⟩
      · filter_upwards [hparams, hcard] with n hp hc
        have hp' : levParameter (L n / d) (X n).card = j := by
          simpa only [Nat.sub_zero] using hp.2.1
        have hend : γ n ≤ j * L n := calc
          _ ≤ d * (levParameter (L n / d) (X n).card * (L n / d)) :=
            Nat.mul_le_mul_left d (levEndpoint_le_parameter_mul_span _ _ hc)
          _ = j * (d * (L n / d)) := by rw [hp']; ring
          _ ≤ j * L n := Nat.mul_le_mul_left j (Nat.mul_div_le _ _)
        have hj' : (j : ℝ) ≤ ⌊1 / t⌋₊ := Nat.cast_le.mpr hj
        calc
          (γ n : ℝ) ≤ (j : ℝ) * L n := by exact_mod_cast hend
          _ ≤ (j : ℝ) * (t * n) := mul_le_mul_of_nonneg_left (hspan n) (Nat.cast_nonneg _)
          _ ≤ 1 * n := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hj' ht.le).trans hkC)
              (Nat.cast_nonneg n)
      · have hlim : Tendsto (fun n => (γ n : ℝ) / n) U
            (𝓝 ((j : ℝ) * (2 * w - ((j : ℝ) + 1) * ((d : ℝ) * P t)))) := by
          have hend : 2 * (j : ℝ) * w - j * ((j : ℝ) + 1) * d * P t =
              (j : ℝ) * (2 * w - ((j : ℝ) + 1) * ((d : ℝ) * P t)) := by ring
          simpa only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add, hend, γ] using (hends 0).1
        filter_upwards [hposn, hlim.eventually (gt_mem_nhds hgap)] with n hn hh
        exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hh).le
    have hfalse : ∀ᶠ n : ℕ in U, False := by
      filter_upwards [hP.omits, hdvd, hdata, hlevel] with n hn hdn hp hγ
      exact hn (mem_of_differenceStep_levEndpoint_le hdpos hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
        hp.2.2.2.2.1 hp.2.2.2.2.2 hdn (by exact_mod_cast (show (γ n : ℝ) ≤ n by simpa using hγ)))
    obtain ⟨_, hf⟩ := hfalse.exists
    exact hf
  · -- The members from `x_n` have a difference step of at least `8`.
    push Not at hd₇
    have hYdata : ∀ᶠ n in U, leastPositive (S n) ∈ Y n ∧ L n ∈ Y n ∧
        Y n ⊆ Finset.Icc (leastPositive (S n)) (L n) := by
      filter_upwards [hcard] with n hc
      obtain ⟨z, hz⟩ : (Y n).Nonempty := by
        rw [← Finset.card_pos]
        have hins := Finset.card_insert_of_notMem (hY0 n)
        change 3 ≤ (insert 0 (Y n)).card at hc
        omega
      have hleast (y : ℕ) (hy : y ∈ Y n) : leastPositive (S n) ≤ y :=
        Nat.sInf_le ⟨(hmemY n y hy).1, (hmemY n y hy).2.2⟩
      have hx : leastPositive (S n) ∈ {x | 0 < x ∧ x ∈ S n} :=
        Nat.sInf_mem ⟨z, (hmemY n z hz).1, (hmemY n z hz).2.2⟩
      have hzL : z ≤ L n := Finset.le_max' _ _ (Finset.mem_insert_of_mem hz)
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hx.1, (hleast z hz).trans (hmemY n z hz).2.1⟩, hx.2⟩, ?_, fun y hy =>
          Finset.mem_Icc.mpr ⟨hleast y hy, Finset.le_max' _ _ (Finset.mem_insert_of_mem hy)⟩⟩
      rcases Finset.mem_insert.mp (hL n) with h0 | h
      · have := (hmemY n z hz).1
        omega
      · exact h
    obtain ⟨w', _, -, hw'⟩ := boundedTendsto U
        (fun n => ((L n - leastPositive (S n) : ℕ) : ℝ) / n) 0 t (by
      filter_upwards [hposn] with n hn
      exact ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
        ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hspan n))⟩)
    have hw't : w' ≤ t - a := by
      refine le_of_tendsto_of_tendsto hw' (tendsto_const_nhds.sub hP.scale) ?_
      filter_upwards [hposn, hYdata] with n hn hy
      rw [Nat.cast_sub (Finset.mem_Icc.mp (hy.2.2 hy.1)).2, sub_div]
      exact sub_le_sub_right ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (hspan n)) _
    obtain ⟨d', j', _, hd', hj', _, _, hparams', hpackY, _, _, _⟩ := Shared.levLimitingBlock U Y
      (fun n => leastPositive (S n)) L (P t) a w' hP.le_atTop hYdata hYcount hPt hP.scale hw'
    -- The step `d` of the block with zero divides the step `d'` of the members from `x_n`.
    have hdd' : d ∣ d' := by
      obtain ⟨n, hp, hp', hy⟩ := (hparams.and (hparams'.and hYdata)).exists
      have hdvdX (x : ℕ) (hx : x ∈ X n) : d ∣ x := by
        have h : (X n).gcd (fun x => x - 0) ∣ x - 0 := Finset.gcd_dvd hx
        rw [show (X n).gcd (fun x => x - 0) = d from hp.1, Nat.sub_zero] at h
        exact h
      rw [← hp'.1]
      unfold differenceStep
      refine Finset.dvd_gcd fun y hy' => ?_
      exact Nat.dvd_sub (hdvdX y (Finset.mem_insert_of_mem hy'))
        (hdvdX _ (Finset.mem_insert_of_mem hy.1))
    have h8 : (8 : ℝ) ≤ d' := by
      exact_mod_cast (show 8 ≤ d' by have := Nat.le_of_dvd hd' hdd'; omega)
    have hj1 : (1 : ℝ) ≤ j' := by exact_mod_cast hj'
    have hlt := (le_max_left _ _).trans_lt hB
    nlinarith [mul_le_mul_of_nonneg_right h8 hPt.le,
      mul_le_mul_of_nonneg_left hj1 (mul_nonneg (Nat.cast_nonneg d') hPt.le)]

end Erdos361.T7
