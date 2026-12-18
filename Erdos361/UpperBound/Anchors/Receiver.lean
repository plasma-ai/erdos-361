module

public import Erdos361.UpperBound.General.LabelRows
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The analytic reduction for the order-39 and order-51 receivers -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.Anchors

/-- The sum of the two support ranks in the dense receiver branch. -/
def receiverRank : ℕ → ℕ
  | 39 => 11
  | 51 => 14
  | _ => 0

/-- The largest long support rank in the dense receiver branch. -/
def receiverLongRank : ℕ → ℕ
  | 39 => 10
  | 51 => 13
  | _ => 0

/-- The number of period lengths saved in the tail onset. -/
noncomputable def receiverSlope : ℕ → ℝ
  | 39 => 1
  | 51 => 20 / 11
  | _ => 0

/-- The exact strict margin from the receiver replay at each order. -/
noncomputable def receiverMargin : ℕ → ℝ
  | 39 => 2477 / 780000
  | 51 => 2244797 / 459459000
  | _ => 0

/-- The two-piece subquarter benchmark in the paired cap. -/
noncomputable def subquarterBenchmark (s : ℝ) : ℝ :=
  max ((3 * s - 3 / 10) / 11) (s - 1 / 5)

/-- The normalized tail height of the word with `p` long and `q` short slots. -/
noncomputable def receiverTail (e p q : ℕ) (a t u : ℝ) : ℝ :=
  p * u + q * t - receiverSlope e * a

/-- The trimmed short and long cutoffs have label supports `B` and `A` after
relabeling by `v`. Each word of the two supports supplies a tail. -/
structure ReceiverBranch (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (e : ℕ)
    (v : (ZMod e)ˣ) (A B : Finset (ZMod e)) (a t u : ℝ) : Prop where
  target : ∀ᶠ n : ℕ in U, (v : ZMod e) * (n : ZMod e) = 3
  short : ∃ T : ℕ → ℕ, Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
    ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T n → (v : ZMod e) * (z : ZMod e) ∈ B
  long : ∃ T : ℕ → ℕ, Tendsto (fun n => (T n : ℝ) / n) U (𝓝 u) ∧
    ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T n → (v : ZMod e) * (z : ZMod e) ∈ A
  tails : ∀ p q : ℕ, 2 ≤ p + q → p + q ≤ 13 → ∀ c ∈ p • A + q • B,
    LabelTail U S e ((↑v⁻¹ : ZMod e) * c) (receiverTail e p q a t u)

/-- The lower bounds on the first occupied scales in the normalized labels. -/
structure ReceiverOnsets (e : ℕ) (A B : Finset (ZMod e)) (a t u : ℝ)
    (lam : ZMod e → ℝ) : Prop where
  minimum : ∀ r, a ≤ lam r
  short : ∀ r ∉ B, t ≤ lam r
  long : ∀ r ∉ A, u ≤ lam r
  tail : ∀ (r : ZMod e) (h p q : ℕ), 1 ≤ h → h ≤ e → 2 ≤ p + q → p + q ≤ 13 →
    3 - h • r ∈ p • A + q • B → 1 ≤ (h : ℝ) * lam r + receiverTail e p q a t u

/-- The finite receiver comparison after converting each label mass to its available width. -/
def ReceiverScoreBound : Prop :=
  ∀ (e : ℕ) [NeZero e] (A B : Finset (ZMod e)) (a s t u : ℝ) (lam : ZMod e → ℝ),
    (e = 39 ∨ e = 51) → 1 / 50 ≤ a → a ≤ 1 / 25 → a ≤ t → t ≤ u →
    t + u = (1 + a) / 4 → 2 / 9 ≤ s → u ≤ s → s ≤ 5 / 21 →
    0 ∈ B → B ⊆ A → A.card + B.card = receiverRank e →
    A.card ≤ receiverLongRank e → (3 : ZMod e) ∉ 4 • A + 4 • B →
    Aperiodic (4 • A + 4 • B) → ReceiverOnsets e A B a t u lam →
    ∑ r, max 0 (s - lam r) ≤ (e : ℝ) * (subquarterBenchmark s - receiverMargin e)

/-- The tail heights are nonnegative on the receiver scale region. -/
theorem receiverTail_nonneg {e p q : ℕ} {a t u : ℝ} (he : e = 39 ∨ e = 51)
    (ha : 0 ≤ a) (hat : a ≤ t) (htu : t ≤ u) (hpq : 2 ≤ p + q) :
    0 ≤ receiverTail e p q a t u := by
  have hslope : receiverSlope e ≤ 2 := by rcases he with rfl | rfl <;> norm_num [receiverSlope]
  have hpqa : (2 : ℝ) * a ≤ (p + q : ℝ) * a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hpq) ha
  have hp := mul_le_mul_of_nonneg_left (hat.trans htu) (Nat.cast_nonneg (α := ℝ) p)
  have hq := mul_le_mul_of_nonneg_left hat (Nat.cast_nonneg (α := ℝ) q)
  unfold receiverTail
  linarith [mul_le_mul_of_nonneg_right hslope ha]

/-- A positive-mass label outside a cutoff's support has least scale at least the cutoff. -/
private theorem receiver_onset_of_not_mem {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {e : ℕ} {v : (ZMod e)ˣ} {A : Finset (ZMod e)} {s t : ℝ} {μ lam : ZMod e → ℝ}
    (hL : LabelProfile U S s e μ lam) {r : ZMod e} (hr : 0 < μ (v.mulLeft.symm r))
    (hne : r ∉ A) (hsupport : ∃ T : ℕ → ℕ, Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T n → (v : ZMod e) * (z : ZMod e) ∈ A) :
    t ≤ lam (v.mulLeft.symm r) := by
  obtain ⟨T, hT, hTmem⟩ := hsupport
  obtain ⟨m, hm, hmLim⟩ := hL.least _ hr
  apply le_of_tendsto_of_tendsto hT hmLim
  filter_upwards [hTmem, hm] with n hn hmn
  obtain ⟨hmpos, _, hmem, hlabel⟩ := mem_labelMembers.mp hmn.1
  have hgt : T n < m n := by
    apply lt_of_not_ge
    intro hle
    apply hne
    simpa only [hlabel, show (v : ZMod e) * v.mulLeft.symm r = r from
      v.mulLeft.apply_symm_apply r] using hn (m n) hmem hmpos hle
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hgt.le) (Nat.cast_nonneg n)

/-- **A14.** The receiver comparison bounds the whole prefix on either dense exceptional
branch. Its only input beyond the branch and profile data is the finite receiver score bound. -/
theorem g22Receiver (hscore : ReceiverScoreBound) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t u : ℝ} {e : ℕ}
    {v : (ZMod e)ˣ} {A B : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (he : e = 39 ∨ e = 51) (ha : 1 / 50 ≤ a) (ha' : a ≤ 1 / 25)
    (hat : a ≤ t) (htu : t ≤ u) (hu : t + u = (1 + a) / 4)
    (hs : 2 / 9 ≤ s) (hus : u ≤ s) (hs' : s ≤ 5 / 21)
    (hzero : 0 ∈ B) (hBA : B ⊆ A) (hrank : A.card + B.card = receiverRank e)
    (hlong : A.card ≤ receiverLongRank e) (hmiss : (3 : ZMod e) ∉ 4 • A + 4 • B)
    (haper : Aperiodic (4 • A + 4 • B)) (hbranch : ReceiverBranch U S e v A B a t u) :
    P s ≤ subquarterBenchmark s - receiverMargin e := by
  classical
  have hen : 0 < e := by rcases he with rfl | rfl <;> decide
  have : NeZero e := ⟨hen.ne'⟩
  have hs₀ : 0 ≤ s := by linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs₀ e (S := S)
  let onset (r : ZMod e) := if 0 < μ (v.mulLeft.symm r) then lam (v.mulLeft.symm r) else 1
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = (↑v⁻¹ : ZMod e) * 3 := by
    filter_upwards [hbranch.target] with n hn
    change (n : ZMod e) = v.mulLeft.symm 3
    apply v.mulLeft.injective
    rw [Equiv.apply_symm_apply]
    exact hn
  have honset : ReceiverOnsets e A B a t u onset := by
    constructor
    · intro r
      by_cases hr : 0 < μ (v.mulLeft.symm r)
      · simpa only [onset, ite_eq_left hr] using (labelPacking hen hP hs₀ hL hr).2
      · simp only [onset, ite_eq_right hr]
        linarith
    · intro r hrB
      by_cases hr : 0 < μ (v.mulLeft.symm r)
      · simpa only [onset, ite_eq_left hr] using receiver_onset_of_not_mem hL hr hrB hbranch.short
      · simp only [onset, ite_eq_right hr]
        linarith
    · intro r hrA
      by_cases hr : 0 < μ (v.mulLeft.symm r)
      · simpa only [onset, ite_eq_left hr] using receiver_onset_of_not_mem hL hr hrA hbranch.long
      · simp only [onset, ite_eq_right hr]
        linarith
    · intro r h p q hh _ hpq hpq' hword
      have hC := receiverTail_nonneg he (by linarith) hat htu hpq
      by_cases hr : 0 < μ (v.mulLeft.symm r)
      · have hlabel : (↑v⁻¹ : ZMod e) * (3 - h • r) =
            (↑v⁻¹ : ZMod e) * 3 - h • v.mulLeft.symm r := by
          change (↑v⁻¹ : ZMod e) * (3 - h • r) =
            (↑v⁻¹ : ZMod e) * 3 - h • ((↑v⁻¹ : ZMod e) * r)
          simp only [nsmul_eq_mul]
          ring
        have ht := hbranch.tails p q hpq hpq' _ hword
        rw [hlabel] at ht
        have hv := labelLeastRow hP hL hb hr hC ht
        simp only [onset, ite_eq_left hr]
        linarith
      · have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
        simp only [onset, ite_eq_right hr, mul_one]
        linarith
  have hμ (r : ZMod e) : μ (v.mulLeft.symm r) ≤ max 0 (s - onset r) := by
    by_cases hr : 0 < μ (v.mulLeft.symm r)
    · simp only [onset, ite_eq_left hr]
      have hpack := (labelPacking hen hP hs₀ hL hr).1
      exact (show μ (v.mulLeft.symm r) ≤ s - lam (v.mulLeft.symm r) by linarith).trans
        (le_max_right _ _)
    · exact (le_of_not_gt hr).trans (le_max_left _ _)
  have hsum : (e : ℝ) * P s ≤ ∑ r, max 0 (s - onset r) := by
    rw [← sum_labelMass hP.toIsProfile hL]
    calc
      ∑ r, μ r = ∑ r, μ (v.mulLeft.symm r) :=
        Fintype.sum_equiv v.mulLeft μ _ fun r => congrArg μ (v.mulLeft.symm_apply_apply r).symm
      _ ≤ _ := Finset.sum_le_sum fun r _ => hμ r
  exact le_of_mul_le_mul_left
    (hsum.trans (hscore e A B a s t u onset he ha ha' hat htu hu hs hus hs' hzero hBA hrank
      hlong hmiss haper honset)) (Nat.cast_pos.mpr hen)

end Erdos361.Anchors
