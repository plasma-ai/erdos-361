module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The O1 donor purity bounds

A budgeted triple with excess at an actual period gives a purity height. If this height were
above a donor of difference step below `8`, the purity index would divide that step. Trimming
at the two budgets gives the pure and soft bounds used by the O1 certificates. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The positive prefix has no common congruence class modulo an index of at least `8`. -/
def O1SmallStep (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in U, ∀ e : ℕ, 8 ≤ e →
    ¬ ∀ z ∈ S n, 0 < z → z ≤ ⌊c * n⌋₊ → (z : ZMod e) = leastPositive (S n)

/-- Under the triple budget, a positive excess is bounded by the donor's distance above the
purity height without excess, divided by `8`. -/
theorem o1_purity_of_budget (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    {y : ℕ → ℕ} {Y c : ℝ} (hy : IsActualPeriod U S y Y) (ha : 0 < a) (hac : a < c) (hc : c ≤ 1)
    (hstep : O1SmallStep U S c) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hbudget : u + v + w ≤ 1 + Y) :
    windowMass P Y u + windowMass P Y v + windowMass P Y w ≤
      Y + max 0 ((u + v + w - 1 - 2 * Y + c) / 8) := by
  set δ := windowMass P Y u + windowMass P Y v + windowMass P Y w - Y with hδ
  by_cases hδ0 : 0 < δ
  · let t : Fin 3 → ℝ := ![u, v, w]
    have hsum : ∑ i, t i = u + v + w := by simp [t, Fin.sum_univ_three]
    have hmass : (∑ i, windowMass P Y (t i)) = Y + δ := by
      simp [t, Fin.sum_univ_three, hδ]
    have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
      tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
    obtain ⟨T, -, hTlim, hTbud, hTmono, -⟩ := inwardTrim (U : Filter ℕ) S P y Y (fun n => n) 1 3
      t hP.toIsProfile hy hone (by linarith [hy.pos]) (fun i => by fin_cases i <;> simp [t, hu, hv, hw])
      (by rwa [hsum])
    obtain ⟨e, b, A, θ, -, -, hθ, -, ⟨-, he8⟩, -, -, -, hpure⟩ :=
      saturatedTriple U S P a y Y δ t T hP h420 hy hTlim hTbud
        (fun i j hij => Eventually.of_forall (hTmono i j hij)) hmass hδ0
    have hdist : (e : ℝ) * δ ≤ u + v + w - 1 - 2 * Y + c := by
      by_contra! hd
      have hgap : 0 < 1 - (u + v + w) + 2 * Y + e * δ - c := by linarith
      have herr := hθ.eventually (gt_mem_nhds hgap)
      have hmin := hP.scale.eventually (gt_mem_nhds hac)
      have hcls : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ℝ) ≤ c * n → (z : ZMod e) = 0 := by
        filter_upwards [hpure, herr, hP.le_atTop (eventually_gt_atTop 0)] with n hp hθn hn
        intro z hz hzc
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        by_contra hne
        have hzn : z ≤ n := by
          exact_mod_cast hzc.trans (mul_le_of_le_one_left hnr.le hc)
        have hlt := hp z hz hzn hne
        rw [hsum] at hlt
        rw [div_lt_iff₀ hnr] at hθn
        linarith
      have hn_pos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
      obtain ⟨n, hcn, hn, hmn, hsn, hxS⟩ :=
        (hcls.and (hn_pos.and (hmin.and (hstep.and (leastPositive_actualPeriod hP ha).mem)))).exists
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_lt_iff₀ hnr] at hmn
      have hx := hcn _ hxS hmn.le
      refine hsn e he8 (fun z hz _ hzt => (hcn z hz (?_ : (z : ℝ) ≤ c * n)).trans hx.symm)
      exact (Nat.cast_le.mpr hzt).trans (Nat.floor_le (mul_nonneg (ha.le.trans hac.le) hnr.le))
    have he : (8 : ℝ) ≤ e := by exact_mod_cast he8
    have h8 := (mul_le_mul_of_nonneg_right he hδ0.le).trans hdist
    linarith [le_max_right 0 ((u + v + w - 1 - 2 * Y + c) / 8)]
  · linarith [le_max_left 0 ((u + v + w - 1 - 2 * Y + c) / 8)]

/-- Trim three nonnegative tops to their budget, charging the decrease at unit cost. -/
private theorem trimTriple (hP : StandingProfile U S P a) {y : ℕ → ℕ} {Y : ℝ}
    (hy : IsActualPeriod U S y Y) {u v w B M : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hB : 0 ≤ B) (hbound : ∀ x z t : ℝ, 0 ≤ x → 0 ≤ z → 0 ≤ t → x + z + t ≤ B →
      x + z + t ≤ u + v + w → windowMass P Y x + windowMass P Y z + windowMass P Y t ≤ M) :
    windowMass P Y u + windowMass P Y v + windowMass P Y w ≤ M + max 0 (u + v + w - B) := by
  rcases le_or_gt (u + v + w) B with h | h
  · rw [max_eq_left (by linarith), add_zero]
    exact hbound u v w hu hv hw h le_rfl
  · have hsum : 0 < u + v + w := hB.trans_lt h
    set μ := B / (u + v + w) with hμ
    have hμ₀ : 0 ≤ μ := div_nonneg hB hsum.le
    have hμ₁ : μ ≤ 1 := (div_le_one hsum).mpr h.le
    have hμB : μ * (u + v + w) = B := div_mul_cancel₀ _ hsum.ne'
    have htrim := hbound (μ * u) (μ * v) (μ * w) (mul_nonneg hμ₀ hu) (mul_nonneg hμ₀ hv)
      (mul_nonneg hμ₀ hw) (by nlinarith) (by nlinarith)
    obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P y Y hP.toIsProfile hy
    have h₁ := hLip (μ * u) u (by nlinarith)
    have h₂ := hLip (μ * v) v (by nlinarith)
    have h₃ := hLip (μ * w) w (by nlinarith)
    rw [max_eq_right (by linarith)]
    nlinarith

/-- The O1 pure triple row, trimmed to both the word budget and the purity height. -/
theorem o1_purity_pure (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    {y : ℕ → ℕ} {Y c : ℝ} (hy : IsActualPeriod U S y Y) (ha : 0 < a) (hac : a < c) (hc : c ≤ 1)
    (hstep : O1SmallStep U S c) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    windowMass P Y u + windowMass P Y v + windowMass P Y w ≤
      Y + max 0 (max (u + v + w - 1 - Y) (u + v + w - 1 - 2 * Y + c)) := by
  have hY := hy.pos
  have hB : 0 ≤ min (1 + Y) (1 + 2 * Y - c) := le_min (by linarith) (by linarith)
  have h := trimTriple hP hy hu hv hw hB (M := Y) (fun x z t hx hz ht hb _ => by
    have hb₁ := hb.trans (min_le_left _ _)
    have hb₂ := hb.trans (min_le_right _ _)
    have h := o1_purity_of_budget hP h420 hy ha hac hc hstep hx hz ht hb₁
    rw [max_eq_left (by linarith), add_zero] at h
    exact h)
  refine h.trans ?_
  rcases le_total (1 + Y) (1 + 2 * Y - c) with hle | hle
  · rw [min_eq_left hle]
    apply add_le_add_right
    apply max_le_max le_rfl
    rw [show u + v + w - (1 + Y) = u + v + w - 1 - Y by ring]
    exact le_max_left _ _
  · rw [min_eq_right hle]
    apply add_le_add_right
    apply max_le_max le_rfl
    rw [show u + v + w - (1 + 2 * Y - c) = u + v + w - 1 - 2 * Y + c by ring]
    exact le_max_right _ _

/-- The O1 soft triple row, retaining the purity excess divided by `8`. -/
theorem o1_purity_soft (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    {y : ℕ → ℕ} {Y c : ℝ} (hy : IsActualPeriod U S y Y) (ha : 0 < a) (hac : a < c) (hc : c ≤ 1)
    (hstep : O1SmallStep U S c) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    windowMass P Y u + windowMass P Y v + windowMass P Y w ≤
      Y + max 0 (u + v + w - 1 - Y) + max 0 ((u + v + w - 1 - 2 * Y + c) / 8) := by
  have hY := hy.pos
  have h := trimTriple hP hy hu hv hw (B := 1 + Y) (by linarith)
    (M := Y + max 0 ((u + v + w - 1 - 2 * Y + c) / 8)) (fun x z t hx hz ht hb hs =>
      (o1_purity_of_budget hP h420 hy ha hac hc hstep hx hz ht hb).trans
        (add_le_add_right (max_le_max le_rfl (by linarith)) _))
  rw [show u + v + w - (1 + Y) = u + v + w - 1 - Y by ring] at h
  linarith

end Erdos361.Row6
