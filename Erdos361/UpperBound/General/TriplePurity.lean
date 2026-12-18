module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Density bounds from a saturated triple at the minimum period -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- No triple in the budget `3s - q a` exceeds one period of mass. -/
def NoSaturatedTriple (P : ℝ → ℝ) (a s : ℝ) (q : ℕ) : Prop :=
  ∀ u v w : ℝ, a ≤ u → a ≤ v → a ≤ w → u + v + w ≤ 3 * s - q * a →
    windowMass P a u + windowMass P a v + windowMass P a w ≤ a

/-- A zone whose members share one class modulo `e` adds at most `1/e` of its length: if
eventually every member of `S n` in `(t₁ n, t₂ n]` has class `κ` modulo `e`, then
`e (P(t₂) - P(t₁)) ≤ t₂ - t₁`. -/
theorem mul_sub_le_of_class (hP : StandingProfile U S P a) {e : ℕ} (he : 1 ≤ e) {κ : ZMod e}
    {t₁ t₂ : ℝ} (ht : 0 ≤ t₁) (hts : t₁ ≤ t₂)
    (hcls : ∀ᶠ n in U, ∀ z ∈ S n, t₁ * n < z → (z : ℝ) ≤ t₂ * n → (z : ZMod e) = κ) :
    e * (P t₂ - P t₁) ≤ t₂ - t₁ := by
  classical
  have hl := hP.le_atTop
  have hfloor (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun n : ℕ => (⌊r * n⌋₊ : ℝ) / n) U (𝓝 r) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hr))
  have h1n := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl).const_mul
    ((e : ℝ) - 1)
  have hmass := (tendsto_const_nhds (x := (e : ℝ))).mul ((hP.tendsto t₂).sub (hP.tendsto t₁))
  have hsites := ((hfloor t₂ (ht.trans hts)).sub (hfloor t₁ ht)).add h1n
  have hle : e * (P t₂ - P t₁) ≤ t₂ - t₁ + ((e : ℝ) - 1) * 0 := by
    refine le_of_tendsto_of_tendsto hmass hsites ?_
    filter_upwards [hl (eventually_gt_atTop 0), hcls] with n hn hc
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hE : (⌊t₂ * n⌋₊ : ℝ) ≤ t₂ * n := Nat.floor_le (mul_nonneg (ht.trans hts) hnr.le)
    have hT : t₁ * n < ⌊t₁ * n⌋₊ + 1 := Nat.lt_floor_add_one _
    have hTE : ⌊t₁ * n⌋₊ ≤ ⌊t₂ * n⌋₊ := Nat.floor_le_floor (by nlinarith)
    let F := (Finset.Ioc ⌊t₁ * n⌋₊ ⌊t₂ * n⌋₊).filter (· ∈ S n)
    have hF {z : ℕ} (hz : z ∈ F) : ⌊t₁ * n⌋₊ < z ∧ z ≤ ⌊t₂ * n⌋₊ ∧ z ∈ S n := by
      simpa only [F, Finset.mem_filter, Finset.mem_Ioc, and_assoc] using hz
    have hκ {z : ℕ} (hz : z ∈ F) : (z : ZMod e) = κ := by
      obtain ⟨hzT, hzE, hzS⟩ := hF hz
      refine hc z hzS ?_ ?_
      · have : (⌊t₁ * n⌋₊ : ℝ) + 1 ≤ z := by exact_mod_cast hzT
        linarith
      · have : (z : ℝ) ≤ ⌊t₂ * n⌋₊ := by exact_mod_cast hzE
        linarith
    have hcard := mul_card_le_of_modEq (F := F) (A := (⌊t₁ * n⌋₊ : ℤ) + 1) (B := ⌊t₂ * n⌋₊)
      (e := e) (fun z hz => ⟨by have := (hF hz).1; omega, by exact_mod_cast (hF hz).2.1⟩)
      (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp ((hκ hz).trans (hκ hz').symm))
    rw [max_eq_right (by omega : (0 : ℤ) ≤ ⌊t₂ * n⌋₊ - ((⌊t₁ * n⌋₊ : ℤ) + 1) + (e : ℕ))] at hcard
    have hcardR := (Int.cast_le (R := ℝ)).mpr hcard
    push_cast at hcardR
    have hprefix := congrArg (fun k : ℕ => (k : ℝ)) (semigroupPrefixCard_eq_add (S n) hTE)
    push_cast at hprefix
    change (semigroupPrefixCard (S n) ⌊t₂ * n⌋₊ : ℝ) =
      semigroupPrefixCard (S n) ⌊t₁ * n⌋₊ + F.card at hprefix
    change (e : ℝ) * ((semigroupPrefixCard (S n) ⌊t₂ * n⌋₊ : ℝ) / n -
      (semigroupPrefixCard (S n) ⌊t₁ * n⌋₊ : ℝ) / n) ≤
        (⌊t₂ * n⌋₊ : ℝ) / n - (⌊t₁ * n⌋₊ : ℝ) / n + ((e : ℝ) - 1) * (1 / n)
    have h₁ : (e : ℝ) * ((semigroupPrefixCard (S n) ⌊t₂ * n⌋₊ : ℝ) / n -
        (semigroupPrefixCard (S n) ⌊t₁ * n⌋₊ : ℝ) / n) = e * F.card / n := by
      rw [hprefix]
      ring
    have h₂ : (⌊t₂ * n⌋₊ : ℝ) / n - (⌊t₁ * n⌋₊ : ℝ) / n + ((e : ℝ) - 1) * (1 / n) =
        ((⌊t₂ * n⌋₊ : ℝ) - ⌊t₁ * n⌋₊ + (e - 1)) / n := by ring
    rw [h₁, h₂, div_le_div_iff_of_pos_right hnr]
    linarith
  linarith

/-- **The density rows.** If a saturated triple of index `q` exists with `σ_q ≤ 1 + a`, then
below the purity height `H_q = 1 - 3s + (q + 2) a` the profile grows at density at most
`1/8`. -/
theorem dens_of_saturatedTriple (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 0 < a) {s : ℝ} {q : ℕ} (hsat : ¬ NoSaturatedTriple P a s q) (hσ : 3 * s - q * a ≤ 1 + a) {u v : ℝ}
    (hv : a ≤ v) (hvu : v ≤ u) (hu : u ≤ 1 - 3 * s + (q + 2) * a) :
    P u - P v ≤ (u - v) / 8 := by
  have hl := hP.le_atTop
  simp only [NoSaturatedTriple, not_forall, not_le] at hsat
  obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, hsum, hmass⟩ := hsat
  set t : Fin 3 → ℝ := ![t₁, t₂, t₃] with ht
  have hts : ∑ i, t i = t₁ + t₂ + t₃ := by simp [t, Fin.sum_univ_three]
  have htm : ∑ i, windowMass P a (t i) =
      windowMass P a t₁ + windowMass P a t₂ + windowMass P a t₃ := by
    simp [t, Fin.sum_univ_three]
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, hTlim, hTbud, hTmono, -⟩ := inwardTrim (U : Filter ℕ) S P _ a (fun n => n) 1 3
    t hP.toIsProfile hx hone (by linarith)
    (fun i => by fin_cases i <;> simp [ht] <;> linarith) (by rw [hts]; linarith)
  set δ := windowMass P a t₁ + windowMass P a t₂ + windowMass P a t₃ - a with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨e, b, A, θ, -, -, hθ, -, ⟨-, he8⟩, -, -, -, hpure⟩ := saturatedTriple U S P a _ a δ t
    T hP h420 hx hTlim hTbud (fun i j hij => Eventually.of_forall (hTmono i j hij))
    (by rw [htm, hδ]; ring) hδ0
  have he : (8 : ℝ) ≤ e := by exact_mod_cast he8
  have hgap : 0 < (e : ℝ) * δ := by positivity
  -- eventually the error is below the purity gap
  have hθ' : ∀ᶠ n : ℕ in U, θ n / n < e * δ := hθ.eventually (gt_mem_nhds hgap)
  -- the members of the zone are multiples of `e`
  have hcls : ∀ᶠ n in U, ∀ z ∈ S n, v * n < z → (z : ℝ) ≤ u * n → (z : ZMod e) = 0 := by
    filter_upwards [hpure, hθ', hl (eventually_gt_atTop 0)] with n hp hθn hn z hz _ hzu
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    by_contra hne
    have hu1 : u ≤ 1 := by nlinarith only [hu, h₁, h₂, h₃, hsum, ha]
    have hzn : z ≤ n := by
      have : (z : ℝ) ≤ n := hzu.trans (by nlinarith)
      exact_mod_cast this
    have hlt := hp z hz hzn hne
    rw [hts] at hlt
    rw [div_lt_iff₀ hnr] at hθn
    have hun : u * n ≤ (1 - (t₁ + t₂ + t₃) + 2 * a) * n :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hu, hsum]) hnr.le
    linarith
  have hmul := mul_sub_le_of_class hP (by omega : 1 ≤ e) (κ := 0) (ha.le.trans hv) hvu hcls
  rcases le_or_gt (P u - P v) 0 with hneg | hpos
  · linarith
  · have : 8 * (P u - P v) ≤ e * (P u - P v) := mul_le_mul_of_nonneg_right he hpos.le
    linarith

end Erdos361
