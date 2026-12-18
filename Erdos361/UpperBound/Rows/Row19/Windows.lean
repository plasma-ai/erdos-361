module

public import Erdos361.UpperBound.General.HalfWord
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Anchors.HalfFullTail
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exceptional quotient orders of the half-word window caps

The half-word cap bounds two window masses by the rank of their quotient labels. At an
order where the rank allows more than the target cap, a mass above the cap leaves less than
one fiber of holes, so the two zero fibers are more than half full and the zero label has a
tail. -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.Row19

/-- A pair of quotient label sets of rank `k` that the half-word cap at order `e` allows, for
`m` copies of each set and a target divisible by `d`. -/
def HalfWordPair (e m d k : ℕ) : Prop :=
  ∃ n : ℕ, d ∣ n ∧ ¬ e ∣ n ∧ ∃ U V : Finset (ZMod e),
    0 ∈ U ∧ U ⊆ V ∧ (n : ZMod e) ∉ ((∑ _ : Fin m, U) + ∑ _ : Fin m, V) +
      ((∑ _ : Fin m, U) + ∑ _ : Fin m, V) ∧
    1 + m * (k - 2) ≤ ((∑ _ : Fin m, U) + ∑ _ : Fin m, V).card ∧
    2 * ((∑ _ : Fin m, U) + ∑ _ : Fin m, V).card + halfWordFixedPointCorrection e n ≤ e ∧
    U.card + V.card = k

/-- The rank of an allowed pair is at least two and obeys the half-word cap. -/
theorem HalfWordPair.bound {e m d k : ℕ} (h : HalfWordPair e m d k) :
    ∃ n : ℕ, d ∣ n ∧ ¬ e ∣ n ∧ 2 ≤ k ∧
      2 + 2 * m * (k - 2) + halfWordFixedPointCorrection e n ≤ e := by
  obtain ⟨n, hd, he, U, V, h0, hUV, -, hlow, hup, hk⟩ := h
  have hU := Finset.card_pos.mpr ⟨0, h0⟩
  have hV := Finset.card_pos.mpr ⟨0, hUV h0⟩
  refine ⟨n, hd, he, by omega, ?_⟩
  have := Nat.mul_le_mul_left 2 hlow
  rw [Nat.mul_add, ← Nat.mul_assoc] at this
  omega

/-- **Finite half-word dichotomy.** The doubled half-word at two cutoffs passes to an order
`e` with an allowed pair of rank `k`. The two windows hold at most `k` label periods, and
their two zero fibers hold all but `k - 2` periods of the window members. Equal cutoffs give
an even rank. -/
theorem halfWordWindow_fibers {S : AddSubmonoid ℕ} {n x U V m d : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hd : d ∣ n) (hm : 0 < m) (hUV : U ≤ V)
    (hbudget : (2 * m) * (U + V) + 1 ≤ n + x) :
    ∃ e k : ℕ, 0 < e ∧ e ∣ x ∧ HalfWordPair e m d k ∧ (U = V → Even k) ∧
      (rowResidues S x U).card + (rowResidues S x V).card ≤ k * (x / e) ∧
      (rowResidues S x U).card + (rowResidues S x V).card + 2 * (x / e) ≤
        (windowFiber S x e U 0).card + (windowFiber S x e V 0).card + k * (x / e) := by
  classical
  obtain ⟨e, he, hex, hen, h0, hsub, hmiss, hlow, hup, -, hUc, hVc⟩ :=
    halfWordWindowCap hxS hx hn hm hUV hbudget
  let π : ZMod x → ZMod e := ZMod.cast
  let U' := (rowResidues S x U).image π
  let V' := (rowResidues S x V).image π
  have hfiber {T : ℕ} {W : Finset (ZMod e)} (hW : W = (rowResidues S x T).image π)
      (hW0 : 0 ∈ W) :
      (rowResidues S x T).card + x / e ≤ (windowFiber S x e T 0).card + W.card * (x / e) := by
    have hsum := Shared.sum_card_windowFiber (T := T) hxS hx hex
    rw [← hW, ← Finset.add_sum_erase _ _ hW0] at hsum
    have hrest : ∑ α ∈ W.erase 0, (windowFiber S x e T α).card ≤ (W.erase 0).card * (x / e) := by
      simpa using Finset.sum_le_card_nsmul _ _ _ fun α _ =>
        Shared.card_windowFiber_le_div he hex T α
    have hcard := Finset.card_erase_add_one hW0
    rw [← hcard, Nat.add_mul, one_mul]
    omega
  have hU := hfiber (W := U') rfl h0
  have hV := hfiber (W := V') rfl (hsub h0)
  refine ⟨e, U'.card + V'.card, he, hex, ⟨n, hd, hen, U', V', h0, hsub, hmiss, hlow, hup, rfl⟩,
    fun h => ⟨U'.card, by simp only [U', V', h]⟩, ?_, ?_⟩
  · rw [Nat.add_mul]
    exact Nat.add_le_add hUc hVc
  · rw [Nat.add_mul]
    omega

/-- Two zero fibers with fewer than `p/q < 1/2` label periods of combined holes fill their sum
label from the cutoff `T₁ + T₂ - (2 - p/q) x`, with `2 e` for lattice rounding. -/
theorem mem_of_filled_windowHoles {S : AddSubmonoid ℕ} {x e T₁ T₂ z p q : ℕ}
    {α β : ZMod e} (hx : x ∈ S) (hx0 : 0 < x) (he : 0 < e) (hex : e ∣ x) (hpq : 2 * p < q)
    (hholes : q * (windowHoles S x e T₁ α + windowHoles S x e T₂ β) ≤ p * (x / e))
    (hz : (z : ZMod e) = α + β)
    (hzbound : (T₁ : ℝ) + T₂ - (2 - p / q) * (x : ℝ) + 2 * (e : ℝ) ≤ z) : z ∈ S := by
  let d₁ := windowHoles S x e T₁ α
  let d₂ := windowHoles S x e T₂ β
  have hφ : e * (x / e) = x := Nat.mul_div_cancel' hex
  have hφ0 : 0 < x / e := Nat.div_pos (Nat.le_of_dvd hx0 hex) he
  have hbudget : 2 * (d₁ + d₂) + 1 ≤ x / e := by
    by_contra! h
    have h₁ : q * (x / e) ≤ q * (2 * (d₁ + d₂)) := Nat.mul_le_mul_left q (by omega)
    have h₂ : 2 * p * (x / e) < q * (x / e) := Nat.mul_lt_mul_of_pos_right hpq hφ0
    rw [Nat.mul_assoc] at h₂
    rw [Nat.mul_left_comm] at h₁
    change q * (d₁ + d₂) ≤ p * (x / e) at hholes
    omega
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hφR : (e : ℝ) * (x / e : ℕ) = x := by exact_mod_cast hφ
  have hholesR : (q : ℝ) * ((d₁ : ℝ) + d₂) ≤ p * (x / e : ℕ) := by
    exact_mod_cast hholes
  have hwidth : (e : ℝ) * ((d₁ : ℝ) + d₂) ≤ p / q * (x : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    have hmul := mul_le_mul_of_nonneg_left hholesR (Nat.cast_nonneg (α := ℝ) e)
    nlinarith only [hmul, hφR]
  obtain ⟨w₁, hw₁⟩ := Shared.exists_windowStart he T₁ x α
  obtain ⟨w₂, hw₂⟩ := Shared.exists_windowStart he T₂ x β
  have hw₁R : (w₁ : ℝ) ≤ (T₁ : ℝ) - x + e := by exact_mod_cast hw₁.2.2
  have hw₂R : (w₂ : ℝ) ≤ (T₂ : ℝ) - x + e := by exact_mod_cast hw₂.2.2
  have hbelow : w₁ + w₂ + e * ((d₁ : ℤ) + d₂) ≤ z := by
    exact_mod_cast (show (w₁ : ℝ) + w₂ + e * ((d₁ : ℝ) + d₂) ≤ z by
      linarith only [hw₁R, hw₂R, hwidth, hzbound])
  refine Shared.filledTails S x e 2 ![T₁, T₂] ![α, β] ![w₁, w₂] hx he hex (Or.inl rfl)
    ?_ ?_ z ?_ ?_
  · intro i
    fin_cases i
    · exact hw₁
    · exact hw₂
  · simpa [Fin.sum_univ_two, d₁, d₂] using hbudget
  · simpa [Fin.sum_univ_two] using hz
  · simpa [Fin.sum_univ_two, d₁, d₂] using hbelow

/-- The limiting form: eventual hole bounds give a tail from `t + u - (2 - p/q) a`. -/
theorem labelTail_of_filled_windowHoles {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T₁ T₂ : ℕ → ℕ} {a t u : ℝ} {e p q : ℕ} {α β : ZMod e} (hl : l ≤ atTop)
    (hx : ∀ᶠ n in l, 0 < x n ∧ x n ∈ S n) (he : 0 < e) (hpq : 2 * p < q)
    (hxlim : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a))
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) l (𝓝 t))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) l (𝓝 u))
    (hfibers : ∀ᶠ n in l, e ∣ x n ∧ q * (windowHoles (S n) (x n) e (T₁ n) α +
      windowHoles (S n) (x n) e (T₂ n) β) ≤ p * (x n / e)) :
    LabelTail l S e (α + β) (t + u - (2 - p / q) * a) := by
  let H := fun n => (T₁ n : ℝ) + T₂ n - (2 - p / q) * (x n : ℝ) + 2 * (e : ℝ)
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (2 * (e : ℝ))).mono_left hl
  have hlim : Tendsto (fun n => H n / n) l (𝓝 (t + u - (2 - p / q) * a)) := by
    have h' := ((hT₁.add hT₂).sub (hxlim.const_mul (2 - (p : ℝ) / q))).add herr
    convert h' using 1
    · funext n
      dsimp [H]
      ring
    · ring
  intro ε hε
  have hnear := hlim.eventually (gt_mem_nhds (show
    t + u - (2 - p / q) * a < t + u - (2 - p / q) * a + ε by linarith))
  filter_upwards [hnear, hx, hfibers, hl (eventually_gt_atTop 0)] with n
    hnlim ⟨hnx, hnxS⟩ ⟨hdiv, hholes⟩ hn
  intro z hz hzbound
  have hcut : H n / n < t + u - (2 - p / q) * a + ε := hnlim
  have hbound := (div_lt_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp hcut
  exact mem_of_filled_windowHoles hnxS hnx he hdiv hpq hholes hz (hbound.le.trans hzbound)

/-- The profile argument for given trims of the two cutoffs. -/
private theorem windowMass_pair_le_of_trims {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u v C : ℝ} {m d : ℕ} {E F : Finset ℕ} {p q : ℕ → ℕ} {T₁ T₂ : ℕ → ℕ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hd : ∀ᶠ n in U, d ∣ n) (hm : 0 < m)
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 u))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 v)) (hT : ∀ n, T₁ n ≤ T₂ n)
    (htrim : ∀ᶠ n in U, (2 * m) * (T₁ n + T₂ n) + 1 ≤ n + leastPositive (S n))
    (hsame : u = v → ∀ n, T₁ n = T₂ n) (hpq : ∀ e ∈ F, 2 * p e < q e)
    (hcases : ∀ e k : ℕ, 0 < e → HalfWordPair e m d k → (u = v → Even k) →
      (k : ℝ) ≤ C * e ∨ ((k : ℝ) - 1 ≤ C * e ∧ e ∈ E) ∨
        (e ∈ F ∧ q e * ((k : ℝ) - C * e) ≤ p e))
    (hguard : ∀ e ∈ E, LabelTail U S e 0 (u + v - a) → False)
    (hfilled : ∀ e ∈ F, LabelTail U S e 0 (u + v - (2 - p e / q e) * a) → False) :
    windowMass P a u + windowMass P a v ≤ a * C := by
  by_contra! hmass
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hR₁ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₁ u hT₁
  have hR₂ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₂ v hT₂
  have hgap : ∀ᶠ n in U, 0 < ((rowResidues (S n) (x n) (T₁ n)).card : ℝ) / n +
      ((rowResidues (S n) (x n) (T₂ n)).card : ℝ) / n - (x n : ℝ) / n * C :=
    ((hR₁.add hR₂).sub (hx.tendsto.mul tendsto_const_nhds)).eventually
      (lt_mem_nhds (by linarith))
  have hx₀ : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hfull : ∀ᶠ n in U, (∃ e ∈ E, 0 < e ∧ e ∣ x n ∧
      x n / e < (windowFiber (S n) (x n) e (T₁ n) 0).card +
        (windowFiber (S n) (x n) e (T₂ n) 0).card) ∨
      ∃ e ∈ F, 0 < e ∧ e ∣ x n ∧ q e * (windowHoles (S n) (x n) e (T₁ n) 0 +
        windowHoles (S n) (x n) e (T₂ n) 0) ≤ p e * (x n / e) := by
    filter_upwards [hgap, htrim, hP.omits, hx.mem, hd, hx₀, hP.le_atTop (eventually_gt_atTop 0)]
      with n hn htn hno hxn hdn hxn₀ hn₀
    obtain ⟨e, k, he, hex, hpair, heven, hcap, hzero⟩ :=
      halfWordWindow_fibers hxn hxn₀ hno hdn hm (hT n) htn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hq : ((x n / e : ℕ) : ℝ) * e = x n := by
      exact_mod_cast Nat.div_mul_cancel hex
    have hq₀ : (0 : ℝ) ≤ (x n / e : ℕ) := Nat.cast_nonneg _
    have hstrict : (x n : ℝ) * C < (rowResidues (S n) (x n) (T₁ n)).card +
        (rowResidues (S n) (x n) (T₂ n)).card := by
      rw [← add_div, div_mul_eq_mul_div, sub_pos, div_lt_div_iff_of_pos_right hn'] at hn
      exact hn
    have hzero' : ((rowResidues (S n) (x n) (T₁ n)).card : ℝ) +
        (rowResidues (S n) (x n) (T₂ n)).card + 2 * (x n / e : ℕ) ≤
          (windowFiber (S n) (x n) e (T₁ n) 0).card +
            (windowFiber (S n) (x n) e (T₂ n) 0).card + k * (x n / e : ℕ) := by
      exact_mod_cast hzero
    have hCx : C * e * (x n / e : ℕ) = x n * C := by
      rw [← hq]
      ring
    rcases hcases e k he hpair (fun h => heven (hsame h n)) with hk | ⟨hk, hE⟩ | ⟨hF, hk⟩
    · have hcap' : ((rowResidues (S n) (x n) (T₁ n)).card : ℝ) +
          (rowResidues (S n) (x n) (T₂ n)).card ≤ k * (x n / e : ℕ) := by
        exact_mod_cast hcap
      have := mul_le_mul_of_nonneg_right hk hq₀
      linarith
    · refine Or.inl ⟨e, hE, he, hex, ?_⟩
      have := mul_le_mul_of_nonneg_right hk hq₀
      have hlt : ((x n / e : ℕ) : ℝ) < (windowFiber (S n) (x n) e (T₁ n) 0).card +
          (windowFiber (S n) (x n) e (T₂ n) 0).card := by
        rw [sub_mul, one_mul] at this
        linarith
      exact_mod_cast hlt
    · refine Or.inr ⟨e, hF, he, hex, ?_⟩
      have hle₁ := Shared.card_windowFiber_le_div (S := S n) he hex (T₁ n) 0
      have hle₂ := Shared.card_windowFiber_le_div (S := S n) he hex (T₂ n) 0
      have hholes : ((windowHoles (S n) (x n) e (T₁ n) 0 + windowHoles (S n) (x n) e (T₂ n) 0 :
          ℕ) : ℝ) = 2 * (x n / e : ℕ) - ((windowFiber (S n) (x n) e (T₁ n) 0).card +
            (windowFiber (S n) (x n) e (T₂ n) 0).card) := by
        simp only [windowHoles]
        push_cast [Nat.cast_sub hle₁, Nat.cast_sub hle₂]
        ring
      have hfew : ((windowHoles (S n) (x n) e (T₁ n) 0 + windowHoles (S n) (x n) e (T₂ n) 0 :
          ℕ) : ℝ) ≤ ((k : ℝ) - C * e) * (x n / e : ℕ) := by
        rw [hholes, sub_mul, hCx]
        linarith
      have hlt : (q e : ℝ) * ((windowHoles (S n) (x n) e (T₁ n) 0 +
          windowHoles (S n) (x n) e (T₂ n) 0 : ℕ) : ℝ) ≤ p e * (x n / e : ℕ) := by
        calc (q e : ℝ) * ((windowHoles (S n) (x n) e (T₁ n) 0 +
              windowHoles (S n) (x n) e (T₂ n) 0 : ℕ) : ℝ)
            ≤ q e * (((k : ℝ) - C * e) * (x n / e : ℕ)) :=
              mul_le_mul_of_nonneg_left hfew (Nat.cast_nonneg _)
          _ = q e * ((k : ℝ) - C * e) * (x n / e : ℕ) := by ring
          _ ≤ p e * (x n / e : ℕ) := mul_le_mul_of_nonneg_right hk hq₀
      exact_mod_cast hlt
  rcases Ultrafilter.eventually_or.mp hfull with hE' | hF'
  · obtain ⟨e, hE, he⟩ := (Ultrafilter.eventually_exists_mem_iff E.finite_toSet).mp hE'
    obtain ⟨n, hn⟩ := he.exists
    have htail := Anchors.labelTail_of_halfFull_windowFibers (α := 0) (β := 0) hP.le_atTop
      (by filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩) hn.1 hx.tendsto hT₁ hT₂
      (by filter_upwards [he] with n hn using hn.2)
    rw [add_zero] at htail
    exact hguard e hE htail
  · obtain ⟨e, hF, he⟩ := (Ultrafilter.eventually_exists_mem_iff F.finite_toSet).mp hF'
    obtain ⟨n, hn⟩ := he.exists
    have htail := labelTail_of_filled_windowHoles (α := 0) (β := 0) hP.le_atTop
      (by filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩) hn.1 (hpq e hF) hx.tendsto
      hT₁ hT₂ (by filter_upwards [he] with n hn using hn.2)
    rw [add_zero] at htail
    exact hfilled e hF htail

/-- **Exceptional windows along a profile.** Let every allowed pair of rank `k` at order `e`
fit the cap `C`, or leave less than one fiber of holes at an order of `E`, or leave at most
`p e / q e < 1/2` fibers of holes at an order of `F`; equal cutoffs allow only even ranks. If
no order of `E` has a zero-label tail from `u + v - a`, and no order of `F` one from
`u + v - (2 - p e / q e) a`, the two window masses fit the cap. -/
theorem windowMass_pair_le_of_filled {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u v C : ℝ} {m d : ℕ} {E F : Finset ℕ} {p q : ℕ → ℕ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hd : ∀ᶠ n in U, d ∣ n) (hm : 0 < m)
    (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : (2 * (m : ℝ)) * (u + v) ≤ 1 + a)
    (hpq : ∀ e ∈ F, 2 * p e < q e)
    (hcases : ∀ e k : ℕ, 0 < e → HalfWordPair e m d k → (u = v → Even k) →
      (k : ℝ) ≤ C * e ∨ ((k : ℝ) - 1 ≤ C * e ∧ e ∈ E) ∨
        (e ∈ F ∧ q e * ((k : ℝ) - C * e) ≤ p e))
    (hguard : ∀ e ∈ E, LabelTail U S e 0 (u + v - a) → False)
    (hfilled : ∀ e ∈ F, LabelTail U S e 0 (u + v - (2 - p e / q e) * a) → False) :
    windowMass P a u + windowMass P a v ≤ a * C := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hT, htrim⟩ :=
    exists_halfWordTrim hP (leastPositive_actualPeriod hP ha) hm hu huv hbudget
  by_cases hsame : u = v
  · subst hsame
    refine windowMass_pair_le_of_trims hP ha hd hm hT₁ hT₁ (fun _ => le_rfl) ?_
      (fun _ _ => rfl) hpq hcases hguard hfilled
    filter_upwards [htrim] with n hn
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (hT n) _)) 1) hn
  · exact windowMass_pair_le_of_trims hP ha hd hm hT₁ hT₂ hT htrim (fun h => absurd h hsame)
      hpq hcases hguard hfilled

/-- **Exceptional windows along a profile.** Let every allowed pair of rank `k` at order `e`
either fit the cap `C` or leave less than one fiber of holes at an order of `E`; equal cutoffs
allow only even ranks. If no order of `E` has a zero-label tail from `u + v - a`, the two
window masses fit the cap. -/
theorem windowMass_pair_le_of_guards {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u v C : ℝ} {m d : ℕ} {E : Finset ℕ} (hP : StandingProfile U S P a)
    (ha : 0 < a) (hd : ∀ᶠ n in U, d ∣ n) (hm : 0 < m) (hu : 0 ≤ u) (huv : u ≤ v)
    (hbudget : (2 * (m : ℝ)) * (u + v) ≤ 1 + a)
    (hcases : ∀ e k : ℕ, 0 < e → HalfWordPair e m d k → (u = v → Even k) →
      (k : ℝ) ≤ C * e ∨ ((k : ℝ) - 1 ≤ C * e ∧ e ∈ E))
    (hguard : ∀ e ∈ E, LabelTail U S e 0 (u + v - a) → False) :
    windowMass P a u + windowMass P a v ≤ a * C :=
  windowMass_pair_le_of_filled (F := ∅) (p := fun _ => 0) (q := fun _ => 1) hP ha hd hm hu huv
    hbudget (by simp) (fun e k he hpair heven => (hcases e k he hpair heven).elim Or.inl
      (fun h => Or.inr (Or.inl h))) hguard (by simp)

end Erdos361.Row19
