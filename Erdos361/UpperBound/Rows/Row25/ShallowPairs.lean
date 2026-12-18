module

public import Erdos361.UpperBound.Rows.Row19.Windows
import Erdos361.UpperBound.Anchors.HalfFullTail
import Erdos361.UpperBound.General.HalfWord
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Exceptional windows with a half-full shorter fiber

The half-word dichotomy of row 19 (`Row19.windowMass_pair_le_of_guards`) with one more kind of
exceptional order. At an order where an allowed pair exceeds the cap `C` by at most half a
label period, `2 (k - C e) ≤ 1`, a mass above the cap leaves the zero fiber of the shorter
window more than half full, so the zero label has a tail from twice the shorter cutoff less
the scale. Row 25 uses it at orders 19 and 23 of the paired range, where the combined fibers
would need a tail height above the guarded `1/5`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row25

open Row19 (HalfWordPair halfWordWindow_fibers)

/-- The profile argument for given trims of the two cutoffs. -/
private theorem windowMass_pair_le_of_trims {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u v C : ℝ} {m d : ℕ} {E G : Finset ℕ} {T₁ T₂ : ℕ → ℕ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hd : ∀ᶠ n in U, d ∣ n) (hm : 0 < m)
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 u))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 v)) (hT : ∀ n, T₁ n ≤ T₂ n)
    (htrim : ∀ᶠ n in U, (2 * m) * (T₁ n + T₂ n) + 1 ≤ n + leastPositive (S n))
    (hsame : u = v → ∀ n, T₁ n = T₂ n)
    (hcases : ∀ e k : ℕ, 0 < e → HalfWordPair e m d k → (u = v → Even k) →
      (k : ℝ) ≤ C * e ∨ ((k : ℝ) - 1 ≤ C * e ∧ e ∈ E) ∨ (2 * ((k : ℝ) - C * e) ≤ 1 ∧ e ∈ G))
    (hguard : ∀ e ∈ E, LabelTail U S e 0 (u + v - a) → False)
    (hhalf : ∀ e ∈ G, LabelTail U S e 0 (u + u - a) → False) :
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
      ∃ e ∈ G, 0 < e ∧ e ∣ x n ∧ x n / e < (windowFiber (S n) (x n) e (T₁ n) 0).card +
        (windowFiber (S n) (x n) e (T₁ n) 0).card := by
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
    rcases hcases e k he hpair (fun h => heven (hsame h n)) with hk | ⟨hk, hE⟩ | ⟨hk, hG⟩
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
    · -- The longer window's fiber holds at most one period, so the shorter one is over half full.
      refine Or.inr ⟨e, hG, he, hex, ?_⟩
      have hle₂ : ((windowFiber (S n) (x n) e (T₂ n) 0).card : ℝ) ≤ (x n / e : ℕ) := by
        exact_mod_cast Shared.card_windowFiber_le_div (S := S n) he hex (T₂ n) 0
      have := mul_le_mul_of_nonneg_right hk hq₀
      have hlt : ((x n / e : ℕ) : ℝ) < (windowFiber (S n) (x n) e (T₁ n) 0).card +
          (windowFiber (S n) (x n) e (T₁ n) 0).card := by
        linarith
      exact_mod_cast hlt
  rcases Ultrafilter.eventually_or.mp hfull with hE' | hG'
  · obtain ⟨e, hE, he⟩ := (Ultrafilter.eventually_exists_mem_iff E.finite_toSet).mp hE'
    obtain ⟨n, hn⟩ := he.exists
    have htail := Anchors.labelTail_of_halfFull_windowFibers (α := 0) (β := 0) hP.le_atTop
      (by filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩) hn.1 hx.tendsto hT₁ hT₂
      (by filter_upwards [he] with n hn using hn.2)
    rw [add_zero] at htail
    exact hguard e hE htail
  · obtain ⟨e, hG, he⟩ := (Ultrafilter.eventually_exists_mem_iff G.finite_toSet).mp hG'
    obtain ⟨n, hn⟩ := he.exists
    have htail := Anchors.labelTail_of_halfFull_windowFibers (α := 0) (β := 0) hP.le_atTop
      (by filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩) hn.1 hx.tendsto hT₁ hT₁
      (by filter_upwards [he] with n hn using hn.2)
    rw [add_zero] at htail
    exact hhalf e hG htail

/-- **Exceptional windows with half-full fibers.** Let every allowed pair of rank `k` at
order `e` fit the cap `C`, or leave less than one fiber of holes at an order of `E`, or exceed
the cap by at most half a label period at an order of `G`; equal cutoffs allow only even
ranks. If no order of `E` has a zero-label tail from `u + v - a`, and no order of `G` one from
`2u - a`, the two window masses fit the cap. -/
theorem windowMass_pair_le_of_halves {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u v C : ℝ} {m d : ℕ} {E G : Finset ℕ} (hP : StandingProfile U S P a)
    (ha : 0 < a) (hd : ∀ᶠ n in U, d ∣ n) (hm : 0 < m) (hu : 0 ≤ u) (huv : u ≤ v)
    (hbudget : (2 * (m : ℝ)) * (u + v) ≤ 1 + a)
    (hcases : ∀ e k : ℕ, 0 < e → HalfWordPair e m d k → (u = v → Even k) →
      (k : ℝ) ≤ C * e ∨ ((k : ℝ) - 1 ≤ C * e ∧ e ∈ E) ∨ (2 * ((k : ℝ) - C * e) ≤ 1 ∧ e ∈ G))
    (hguard : ∀ e ∈ E, LabelTail U S e 0 (u + v - a) → False)
    (hhalf : ∀ e ∈ G, LabelTail U S e 0 (u + u - a) → False) :
    windowMass P a u + windowMass P a v ≤ a * C := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hT, htrim⟩ :=
    exists_halfWordTrim hP (leastPositive_actualPeriod hP ha) hm hu huv hbudget
  by_cases hsame : u = v
  · subst hsame
    refine windowMass_pair_le_of_trims hP ha hd hm hT₁ hT₁ (fun _ => le_rfl) ?_
      (fun _ _ => rfl) hcases hguard hhalf
    filter_upwards [htrim] with n hn
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (hT n) _)) 1) hn
  · exact windowMass_pair_le_of_trims hP ha hd hm hT₁ hT₂ hT htrim (fun h => absurd h hsame)
      hcases hguard hhalf

end Erdos361.Row25
