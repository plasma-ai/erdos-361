module

public import Erdos361.Exact.FifthProfileTopsAperiodicStrip
public import Erdos361.UpperBound.Outer.LowBands.Band5Aperiodic
import Erdos361.UpperBound.Outer.LowBands.Band5CoarseRows
import Erdos361.Exact.FifthsStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Saturation of the zero class in the shifted comparison -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal.FifthAperiodic

open Certificates.Band5Onset (u fiber Completes)
open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {d b : ℕ} [NeZero d] {μ z : ZMod d → ℝ} {σ : ZMod d ≃+ ZMod d}
    {A : Finset (ZMod d)} {c : ZMod d}

/-- A full zero class has density at least one in d at every smaller scale. -/
theorem zero_lt (D : FifthProfileData U S P a s) (hL : LabelProfile U S u d μ z)
    (hfull : a = 0 → (∀ t : ℝ, 0 ≤ t → t ≤ u → t / d ≤ P t) → False) :
    μ 0 < u := by
  by_contra! h
  have he : μ 0 = u := le_antisymm ((labelMass_le_width (NeZero.pos d) D.hP
    (by norm_num [u]) hL 0).trans (max_le (by norm_num [u]) (by linarith [D.ha]))) h
  apply hfull (full_zero_label_at D.hP D.hx D.ha (by norm_num [u]) hL he (le_refl (0 : ℝ))).1
  intro t ht _
  obtain ⟨ν, w, hK, ht'⟩ :=
    (full_zero_label_at D.hP D.hx D.ha (by norm_num [u]) hL he ht).2
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos d)), mul_comm, ← sum_labelMass D.hP.toIsProfile hK, ← ht']
  exact Finset.single_le_sum (fun r _ => labelMass_nonneg hK r) (Finset.mem_univ _)

private theorem completes_word (hσ : σ c = b) {j : ℕ}
    (hc : Completes d b (band5Labels A σ) 0 j) :
    WordSum A 3 (c - σ.symm (j : ZMod d)) := by
  obtain ⟨v, hv, w, hw, g, hg, heq⟩ := hc
  refine ⟨[σ.symm (v : ZMod d), σ.symm (w : ZMod d), σ.symm (g : ZMod d)], by simp, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_band5Labels.mp hv).2
    · exact (mem_band5Labels.mp hw).2
    · exact (mem_band5Labels.mp hg).2
  · apply σ.injective
    simp only [List.sum_cons, List.sum_nil, add_zero, map_add, map_sub, AddEquiv.apply_symm_apply, hσ]
    have hcast := congrArg (fun j : ℕ => (j : ZMod d)) heq
    rw [ZMod.natCast_mod] at hcast
    push_cast at hcast
    rw [eq_sub_iff_add_eq]
    convert hcast using 1
    ring

/-- An equality on a pair containing zero either fills the pair at every
smaller cutoff or fills half the zero class there, with a three-letter target. -/
theorem pair_lt (D : FifthProfileData U S P a s) (hσ : σ c = b)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = c)
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n))
    (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊u * n⌋₊ = A)
    (hL : LabelProfile U S u d μ z)
    (hfull : a = 0 → (∀ t : ℝ, 0 ≤ t → t ≤ u → t / d ≤ P t) → False)
    (hhalf : a = 0 → (∀ᶠ n : ℕ in U, WordSum (rowResidues (S n) d ⌊u * n⌋₊) 3 (n : ZMod d)) →
      (∀ t : ℝ, 0 ≤ t → t ≤ u → ∀ ν w : ZMod d → ℝ,
        LabelProfile U S t d ν w → t / 2 ≤ ν 0) → False)
    (j : ℕ) (hcomp : Completes d b (band5Labels A σ) 0 j) :
    μ 0 + μ (σ.symm (j : ZMod d)) < u := by
  classical
  by_contra! hs
  let i := σ.symm (j : ZMod d)
  have hw : ∀ᶠ n : ℕ in U, WordSum A 3 ((n : ZMod d) - i) := by
    filter_upwards [hb] with n hn
    rw [hn]
    exact completes_word hσ hcomp
  obtain ⟨ha, hsmall⟩ := fifth_profile_tops_pair D hdvd hA hL i hw hs
  by_cases hi : i = 0
  · apply hhalf ha
    · filter_upwards [hw, hA] with n hn hAn
      simpa only [hi, sub_zero, hAn] using hn
    intro t ht htu ν w hK
    have h := hsmall t ht htu ν w hK
    rw [hi] at h
    linarith only [h]
  apply hfull ha
  intro t ht htu
  obtain ⟨ν, w, hK⟩ := exists_labelProfile (S := S) U ht d
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, 0} : Finset (ZMod d))) (fun r _ _ => labelMass_nonneg hK r)
  rw [Finset.sum_insert (by simpa using hi), Finset.sum_singleton,
    sum_labelMass D.hP.toIsProfile hK] at hsum
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos d)), mul_comm]
  linarith only [hsum, hsmall t ht htu ν w hK]

/-- On a proper missing quotient, equality at half mass already gives
density at least one in d at all smaller scales. -/
theorem coarse_lt (D : FifthProfileData U S P a s) (hσ : σ c = b)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = c)
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n))
    (hL : LabelProfile U S u d μ z)
    (hfull : a = 0 → (∀ t : ℝ, 0 ≤ t → t ≤ u → t / d ≤ P t) → False)
    (hsparse : ∀ e : ℕ, 0 < e → e < d → ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) → ¬ e ∣ n →
      ∀ q : ZMod e, 2 * (windowFiber (S n) (leastPositive (S n)) e ⌊u * n⌋₊ q).card ≤
        leastPositive (S n) / e)
    (e : ℕ) (he : 2 ≤ e) (he' : e < d) (hed : e ∣ d) (hbe : b % e ≠ 0) :
    ((fiber (band5Labels A σ) e 0).map fun j : ℕ => μ (σ.symm (j : ZMod d))).sum <
      (↑(d / e) : ℝ) * (u / 2) := by
  classical
  by_contra! hs
  have he₀ : 0 < e := by omega
  let : NeZero e := ⟨he₀.ne'⟩
  obtain ⟨ν, w, hK⟩ := exists_labelProfile (S := S) U (show 0 ≤ u by norm_num [u]) e
  have hmass := hs.trans (band5_normalized_coarse_mass_le hed σ (labelMass_nonneg hL))
  rw [Nat.cast_div hed (by positivity : (e : ℝ) ≠ 0), Nat.cast_zero, map_zero, ZMod.cast_zero,
    band5_sum_labelMass_cast hed hL hK] at hmass
  have hhalf := le_of_mul_le_mul_left hmass
    (div_pos (Nat.cast_pos.mpr (NeZero.pos d)) (Nat.cast_pos.mpr he₀))
  have hedx := hdvd.mono fun _ h => hed.trans h
  obtain ⟨ha, hsmall⟩ := fifth_profile_tops_pair_capacity D hedx hK 0 (by
    filter_upwards [hedx, hb, hsparse e he₀ he'] with n hn hnb hf
    have h := hf hn (band5_not_dvd_of_normalized_target hed σ
      ((congrArg σ hnb).trans hσ) hbe) 0
    rw [two_mul] at h
    exact h) (by change u ≤ ν 0 + ν 0; linarith only [hhalf])
  apply hfull ha
  intro t ht htu
  obtain ⟨ρ, κ, hJ⟩ := exists_labelProfile (S := S) U ht e
  have hsum : ρ 0 ≤ (e : ℝ) * P t := by
    rw [← sum_labelMass D.hP.toIsProfile hJ]
    exact Finset.single_le_sum (fun r _ => labelMass_nonneg hJ r) (Finset.mem_univ _)
  have hle : 2 * (e : ℝ) ≤ d := by
    have h : 2 * e ≤ d := by
      obtain ⟨k, hk⟩ := hed
      have hk' : 2 ≤ k := by
        by_contra! h
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp at hk <;> omega
      rw [hk, mul_comm]
      exact Nat.mul_le_mul_left _ hk'
    exact_mod_cast h
  have hpt : 0 ≤ P t := nonneg_of_mul_nonneg_right
    ((labelMass_nonneg hJ 0).trans hsum) (by positivity)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos d)), mul_comm]
  linarith only [hsum, hsmall t ht htu ρ κ hJ, mul_le_mul_of_nonneg_right hle hpt]

end Erdos361.Reciprocal.FifthAperiodic
