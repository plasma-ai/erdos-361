module

public import Erdos361.Exact.OuterProfileData
import Erdos361.Exact.RigidLevGrowth
import Erdos361.Exact.RigidLevNormalize
import Erdos361.Reciprocal.Definitions
import Erdos361.UpperBound.Outer.Band
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The gcd of a competitive prefix on an outer band -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- For a nontrivial gcd the normalized set is dense enough to
apply Lev's growth bound with slope L / (k + 1). If the gcd divides
the target, the resulting sumset would have too few holes. -/
private theorem outer_gcd_finite {n E k : ℕ} {S : AddSubmonoid ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hkn : k ≤ n) (hd : ∀ i : ℕ, 0 < i → i ≤ k + 1 → i ∣ n)
    (hn : n ∉ S) (hs : A ⊆ Finset.Icc 1 E) (ha : ∀ x ∈ A, x ∈ S)
    (hl : E + (k + 4) < (k + 4) * A.card) (hu : k * E < n) :
    A.gcd id = 1 ∨ (k + 2 ≤ A.gcd id ∧ A.gcd id ≤ k + 3 ∧ ¬ A.gcd id ∣ n) := by
  have htwo : 2 ≤ A.card := by
    by_contra! h
    have := Nat.mul_le_mul_left (k + 4) (show A.card ≤ 1 by omega)
    omega
  obtain ⟨d, L, B, hgd, hdpos, hcard, _, hE, hz, ht, hB, hg, hb, hscale, _⟩ :=
    rigid_lev_normalize hs htwo
  rw [← hgd]
  by_cases h1 : d = 1
  · exact Or.inl h1
  have hmax : d ≤ k + 3 := by
    by_contra! h
    have := Nat.mul_le_mul (show k + 4 ≤ d by omega) hcard
    omega
  have hnot : ¬ d ∣ n := by
    intro hdvd
    have hSB (x : ℕ) (hx : x ∈ B) : d * x ∈ S := by
      by_cases hx0 : x = 0
      · simp [hx0]
      exact ha _ (hscale x hx hx0)
    have hL : L ≤ (k + 1) * (B.card - 2) := by
      have h₁ := Nat.mul_le_mul_right L (show 2 ≤ d by omega)
      have h₂ := Nat.mul_le_mul_right (B.card - 2) (show k + 4 ≤ 2 * (k + 1) by omega)
      rw [Nat.mul_assoc] at h₂
      rw [show A.card = B.card - 2 + 1 by omega, Nat.mul_succ] at hl
      omega
    let x := (L : ℝ) / (k + 1)
    have hx : x ≤ (B.card : ℝ) - 2 := by
      rw [show x = (L : ℝ) / (k + 1) from rfl, div_le_iff₀ (by positivity), mul_comm]
      have h' := (Nat.cast_le (α := ℝ)).mpr hL
      rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ B.card),
        Nat.cast_ofNat] at h'
    have hxL : ((k : ℝ) + 1) * x = L := mul_div_cancel₀ _ (by positivity)
    obtain ⟨hgrowth, hfirst⟩ := rigid_lev_growth hz ht hB hg (by omega)
      (by omega : 2 ≤ k) hkn hx hxL.le
    rw [sub_mul, mul_assoc, hxL] at hgrowth
    have hsum : 2 * n * L + 4 ≤ 2 * (repeatedSumset B n).card + k * L := by
      exact_mod_cast (show 2 * (n : ℝ) * L + 4 ≤ 2 * (repeatedSumset B n).card + k * L by
        linarith only [hx, hfirst, hgrowth])
    have homit := rigid_lev_omission (J := n) hn hdvd hdpos hSB hB
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos hdpos (by omega)))
    have hmul := Nat.mul_le_mul_right d hsum
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (2 * n) L d, Nat.mul_assoc k L d,
      Nat.mul_comm L d] at hmul
    have := (Nat.mul_le_mul_left k hE).trans_lt hu
    omega
  exact Or.inr ⟨by_contra fun h => hnot (hd d hdpos (by omega)), hmax, hnot⟩

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {k : ℕ}

/-- A gcd missing the target must be the least nondivisor. The
multiples then have full density, and a prime modulus is excluded
by its strictly stronger two-class bound. -/
private theorem outer_gcd_shape (D : OuterProfileData U S P a s k)
    {q : ℕ} (hl : k + 2 ≤ q) (hu : q ≤ k + 3)
    (hg : ∀ᶠ n in U, (prefixMembers (S n) ⌊s * n⌋₊).gcd id = q)
    (hd : ∀ᶠ n : ℕ in U, ¬ q ∣ n) : OuterProfileShape U S P s k := by
  have hq : 0 < q := by omega
  let _ : NeZero q := ⟨hq.ne'⟩
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hs : 0 < s := (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).trans D.hl
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs.le q
  let A (n : ℕ) := prefixMembers (S n) ⌊s * n⌋₊
  have hlim : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 (P s)) := D.hP.tendsto s
  have heq : μ 0 = (q : ℝ) * P s := by
    apply tendsto_nhds_unique (hL.mass 0)
    apply (hlim.const_mul (q : ℝ)).congr'
    filter_upwards [hg] with n hn
    have hA : A n = labelMembers (S n) ⌊s * n⌋₊ q 0 := by
      ext z
      rw [mem_labelMembers]
      refine ⟨fun hz => ?_, fun ⟨hz, hz', hS, _⟩ => mem_prefixMembers.mpr ⟨⟨hz, hz'⟩, hS⟩⟩
      obtain ⟨⟨hz₀, hz'⟩, hS⟩ := mem_prefixMembers.mp hz
      refine ⟨hz₀, hz', hS, (ZMod.natCast_eq_zero_iff z q).mpr ?_⟩
      rw [← hn]
      exact Finset.gcd_dvd (f := id) hz
    simp only [hA, mul_div_assoc]
  have hw := (labelMass_le_width hq D.hP hs.le hL 0).trans
    (max_le hs.le (sub_le_self s D.ha))
  have hm : P s = s / q := by
    refine le_antisymm ?_ (D.hmul q hl hu hd)
    rw [le_div_iff₀ hq', mul_comm, ← heq]
    exact hw
  have hleast : ∀ᶠ n : ℕ in U, leastNondivisor n = q := by
    have hsmall : ∀ᶠ n : ℕ in U, q = k + 3 → k + 2 ∣ n := by
      by_cases hq₃ : q = k + 3
      · have h₂ : ∀ᶠ n : ℕ in U, k + 2 ∣ n := by
          by_contra h
          have hmul := D.hmul (k + 2) le_rfl (by omega) (Ultrafilter.eventually_not.mpr h)
          have hlt : ((k + 2 : ℕ) : ℝ) < q := by exact_mod_cast (show k + 2 < q by omega)
          exact (not_lt_of_ge (hmul.trans_eq hm))
            (div_lt_div_of_pos_left hs (by positivity) hlt)
        exact h₂.mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hq₃ h).elim
    filter_upwards [hsmall, hd, D.hd, D.hP.le_atTop (eventually_gt_atTop 0)] with n h₂ hn hdiv hn₀
    have hnd := leastNondivisor_not_dvd hn₀
    have h2 := two_le_leastNondivisor n
    apply le_antisymm
    · exact le_of_not_gt fun h => hn (dvd_of_lt_leastNondivisor hq h)
    · by_contra! h
      apply hnd
      by_cases hle : leastNondivisor n ≤ k + 1
      · exact hdiv _ (by omega) hle
      rw [show leastNondivisor n = k + 2 by omega]
      exact h₂ (by omega)
  have hnp : ¬ q.Prime := by
    intro hp
    have hk := D.hk
    have hp' := D.hprime q hp hl (by unfold outerPrimeLimit; split <;> omega) hd
    have hlt : 1 / ((q : ℝ) - 1) < s := by
      refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) D.hl
      have : (k : ℝ) + 2 ≤ q := by exact_mod_cast hl
      linarith
    exact (not_lt_of_ge (hp'.trans_eq hm)) (div_lt_div_of_pos_right (by linarith) hq')
  refine Or.inr (Or.inr (Or.inl ⟨q, hl, hu, hnp, hleast, hm, μ, lam, hL, ?_⟩))
  rw [heq, hm, mul_div_cancel₀ _ hq'.ne']

/-- Outside the proper prime-power multiples shape the prefix
eventually has gcd one, throughout every open outer band. -/
theorem outer_profile_gcd (D : OuterProfileData U S P a s k) :
    OuterProfileShape U S P s k ∨ OuterGcd U S s := by
  by_cases hg : OuterGcd U S s
  · exact Or.inr hg
  have hk := D.hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs : 0 < s := (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).trans D.hl
  have hm := (le_mul_bandBase k s).trans
    (mul_le_mul_of_nonneg_left D.hm (by positivity))
  have hp : 0 < P s := by
    by_contra! h
    exact hs.not_ge (hm.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
  let A (n : ℕ) := prefixMembers (S n) ⌊s * n⌋₊
  have hlim : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 (P s)) := D.hP.tendsto s
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left D.hP.le_atTop
  have hwide := ((hlim.sub hone).const_mul ((k : ℝ) + 4)).eventually
    (lt_mem_nhds (show s < ((k : ℝ) + 4) * (P s - 0) by linarith only [hp, hm]))
  have hcases : ∀ᶠ n in U, k + 2 ≤ (A n).gcd id ∧ (A n).gcd id ≤ k + 3 ∧ ¬ (A n).gcd id ∣ n := by
    filter_upwards [D.hd, D.hP.omits, D.hP.le_atTop (eventually_ge_atTop k),
      hwide, Ultrafilter.eventually_not.mpr hg] with n hd hn hkn hw hne
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have he := Nat.floor_le (mul_nonneg hs.le hn'.le)
    have hl : ⌊s * n⌋₊ + (k + 4) < (k + 4) * (A n).card := by
      change s < ((k : ℝ) + 4) * (((A n).card : ℝ) / n - 1 / n) at hw
      rw [← sub_div, ← mul_div_assoc, lt_div_iff₀ hn'] at hw
      exact_mod_cast (show (⌊s * n⌋₊ : ℝ) + (k + 4) < ((k : ℝ) + 4) * (A n).card by
        linarith only [he, hw])
    have hu : k * ⌊s * n⌋₊ < n := by
      have hks := (lt_div_iff₀ hk').mp D.hu
      exact_mod_cast (show (k : ℝ) * ⌊s * n⌋₊ < n by
        linarith only [mul_le_mul_of_nonneg_left he hk'.le, mul_lt_mul_of_pos_right hks hn'])
    exact (outer_gcd_finite hk hkn hd hn (A := A n)
      (fun _ hx => Finset.mem_Icc.mpr (mem_prefixMembers.mp hx).1)
      (fun _ hx => (mem_prefixMembers.mp hx).2) hl hu).resolve_left hne
  have hpick : ∀ᶠ n in U, (A n).gcd id = k + 2 ∨ (A n).gcd id = k + 3 :=
    hcases.mono fun _ h => by omega
  left
  rcases Ultrafilter.eventually_or.mp hpick with hq | hq
  · exact outer_gcd_shape D le_rfl (by omega) hq
      ((hcases.and hq).mono fun _ h => h.2 ▸ h.1.2.2)
  · exact outer_gcd_shape D (by omega) le_rfl hq
      ((hcases.and hq).mono fun _ h => h.2 ▸ h.1.2.2)

end Erdos361.Reciprocal
