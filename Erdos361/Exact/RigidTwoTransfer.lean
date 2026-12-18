module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.Reciprocal.Lower
import Mathlib.Tactic.Linarith

/-!
# The two limiting models at a reciprocal cutoff

The first nonmultiple is asymptotically at least the prefix endpoint
in the pure model and at least the start of the upper progression in
the mixed model. Thus only a vanishing fraction fall outside each model.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

/-- An interval whose lower endpoint reaches the limiting upper endpoint
can contain only a vanishing fraction of the target. -/
private theorem negligible_interval {U : Ultrafilter ℕ} {X : ℕ → ℕ} {j : ℕ} {T : ℝ}
    {A : ℕ → Finset ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hX : Tendsto (fun n => (X n : ℝ) / n) U (𝓝 T)) (ht : 1 / (j : ℝ) ≤ T)
    (hA : ∀ᶠ n in (U : Filter ℕ), A n ⊆ Finset.Icc (X n) (n / j)) :
    Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 0) := by
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    exact Eventually.of_forall fun n =>
      hε.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro ε hε
    filter_upwards [hA, hU (eventually_gt_atTop 0),
      hX.eventually (lt_mem_nhds (by linarith : 1 / (j : ℝ) - ε / 2 < T)),
      hone.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with n hAn hn hx ho
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hcard := Finset.card_le_card hAn
    rw [Nat.card_Icc] at hcard
    rcases le_or_gt (X n) (n / j + 1) with hle | hgt
    · have hle' : ((A n).card : ℝ) + X n ≤ (↑(n / j : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show (A n).card + X n ≤ n / j + 1 by omega)
      have hdiv : (↑(n / j : ℕ) : ℝ) ≤ 1 / (j : ℝ) * n := by
        rw [one_div, mul_comm, ← div_eq_mul_inv]
        exact Nat.cast_div_le
      rw [lt_div_iff₀ hpos] at hx
      rw [div_lt_iff₀ hpos] at ho ⊢
      linarith
    · rw [show (A n).card = 0 by omega, Nat.cast_zero, zero_div]
      exact hε

private theorem mem_multiples_of_interval {m N d : ℕ} (hd : 0 < d)
    (hm : m ∈ Finset.Icc 1 N) (hdm : d ∣ m) : m ∈ multiplesInInterval N d := by
  obtain ⟨hm0, hmN⟩ := Finset.mem_Icc.mp hm
  exact Finset.mem_image.mpr ⟨m / d, Finset.mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd hm0 hdm) hd, Nat.div_le_div_right hmN⟩,
    Nat.mul_div_cancel' hdm⟩

/-- Convert the limiting alternatives for the first nonmultiple into bounds
on the number of semigroup members outside the corresponding model. -/
theorem rigid_two_transfer {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {X : ℕ → ℕ} {k d h : ℕ} {T : ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hk : 2 ≤ k) (hS : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n)
    (hgood : ∀ᶠ n in (U : Filter ℕ), Nat.Coprime (X n) d ∧
      (∀ m ∈ S n, 0 < m → m ≤ n / k → ¬ d ∣ m → X n ≤ m ∧ m ≡ X n [MOD d]) ∧
      h * X n ≡ n [MOD d])
    (hX : Tendsto (fun n => (X n : ℝ) / n) U (𝓝 T))
    (hcase : (d = k + 1 ∧ 1 / (k : ℝ) ≤ T) ∨
      (d = k + 2 ∧ h = k + 1 ∧ 1 / ((k : ℝ) + 1) ≤ T)) :
    (Tendsto (fun n => ((((Finset.Icc 1 (n / k)).filter (· ∈ S n)) \
      multiplesInInterval (n / k) (k + 1)).card : ℝ) / n) U (𝓝 0)) ∨
    (3 ≤ k ∧ (∀ᶠ n in (U : Filter ℕ), Nat.Coprime n (k + 2)) ∧
      Tendsto (fun n => ((((Finset.Icc 1 (n / k)).filter (· ∈ S n)) \
        (multiplesInInterval (n / k) (k + 2) ∪
          ((Finset.Ioc (n / (k + 1)) (n / k)).filter fun x => (k + 2) ∣ x + n))).card : ℝ) / n)
        U (𝓝 0)) := by
  rcases hcase with ⟨rfl, ht⟩ | ⟨rfl, rfl, ht⟩
  · left
    refine negligible_interval hU hX ht ?_
    filter_upwards [hgood] with n hg
    intro m hm
    obtain ⟨hmA, hmiss⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hmI, hmS⟩ := Finset.mem_filter.mp hmA
    obtain ⟨hm0, hmN⟩ := Finset.mem_Icc.mp hmI
    have hnd : ¬ k + 1 ∣ m := fun h => hmiss (mem_multiples_of_interval (by omega) hmI h)
    exact Finset.mem_Icc.mpr ⟨(hg.2.1 m hmS hm0 hmN hnd).1, hmN⟩
  · right
    have hcop : ∀ᶠ n in (U : Filter ℕ), Nat.Coprime n (k + 2) := by
      filter_upwards [hgood] with n hg
      have hstep : Nat.Coprime (k + 1) (k + 2) :=
        (Nat.coprime_self_add_right (m := k + 1) (n := 1)).mpr (by simp)
      rw [Nat.coprime_iff_gcd_eq_one, ← hg.2.2.gcd_eq]
      exact (hstep.mul_left hg.1).gcd_eq_one
    refine ⟨?_, hcop, negligible_interval (j := k + 1) hU hX (by simpa using ht) ?_⟩
    · obtain ⟨n, hn, hcopn⟩ := (hS.and hcop).exists
      by_contra! hlt
      have h2n : 2 ∣ n := dvd_of_lt_leastNondivisor (by decide) (hk.trans_lt hn)
      have h2d : 2 ∣ k + 2 := by omega
      have h2 := Nat.dvd_gcd h2n h2d
      rw [hcopn.gcd_eq_one] at h2
      omega
    · filter_upwards [hgood] with n hg
      intro m hm
      obtain ⟨hmA, hmiss⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨hmI, hmS⟩ := Finset.mem_filter.mp hmA
      obtain ⟨hm0, hmN⟩ := Finset.mem_Icc.mp hmI
      have hnd : ¬ k + 2 ∣ m := fun h =>
        hmiss (Finset.mem_union_left _ (mem_multiples_of_interval (by omega) hmI h))
      obtain ⟨hlo, hmod⟩ := hg.2.1 m hmS hm0 hmN hnd
      refine Finset.mem_Icc.mpr ⟨hlo, le_of_not_gt fun hgt => hmiss ?_⟩
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hgt, hmN⟩, ?_⟩)
      have hsum := hmod.add hg.2.2.symm
      rw [Nat.add_comm (X n), ← Nat.succ_mul] at hsum
      exact Nat.modEq_zero_iff_dvd.mp (hsum.trans (dvd_mul_right _ _).modEq_zero_nat)

end Erdos361.Reciprocal
