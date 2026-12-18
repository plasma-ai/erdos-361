module

public import Erdos361.Exact.OuterPowerCompletion
import Erdos361.Exact.OuterPowerHigh
import Erdos361.Exact.OuterPowerResidue
import Erdos361.Exact.OuterWitness
import Erdos361.Exact.ResidueLower
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact counts near a prefix of multiples of a prime power

For q not dividing the target, suppose each proper divisor of q
divides it. A short residue hit saves g − 1 terms in the margin
for every positive proper divisor g of q. In particular, the margin
for q a power of p uses q − q/p terms.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The two lower bounds hold without a density assumption. For the
upper bounds, missing at most εn prefix multiples suffices. Equality
forces all prefix multiples in either case, and no other prefix terms
in the reflected case. -/
def OuterPowerBounds (q N n : ℕ) (ε : ℝ) : Prop :=
  N / q + q - 2 ≤ intervalMaximumSize N n ∧
  n / 2 - N + N / q ≤ intervalMaximumSize (n - N - 1) n ∧
  (∀ A ⊆ Finset.Icc 1 N, Avoids A n → ((multiplesInInterval N q \ A).card : ℝ) ≤ ε * n →
    A.card ≤ N / q + q - 2 ∧ (N / q + q - 2 ≤ A.card → multiplesInInterval N q ⊆ A)) ∧
  (∀ A ⊆ Finset.Icc 1 (n - N - 1), Avoids A n →
    ((multiplesInInterval N q \ A).card : ℝ) ≤ ε * n →
    A.card ≤ n / 2 - N + N / q ∧
      (n / 2 - N + N / q ≤ A.card → A ∩ Finset.Icc 1 N = multiplesInInterval N q))

/-- The prefix loses at least one term from the upper bound for each
missing multiple. A residue hit leaves a completable deficit even if
the ambient set extends past the prefix. -/
theorem outer_power_prefix {q g N n L : ℕ} {A : Finset ℕ} (hq : 2 ≤ q)
    (hnd : ¬ q ∣ n) (hd : ∀ d : ℕ, d ∣ q → d < q → d ∣ n)
    (hg : 0 < g) (hgq : g ∣ q) (hlt : g < q)
    (hfit : (q - g) * N ≤ n) (hroom : n ≤ L * (n - (q - g) * N))
    (hf : ∀ B ⊆ A \ multiplesInInterval N q, ∀ W : ℕ,
      (∑ b ∈ B, b) + W = n → q ∣ W → n ≤ L * W → False) :
    (A ∩ Finset.Icc 1 N).card + (multiplesInInterval N q \ A).card ≤ N / q + q - 2 := by
  let D := A ∩ Finset.Icc 1 N
  let P := multiplesInInterval N q
  have hq₀ : 0 < q := by omega
  have hdiv (x : ℕ) (hx : x ∈ D \ P) : ¬ q ∣ x := by
    obtain ⟨hxD, hxP⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hx₁, hxN⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hxD).2
    intro h
    exact hxP (Finset.mem_image.mpr ⟨x / q, Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hx₁ h) hq₀, Nat.div_le_div_right hxN⟩,
      Nat.mul_div_cancel' h⟩)
  have hbound : (D \ P).card ≤ q - 2 := by
    apply outer_power_nonmultiples_card_le hq hnd hd hg hgq (hd g hgq hlt) hdiv
    intro B hB hsize hmod
    have hBA : B ⊆ A \ P :=
      hB.trans (Finset.sdiff_subset_sdiff Finset.inter_subset_left (Finset.Subset.refl P))
    have hsum : (∑ b ∈ B, b) ≤ (q - g) * N := by
      have hle : (∑ b ∈ B, b) ≤ B.card * N := by
        simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul B (fun b => b) N
          (fun _ hb => (Finset.mem_Icc.mp
            (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hB hb)).1).2).2)
      exact hle.trans (Nat.mul_le_mul_right N hsize)
    have hle := hsum.trans hfit
    exact hf B hBA (n - ∑ b ∈ B, b) (Nat.add_sub_of_le hle)
      ((Nat.modEq_iff_dvd' hle).mp hmod)
      (hroom.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hsum _)))
  have hholes : P \ D = P \ A := by
    ext x
    simp only [D, Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, fun hx => h.2 ⟨hx, multiplesInInterval_subset N hq₀ h.1⟩⟩,
      fun h => ⟨h.1, fun hx => h.2 hx.1⟩⟩
  have hcard : (D \ P).card + P.card = (P \ A).card + D.card := by
    rw [← hholes, Finset.card_sdiff_add_card, Finset.card_sdiff_add_card, Finset.union_comm]
  have hp : P.card = N / q := multiplesInInterval_card N hq₀
  change D.card + (P \ A).card ≤ _
  omega

/-- A fixed positive tolerance applies on both sides of one half. The
divisibility hypothesis also covers targets whose least nondivisor
is smaller than q but is not a divisor of q. -/
theorem outer_power_local {q g : ℕ} {N : ℕ → ℕ} {s : ℝ}
    (hq : 8 ≤ q) (hg : 0 < g) (hgq : g ∣ q) (hlt : g < q)
    (hs : 0 < s) (hu : s < 1 / 2) (hgap : ((q - g : ℕ) : ℝ) * s < 1)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ¬ q ∣ n → (∀ d : ℕ, d ∣ q → d < q → d ∣ n) →
      OuterPowerBounds q (N n) n ε := by
  obtain ⟨k, hk, hm⟩ := outer_power_margin hlt hs hu hgap hN
  have hb : 2 ≤ q - g := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hgq (dvd_refl g))
    omega
  obtain ⟨L, hL, hhigh⟩ := outer_power_high hq hg hgq hlt hb hk
  let R := max (2 * k) L
  have hR : 0 < R := hL.trans_le (le_max_right _ _)
  obtain ⟨ε, hε, hf⟩ := outer_power_completes (by omega : 0 < q) hk hR
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hm, hhigh, hf] with n hm' hhigh' hf'
  intro hnd hd
  obtain ⟨hlo, hhi, hroom, hhalf, hsize⟩ := hm'
  have hfit : (q - g) * N n ≤ n := (Nat.le_add_right _ _).trans hhi
  have hroom' := hroom.trans (Nat.mul_le_mul_right _ (le_max_left (2 * k) L))
  have hq₂ : 2 ≤ q := by omega
  refine ⟨signed_residue_lower hq₂ hnd hsize, outer_witness hnd hhalf, ?_, ?_⟩
  · intro A hA hav hholes
    have h := outer_power_prefix hq₂ hnd hd hg hgq hlt hfit hroom' (hf' _ hlo A hav hholes)
    rw [Finset.inter_eq_left.mpr hA] at h
    refine ⟨by omega, fun hcard => Finset.sdiff_eq_empty_iff_subset.mp ?_⟩
    exact Finset.card_eq_zero.mp (by omega)
  · intro A hA hav hholes
    have hforbid := hf' _ hlo A hav hholes
    have h := outer_power_prefix hq₂ hnd hd hg hgq hlt hfit hroom' hforbid
    rcases lt_or_ge A.card (n / 2 - N n + N n / q) with hsmall | hcard
    · exact ⟨hsmall.le, fun h => (hsmall.not_ge h).elim⟩
    obtain ⟨he, hc⟩ := hhigh' hnd hd _ hhi hhalf A hA hav hcard
      ((Nat.le_add_right _ _).trans h) (fun B hB W hw hdiv hW =>
        hforbid B hB W hw hdiv (hW.trans (Nat.mul_le_mul_right W (le_max_right _ _))))
    exact ⟨hc.le, fun _ => he⟩

/-- For the least nondivisor q and a prime factor p, the relevant
margin uses q − q/p. In fact any divisor p greater than one works. -/
theorem outer_power_least {q p : ℕ} {N : ℕ → ℕ} {s : ℝ}
    (hq : 8 ≤ q) (hp : 1 < p) (hpq : p ∣ q)
    (hs : 0 < s) (hu : s < 1 / 2) (hgap : ((q - q / p : ℕ) : ℝ) * s < 1)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, q = leastNondivisor n → OuterPowerBounds q (N n) n ε := by
  have hq₀ : 0 < q := by omega
  have hg := Nat.div_pos (Nat.le_of_dvd hq₀ hpq) (by omega : 0 < p)
  have hgq : q / p ∣ q := ⟨p, (Nat.div_mul_cancel hpq).symm⟩
  obtain ⟨ε, hε, hm⟩ := outer_power_local hq hg hgq (Nat.div_lt_self hq₀ hp) hs hu hgap hN
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hm, eventually_gt_atTop 0] with n h hn
  intro heq
  apply h (heq.symm ▸ leastNondivisor_not_dvd hn)
  intro d hd hlt
  exact dvd_of_lt_leastNondivisor (Nat.pos_of_dvd_of_pos hd hq₀) (hlt.trans_eq heq)

end Erdos361.Reciprocal
