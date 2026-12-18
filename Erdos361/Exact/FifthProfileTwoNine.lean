module

public import Erdos361.Exact.FifthProfileData
import all Erdos361.Exact.RigidTwo
import Erdos361.Exact.RigidTwoPacking
import Erdos361.UpperBound.Anchors.A16.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two-label support at the join modulo nine -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The first member in the second label is above half the cutoff,
since doubling it would introduce a third label. -/
theorem fifth_profile_two_least {d : ℕ} [NeZero d] {u : ZMod d}
    {M : AddSubmonoid ℕ} {N X : ℕ} (hu : IsUnit u) (h₂ : (2 : ZMod d) ≠ 0)
    (h₁ : (2 : ZMod d) ≠ 1) (hr : rowResidues M d N = {0, u})
    (hX : X ∈ labelMembers M N d u) (hmin : ∀ z ∈ labelMembers M N d u, X ≤ z) :
    N < 2 * X ∧ ∀ z ∈ M, 0 < z → z ≤ N → ¬ d ∣ z → X ≤ z ∧ z ≡ X [MOD d] := by
  obtain ⟨_, _, hXS, hx⟩ := mem_labelMembers.mp hX
  have hrow (z : ℕ) (hz : z ∈ M) (hzN : z ≤ N) : (z : ZMod d) = 0 ∨ (z : ZMod d) = u := by
    have h := natCast_mem_rowResidues (x := d) hz hzN
    rwa [hr, Finset.mem_insert, Finset.mem_singleton] at h
  constructor
  · by_contra! h
    have hmem : 2 * X ∈ M := by simpa only [smul_eq_mul] using M.nsmul_mem hXS 2
    have hh := hrow _ hmem h
    rw [Nat.cast_mul, Nat.cast_ofNat, hx, mul_comm] at hh
    rcases hh with h | h
    · exact h₂ (hu.mul_left_cancel (by simpa only [mul_zero] using h))
    · exact h₁ (hu.mul_left_cancel (by simpa only [mul_one] using h))
  · intro z hz hz₀ hzN hne
    have he := (hrow z hz hzN).resolve_left (fun h => hne ((ZMod.natCast_eq_zero_iff _ _).mp h))
    exact ⟨hmin z (mem_labelMembers.mpr ⟨hz₀, hzN, hz, he⟩),
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (he.trans hx.symm)⟩

/-- Only the two indicated labels can contribute to any shorter prefix. -/
private theorem fifth_profile_two_mass (D : FifthProfileData U S P a s) {u : ZMod 9}
    (hu : IsUnit u) (hr : ∀ᶠ n in U, rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊ = {0, u})
    {t : ℝ} (ht : t ≤ 4 / 21) {μ lam : ZMod 9 → ℝ} (hL : LabelProfile U S t 9 μ lam) :
    9 * P t = μ 0 + μ u := by
  have : Nontrivial (ZMod 9) := ⟨⟨0, 1, by decide⟩⟩
  have h := tendsto_nhds_unique ((D.hP.tendsto t).const_mul 9)
    (((hL.mass 0).add (hL.mass u)).congr' (by
      filter_upwards [hr] with n hn
      have hm := A16.prefixCard_eq_sum_labels (S := S n) (T := ⌊t * n⌋₊) {0, u}
        (fun _ _ hz h => hn ▸ natCast_mem_rowResidues h
          (hz.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)))))
      rw [Finset.sum_pair hu.ne_zero.symm] at hm
      simp only [prefixDensity, hm, Nat.cast_add, Nat.cast_ofNat, mul_add, add_div, mul_div_assoc]))
  exact h

/-- A positive deficit removes at least half the multiples up to
that deficit. The resulting loss forces the second label to start
at one sixth, and forces multiplier six. -/
private theorem fifth_profile_two_start (D : FifthProfileData U S P a s) {u : ZMod 9}
    (hu : IsUnit u) (hr : ∀ᶠ n in U, rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊ = {0, u})
    (h9 : ∀ᶠ n in U, ¬ 9 ∣ n) {μ lam : ZMod 9 → ℝ}
    (hL : LabelProfile U S (4 / 21) 9 μ lam) (hμ : 0 < μ u) :
    (∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * u) ∧ 1 / 6 ≤ lam u := by
  let N (n : ℕ) := ⌊(4 / 21 : ℝ) * n⌋₊
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (4 / 21)) :=
    Shared.tendsto_div_of_abs_sub_le D.hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num)))
  obtain ⟨X, hX, hlim⟩ := hL.least u hμ
  have hhalf : 4 / 21 ≤ 2 * lam u := by
    apply le_of_tendsto_of_tendsto hN (hlim.const_mul 2)
    filter_upwards [hr, hX] with n hn hx
    have h := (fifth_profile_two_least hu (by decide) (by decide) hn hx.1 hx.2).1
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.le) (Nat.cast_nonneg _)
  have hpack (k : ℕ) (hk : ∀ᶠ n : ℕ in U, (n : ZMod 9) = k * u) :
      18 * P (4 / 21) + 2 * lam u + min (max 0 (1 - k * lam u)) (4 / 21) ≤ 4 * (4 / 21) := by
    have hdef := deficit_limit D.hP.le_atTop hN hlim k
    have hz : Tendsto (fun n : ℕ => (18 : ℝ) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (18 : ℝ)).mono_left D.hP.le_atTop
    have hupper := (hN.const_mul 4).add hz
    rw [add_zero] at hupper
    apply le_of_tendsto_of_tendsto
      ((((D.hP.tendsto (4 / 21)).const_mul 18).add (hlim.const_mul 2)).add hdef) hupper
    filter_upwards [D.hP.omits, hr, hX, hk] with n hn hrow hx hnu
    obtain ⟨hpos, htop, hmem, he⟩ := mem_labelMembers.mp hx.1
    have hclass := (fifth_profile_two_least hu (by decide) (by decide) hrow hx.1 hx.2).2
    have hhit : k * X n ≡ n [MOD 9] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_mul, he, hnu])
    have h := (rigid_two_packing hn (by decide) hmem hpos htop hclass hhit).1
    have h' : 18 * semigroupPrefixCard (S n) (N n) + 2 * X n + min (n - k * X n) (N n) ≤
        4 * N n + 18 := by unfold N; omega
    simp only [prefixDensity, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h') (Nat.cast_nonneg _)
  have hcases : ∀ᶠ n : ℕ in U, (n : ZMod 9) = 3 * u ∨ (n : ZMod 9) = 6 * u := by
    have hu₃ : 3 * u ≠ 0 := fun h => (by decide : (3 : ZMod 9) ≠ 0)
      (hu.mul_left_cancel (by rw [mul_comm, h, mul_zero]))
    have key : ∀ u v : ZMod 9, 3 * u ≠ 0 → 3 * v ≠ 0 → 3 * v = 3 * u ∨ 3 * v = 6 * u :=
      by decide
    filter_upwards [D.hd, h9] with n hn hne
    have h₀ : (n : ZMod 9) ≠ 0 := fun h => hne ((ZMod.natCast_eq_zero_iff _ _).mp h)
    obtain ⟨m, rfl⟩ := (by decide : 3 ∣ 420).trans hn
    rw [Nat.cast_mul, Nat.cast_ofNat] at h₀ ⊢
    exact key _ _ hu₃ h₀
  have htop := (labelPacking (by decide) D.hP (by norm_num) hL hμ).1
  rcases Ultrafilter.eventually_or.mp hcases with h | h
  · have h₃ := hpack 3 h
    norm_num at h₃
    rw [min_eq_right (le_max_of_le_right (by linarith))] at h₃
    linarith [D.hj]
  refine ⟨h, ?_⟩
  have h₆ := hpack 6 h
  norm_num at h₆
  rcases le_total (max 0 (1 - 6 * lam u)) (4 / 21) with hy | hy
  · rw [min_eq_left hy] at h₆
    linarith [D.hj, le_max_right 0 (1 - 6 * lam u)]
  · rw [min_eq_right hy] at h₆
    linarith [D.hj]

/-- At the join equality fills both progressions. A shorter competitive
prefix would have too few multiples of nine. -/
theorem fifth_profile_two_nine (D : FifthProfileData U S P a s) {u : ZMod 9}
    (hu : IsUnit u) (hr : ∀ᶠ n in U, rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊ = {0, u})
    (h9 : ∀ᶠ n in U, ¬ 9 ∣ n) :
    4 / 21 ≤ s ∧ P (4 / 21) = 1 / 42 ∧ (∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * u) ∧
      ∃ μ lam : ZMod 9 → ℝ, LabelProfile U S (4 / 21) 9 μ lam ∧ μ 0 = 4 / 21 ∧
        μ u = 4 / 21 - 1 / 6 ∧ 1 / 6 ≤ lam u := by
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (by norm_num : (0 : ℝ) ≤ 4 / 21) 9
  have hsum := fifth_profile_two_mass D hu hr le_rfl hL
  have hzero := (labelMass_le_width (by decide) D.hP (by norm_num) hL 0).trans
    (max_le (by norm_num : (0 : ℝ) ≤ 4 / 21) (sub_le_self _ D.ha))
  have hμ : 0 < μ u := by linarith [D.hj]
  obtain ⟨htgt, hstart⟩ := fifth_profile_two_start D hu hr h9 hL hμ
  have htop := (labelPacking (by decide) D.hP (by norm_num) hL hμ).1
  refine ⟨?_, by linarith [D.hj], htgt, μ, lam, hL, by linarith [D.hj], by linarith [D.hj], hstart⟩
  by_contra! hlt
  have hs := D.ha.trans D.hs
  obtain ⟨ν, κ, hK⟩ := exists_labelProfile U (S := S) hs 9
  have hsum' := fifth_profile_two_mass D hu hr hlt.le hK
  have hzero' := (labelMass_le_width (by decide) D.hP hs hK 0).trans
    (max_le hs (sub_le_self _ D.ha))
  have hmono : ν u ≤ μ u := by
    apply le_of_tendsto_of_tendsto (hK.mass u) (hL.mass u)
    apply Eventually.of_forall
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hpos, htop, hmem, he⟩ := mem_labelMembers.mp hz
    exact mem_labelMembers.mpr ⟨hpos, htop.trans
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg n))), hmem, he⟩
  linarith [D.hm]

end Erdos361.Reciprocal
