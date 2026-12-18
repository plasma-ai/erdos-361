module

public import Erdos361.Exact.FifthProfileData
import Erdos361.Exact.FifthsStability
import Erdos361.Exact.RigidLevGrowth
import Erdos361.Exact.RigidLevNormalize
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row17.ZeroClass
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coprimality at the fifth band and its join

After division by a nontrivial gcd, the normalized prefix has enough
points for Lev's growth bound to contradict omission whenever the gcd
divides the target. Only multiples of eight can remain.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

/-- Above the join, equality there fills the intervening interval. The
complement of a member of the target residue reflects the full zero class. -/
theorem fifth_profile_no_full_zero (D : FifthProfileData U S P a s)
    (hgt : 4 / 21 < s) (hm : P (4 / 21) = 1 / 42)
    {e : ℕ} [NeZero e] {μ lam : ZMod e → ℝ}
    (hL : LabelProfile U S (4 / 21) e μ lam) (hz : μ 0 = 4 / 21) : False := by
  have he := NeZero.pos e
  obtain ⟨_, ν, κ, hK, hν⟩ := full_zero_label_at D.hP D.hx D.ha (by norm_num) hL hz
    (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨y, Y, hy, hY, hlo, hhi⟩ := exists_shell_residue D.hP
    (tendsto_floor_mul_div D.hP.le_atTop (by norm_num : (0 : ℝ) ≤ 4 / 21))
    (tendsto_floor_mul_div D.hP.le_atTop (by linarith : 0 ≤ s))
    hgt (fun n => (n : ZMod e)) (by
      refine lt_of_le_of_lt ?_ (div_pos (sub_pos.mpr hgt) (Nat.cast_pos.mpr he))
      linarith [D.hi])
  let v : ℕ → ℤ := fun n => (n : ℤ) - y n
  have ho : ∀ᶠ n in U, ¬ MemInt (S n) (v n) ∧ (e : ℤ) ∣ v n := by
    filter_upwards [hy, D.hP.omits] with n hyn hn
    refine ⟨not_memInt_sub hn hyn.1, ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [v, hyn.2]
  have hv : Tendsto (fun n => (v n : ℝ) / n) U (𝓝 (1 - Y)) := by
    refine (tendsto_const_nhds.sub hY).congr' ?_
    filter_upwards [D.hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [v, sub_div, div_self hn']
  have h := Row17.zeroClass_reflection D.hP.le_atTop he (by norm_num) hK ho hv
  rcases le_max_iff.mp h with h | h <;> linarith [D.hu]

private theorem fifth_gcd_finite {n E : ℕ} {S : AddSubmonoid ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hn : n ∉ S) (hs : A ⊆ Finset.Icc 1 E) (ha : ∀ x ∈ A, x ∈ S)
    (hl : n < 43 * A.card) (hu : 5 * E < n) (hn₀ : 1000 ≤ n) :
    A.gcd id = 1 ∨ (A.gcd id = 8 ∧ ¬ 8 ∣ n) := by
  obtain ⟨d, L, B, hgd, hdpos, hcard, _, hE, hz, ht, hB, hg, hb, hscale, _⟩ :=
    rigid_lev_normalize hs (by omega)
  have hd8 : d ≤ 8 := by
    by_contra! h
    have := Nat.mul_le_mul_right L (show 9 ≤ d by omega)
    omega
  rw [← hgd]
  by_cases h1 : d = 1
  · exact Or.inl h1
  have h2 := Nat.mul_le_mul_right L (show 2 ≤ d by omega)
  have hnot : ¬ d ∣ n := by
    intro hdvd
    have hSB (x : ℕ) (hx : x ∈ B) : d * x ∈ S := by
      by_cases hx0 : x = 0
      · simp [hx0]
      exact ha _ (hscale x hx hx0)
    have homit := rigid_lev_omission (J := 43) hn hdvd hdpos hSB hB (by omega)
    have hdense : (L : ℝ) / 5 ≤ B.card - (2 : ℝ) := by
      have h : (L : ℝ) + 10 ≤ 5 * B.card := by
        exact_mod_cast (show L + 10 ≤ 5 * B.card by omega)
      linarith
    obtain ⟨hgrowth, hfirst⟩ := rigid_lev_growth hz ht hB hg (by omega)
      (by decide : 2 ≤ 4) (by decide : 4 ≤ 43) hdense (by norm_num; linarith)
    have hsum : 41 * L ≤ (repeatedSumset B 43).card := by
      generalize (repeatedSumset B 43).card = Q at hgrowth ⊢
      norm_num at hgrowth
      exact_mod_cast (show 41 * (L : ℝ) ≤ Q by linarith only [hgrowth, hfirst, hdense])
    have hmul := Nat.mul_le_mul_right d hsum
    rw [Nat.mul_assoc, Nat.mul_comm L d] at hmul
    rw [Nat.mul_assoc] at homit
    omega
  have heq : d = 8 := by
    by_contra h
    have : d ≤ 7 := by omega
    exact hnot (dvd_trans (by interval_cases d <;> decide : d ∣ 420) hd)
  exact Or.inr ⟨heq, heq ▸ hnot⟩

private theorem fifth_gcd_at (D : FifthProfileData U S P a s)
    (ht : 0 ≤ t) (hu : t < 1 / 5) (hm : 1 / 42 ≤ P t) (hb : t / 8 ≤ P t) :
    FifthGcd U S t ∨ (P t = t / 8 ∧ (∀ᶠ n : ℕ in U, ¬ 8 ∣ n) ∧
      (∀ᶠ n in U, (prefixMembers (S n) ⌊t * n⌋₊).gcd id = 8) ∧
      ∃ μ lam : ZMod 8 → ℝ, LabelProfile U S t 8 μ lam ∧ μ 0 = t) := by
  let A (n : ℕ) := prefixMembers (S n) ⌊t * n⌋₊
  have hlim : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 (P t)) := D.hP.tendsto t
  by_cases hg : FifthGcd U S t
  · exact Or.inl hg
  have h8 : ∀ᶠ n in U, (A n).gcd id = 8 ∧ ¬ 8 ∣ n := by
    filter_upwards [D.hd, D.hP.omits, D.hP.le_atTop (eventually_ge_atTop 1000),
      hlim.eventually (lt_mem_nhds (by linarith : 1 / 43 < P t)), Ultrafilter.eventually_not.mpr hg]
      with n hd hn hn₀ hcard hne
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl : n < 43 * (A n).card := by
      rw [lt_div_iff₀ hn'] at hcard
      exact_mod_cast (show (n : ℝ) < 43 * (A n).card by linarith)
    have he : 5 * ⌊t * n⌋₊ < n := by
      exact_mod_cast (show 5 * (⌊t * n⌋₊ : ℝ) < n by
        linarith [Nat.floor_le (mul_nonneg ht hn'.le), mul_lt_mul_of_pos_right hu hn'])
    exact (fifth_gcd_finite hd hn (A := A n)
      (fun _ hx => Finset.mem_Icc.mpr (mem_prefixMembers.mp hx).1)
      (fun _ hx => (mem_prefixMembers.mp hx).2) hl he hn₀).resolve_left hne
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U ht 8
  have heq : μ 0 = 8 * P t := by
    apply tendsto_nhds_unique (hL.mass 0)
    apply (hlim.const_mul (8 : ℝ)).congr'
    filter_upwards [h8] with n hn
    have hA : A n = labelMembers (S n) ⌊t * n⌋₊ 8 0 := by
      ext z
      rw [mem_labelMembers]
      refine ⟨fun hz => ?_, fun ⟨hz, hz', hS, _⟩ => mem_prefixMembers.mpr ⟨⟨hz, hz'⟩, hS⟩⟩
      obtain ⟨⟨hz₀, hz'⟩, hS⟩ := mem_prefixMembers.mp hz
      refine ⟨hz₀, hz', hS, (ZMod.natCast_eq_zero_iff z 8).mpr ?_⟩
      rw [← hn.1]
      exact Finset.gcd_dvd (f := id) hz
    simp only [hA, mul_div_assoc, Nat.cast_ofNat]
  have hw := (labelMass_le_width (by decide) D.hP ht hL 0).trans
    (max_le ht (sub_le_self t D.ha))
  exact Or.inr ⟨by linarith, h8.mono fun _ h => h.2, h8.mono fun _ h => h.1,
    μ, lam, hL, by linarith⟩

/-- Either the prefix is the multiples-of-eight shape, or both the
original prefix and the prefix at the join have gcd one. -/
theorem fifth_profile_gcd (D : FifthProfileData U S P a s) :
    FifthProfileShape U S P s ∨ (FifthGcd U S s ∧ (a ≤ 5 / 42 → FifthGcd U S (4 / 21))) := by
  rcases fifth_gcd_at D (by linarith [D.hl]) D.hu D.hm (by linarith [D.hm, D.hi]) with
    hg | ⟨hm, hd, _, hL⟩
  · refine Or.inr ⟨hg, fun _ => ?_⟩
    rcases fifth_gcd_at D (by norm_num) (by norm_num) D.hj (by linarith [D.hj]) with
      hj | ⟨hm, _, h8, μ, lam, hL, hz⟩
    · exact hj
    rcases le_or_gt s (4 / 21) with hs | hs
    · obtain ⟨n, hn, hn'⟩ := (hg.and h8).exists
      have hdiv : 8 ∣ 1 := by
        rw [← hn]
        apply Finset.dvd_gcd
        intro z hz
        rw [← hn']
        obtain ⟨⟨hz₀, hz'⟩, hS⟩ := mem_prefixMembers.mp hz
        exact Finset.gcd_dvd (f := id) (mem_prefixMembers.mpr ⟨⟨hz₀,
          hz'.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)))⟩, hS⟩)
      exact absurd hdiv (by decide)
    · exact (fifth_profile_no_full_zero D hs (by linarith) hL hz).elim
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hm, hd, hL⟩)))

end Erdos361.Reciprocal
