module

public import Erdos361.Exact.TwoBandQuarterArithmetic
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row4.LargeTripleClasses
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The odd step-two case near the quarter window

After the compatible blocks remove whole intervals, the odd sites
lie in a strip centered at one sixth and the even sites in a strip
centered at one quarter.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row20

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Pair the members of one class inside a centered strip. -/
private theorem quarter_class_strip (hP : StandingProfile U S P a)
    (hmod : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0) {Q : ℝ → ℝ} {r : ZMod 2}
    (hQ : ∀ t : ℝ,
      Tendsto (fun n => ((labelMembers (S n) ⌊t * n⌋₊ 2 r).card : ℝ) / n) U (𝓝 (Q t)))
    (h : ℕ) (hh : 2 ≤ h) (hr : (h : ZMod 2) * r = 0) {l u ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : 1 / (h : ℝ) - ρ ≤ l) (hu : u ≤ 1 / (h : ℝ) + ρ)
    (hlu : l ≤ u) (hu₀ : 0 ≤ u) : Q u - Q l ≤ ρ / 2 := by
  classical
  let F (t : ℝ) (n : ℕ) := labelMembers (S n) ⌊t * n⌋₊ 2 r
  let X (n : ℕ) := F u n \ F l n
  have hlim : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (Q u - Q l)) := by
    refine ((hQ u).sub (hQ l)).congr fun n => ?_
    have hsub : F l n ⊆ F u n := by
      intro z hz
      obtain ⟨hz₀, hz₁, hzS, hzr⟩ := mem_labelMembers.mp hz
      exact mem_labelMembers.mpr ⟨hz₀, hz₁.trans (Nat.floor_mono
        (mul_le_mul_of_nonneg_right hlu (Nat.cast_nonneg n))), hzS, hzr⟩
    rw [show (X n).card = (F u n).card - (F l n).card from Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub), sub_div]
  have hθ : Tendsto (fun n : ℕ => (0 : ℝ) / n) U (𝓝 0) := by simp
  refine T6.labelWidth_le_radius (by decide : 0 < 2) hh r hρ hP.le_atTop hP.omits
    (hmod.mono fun _ hn => hr.trans hn.symm) ?_ hθ hlim
  filter_upwards with n z hz
  obtain ⟨hzu, hzl⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hz₀, hz₁, hzS, hzr⟩ := mem_labelMembers.mp hzu
  have hz' : ⌊l * n⌋₊ < z := lt_of_not_ge fun h => hzl (mem_labelMembers.mpr ⟨hz₀, h, hzS, hzr⟩)
  have hn := Nat.cast_nonneg (α := ℝ) n
  refine ⟨hzS, hzr, ?_, ?_⟩
  · rw [sub_zero]
    exact (mul_le_mul_of_nonneg_right hl hn).trans (Nat.lt_of_floor_lt hz').le
  · rw [add_zero]
    exact ((Nat.cast_le.mpr hz₁).trans (Nat.floor_le (mul_nonneg hu₀ hn))).trans
      (mul_le_mul_of_nonneg_right hu hn)

/-- Seven sums rule out the zero class for the minimum. Five and six
sums then control the odd and even members respectively. -/
theorem two_band_quarter_odd {w p : ℝ} {r : ZMod 2} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P anchor = benchmark) (hal : 3 / 28 ≤ a) (har : a ≤ 9 / 65)
    (hc : TwoBandQuarterOdd a w p)
    (hfill : ∀ k : ℕ, 2 ≤ k → ∀ lo hi : ℝ,
      k * a + 2 * w - 4 * p < lo → hi < k * a + (k - 2 : ℝ) * w + 4 * p →
        ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 2) = k * r → lo * n ≤ z →
          (z : ℝ) ≤ hi * n → z ∈ S n) : False := by
  obtain ⟨hw, h₇, h₇', h₅, h₆, ho, he⟩ := hc
  have hmod : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0 :=
    hS.mono fun n hn => (ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 420).trans hn.1)
  have hr : r = 1 := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with h | h
    · obtain ⟨n, hf, hn, hnot⟩ := ((hfill 7 (by decide) 1 1 (by norm_num; exact h₇)
        (by norm_num; exact h₇')).and (hmod.and hP.omits)).exists
      exact (hnot (hf n (by rw [hn, h, mul_zero]) (by simp) (by simp))).elim
    · exact h
  subst r
  obtain ⟨Q, hQ, hsum⟩ := Row4.exists_classMass hP.toIsProfile (d := 2)
  have hmass (t : ℝ) : P t = Q 0 t + Q 1 t := by
    rw [hsum, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  rw [hmass] at hm hzero
  have hcut (b : ZMod 2) (i k : ℕ) (l u : ℝ) (hi : 2 ≤ i) (hk : 0 < k)
      (hmod' : (k : ZMod 2) * b + i * 1 = 0)
      (hl : 1 - (i * a + (i - 2 : ℝ) * w + 4 * p) ≤ k * l)
      (hu : k * u ≤ 1 - (i * a + 2 * w - 4 * p)) (hu' : k * u ≤ 1) :
      Q b u ≤ Q b l :=
    Row4.classMass_le_of_block hP (by decide) (hQ _) (hfill i hi)
      (hmod.mono fun _ hn => hn.trans hmod'.symm) hk hl hu hu'
  have hodd : Q 1 anchor ≤ Q 1 (1 / 3 - a) := by
    rcases ho with h | ⟨h, h'⟩
    · exact hcut 1 5 1 _ _ (by decide) (by decide) (by decide)
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num [anchor])
    · let t := 1 - (5 * a + 3 * w + 4 * p)
      exact (hcut 1 5 1 t _ (by decide) (by decide) (by decide)
        (by norm_num [t]) (by norm_num; linarith) (by norm_num [anchor])).trans
        (hcut 1 4 2 _ _ (by decide) (by decide) (by decide)
          (by norm_num; linarith) (by norm_num [t]; linarith) (by norm_num [t]; linarith))
  have h₁ := quarter_class_strip hP hmod (hQ 1) 6 (by decide) (by decide)
    (l := a) (u := 1 / 3 - a) (ρ := 1 / 6 - a) (by linarith only [har])
    (by norm_num) (by norm_num; linarith) (by linarith) (by linarith)
  rcases he with h | ⟨ρ, hρ, hρ', hbound⟩
  · have h₀ := hcut 0 6 1 a anchor (by decide) (by decide) (by decide)
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num [anchor])
    norm_num [benchmark] at hm
    linarith
  · let l := min anchor (1 - (6 * a + 2 * w - 4 * p))
    have h₀ := hcut 0 6 1 a l (by decide) (by decide) (by decide)
      (by norm_num; linarith) (by norm_num; exact min_le_right _ _)
      (by norm_num; exact (min_le_left _ _).trans (by norm_num [anchor]))
    have h₂ := quarter_class_strip hP hmod (hQ 0) 4 (by decide) (by decide)
      (l := l) (u := anchor) (ρ := ρ) (by norm_num [anchor] at hρ; linarith)
      (by norm_num only [Nat.cast_ofNat]; exact le_min (by norm_num [anchor] at hρ ⊢; linarith) hρ')
      (by norm_num; exact hρ) (min_le_left _ _) (by norm_num [anchor])
    linarith

end Erdos361.Reciprocal
