module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.General.Windows
import Erdos361.Exact.SevenEndHighEquality
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Large minima at eleven twenty-fourths

The translated Lev cases follow Row 14. In type (1,2) count the double
above twice the minimum, then reflect the whole prefix at the doubled cutoff. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Repeated sums of members of a submonoid remain in the submonoid. -/
private theorem mem_of_mem_nsmul {S : AddSubmonoid ℕ} {X : Finset ℕ} (hX : ∀ w ∈ X, w ∈ S)
    {k w : ℕ} (hw : w ∈ k • X) : w ∈ S := by
  induction k generalizing w with
  | zero =>
    have hw0 : w = 0 := by simpa using hw
    simp [hw0]
  | succ k ih =>
    rw [succ_nsmul] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hw
    exact S.add_mem (ih hx) (hX y hy)

/-- A finite set of naturals at most `T` has at most `T + 1` members. -/
private theorem card_le_of_le {X : Finset ℕ} {T : ℕ} (hX : ∀ z ∈ X, z ≤ T) : X.card ≤ T + 1 := by
  have h := Finset.card_le_card (show X ⊆ Finset.range (T + 1) from fun z hz =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hX z hz)))
  rwa [Finset.card_range] at h

/-- A competitive prefix with minimum scale at least one sixth has no
positive mass through one third. -/
theorem seven_endpoint_high {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 1 / 8 ≤ P (11 / 24)) (hl : 1 / 6 ≤ a) : P (1 / 3) = 0 := by
  classical
  generalize hcut : (11 : ℝ) / 24 = s at hm
  by_cases ha : 1 / 3 ≤ a
  · exact Shared.profileZeroBelowScale _ _ _ _ hP.toIsProfile hP.scale _ ha
  exfalso
  have hlt : a < 1 / 3 := lt_of_not_ge ha
  have h30 := hS.mono fun _ hn => hn.1
  have hs : 0 ≤ s := by linarith
  have hp : 0 < P s := by linarith
  obtain ⟨y, b, hab, hbs, -, -, hwLim, hblock⟩ := exists_prefixTop hP hs hp
  let E (n : ℕ) := ⌊s * n⌋₊
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let x (n : ℕ) := leastPositive (S n)
  have hXcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hxn (n : ℕ) : x n = leastPositive (S n) := rfl
  have hEn (n : ℕ) : (E n : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))
  obtain ⟨d, j, ρ, hd, hj, -, -, hstep, hwLo, hwHi, hnsmul, hends⟩ :=
    Shared.levLimitingBlock U X x y (P s) a (b - a) hP.le_atTop hblock hXcard hp hP.scale hwLim
  have hjd : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hp.le]
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj2 : j ≤ 2 := (Nat.le_mul_of_pos_left j hd).trans hjd
  have hhit (k : ℕ) (hk : 2 * j ≤ k) (hρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hlo : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P s < 1)
      (hhi : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P s) :
      False := by
    let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hLo := (hends k).1.eventually (gt_mem_nhds hlo)
    have hHi := (hends k).2.eventually (lt_mem_nhds hhi)
    have hEv := ((((hpos.and hP.omits).and hρ).and (hnsmul k hk)).and hLo).and hHi
    obtain ⟨n, ⟨⟨⟨⟨⟨hn, hnS⟩, hnr⟩, hnb⟩, hnlower⟩, hnupper⟩⟩ := hEv.exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((k * x n + Γ n : ℕ) : ℝ) / n < 1 := hnlower
    have hZ : 1 < ((k * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n := hnupper
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [← sub_div, lt_div_iff₀ hn', one_mul] at hZ
    have hL' : k * x n + Γ n ≤ n := by exact_mod_cast hL.le
    have hZ' : n + Γ n ≤ k * y n := by
      exact_mod_cast (show (n : ℝ) + Γ n ≤ ((k * y n : ℕ) : ℝ) by linarith)
    exact hnS (mem_of_mem_nsmul (fun w hw => (mem_prefixMembers.mp hw).2) (hnb n hnr hL' hZ'))
  interval_cases d <;> interval_cases j
  · -- Type `(1,1)`: the triple and fourfold intervals force `b ≥ 4m > s`.
    have hρ (k : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    norm_num at hwLo
    have h₃ : 2 * a + b + 2 * P s ≤ 1 := by
      by_contra! h
      exact hhit 3 (by decide) (hρ 3) (by norm_num; linarith) (by norm_num; linarith)
    have h₄ : 1 ≤ 2 * a + 2 * b - 2 * P s := by
      by_contra! h
      exact hhit 4 (by decide) (hρ 4) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  · -- Type `(1,2)`: doubling, then two reflections.
    norm_num at hwLo
    have hXX (n : ℕ) : ∀ z ∈ X n + X n, z ≤ 2 * E n := fun z hz => by
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
      have := (mem_prefixMembers.mp hp).1.2
      have := (mem_prefixMembers.mp hq).1.2
      omega
    have hbound (F : ℕ → Finset ℕ) (hF : ∀ n, ∀ z ∈ F n, z ≤ 2 * E n) :
        ∀ᶠ n in U, 0 ≤ ((F n).card : ℝ) / n ∧ ((F n).card : ℝ) / n ≤ 2 * s + 1 := by
      filter_upwards [hpos] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hc : ((F n).card : ℝ) ≤ 2 * E n + 1 := by exact_mod_cast card_le_of_le (hF n)
      refine ⟨by positivity, (div_le_iff₀ (by linarith)).mpr ?_⟩
      nlinarith [hEn n]
    obtain ⟨c, -, -, hc⟩ := Shared.boundedTendsto U (fun n => ((X n + X n).card : ℝ) / n) 0
      (2 * s + 1) (hbound _ hXX)
    have hfr := Shared.limitingFreiman U X 1 (P s) (b - a) c x y (by
      filter_upwards [hblock, hstep] with n hn hn'
      exact ⟨hn.1, hn.2.1, hn.2.2, hn'.1⟩) le_rfl hP.le_atTop hXcard hp hwLim hc
    have hdouble : 3 * P s ≤ c := by
      have hfr' := hfr
      simp only [Nat.cast_one, div_one] at hfr'
      rcases min_le_iff.mp hfr' with h | h <;> linarith
    -- The double and the prefix strictly below twice the minimum are disjoint.
    have hzero := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
    have h2x : Tendsto (fun n => ((2 * x n - 1 : ℕ) : ℝ) / n) U (𝓝 (2 * a)) := by
      have ht := (hx.const_mul 2).sub hzero
      rw [sub_zero] at ht
      refine ht.congr' ?_
      filter_upwards [hS] with n hn
      have hxpos : 0 < x n := hn.2
      rw [Nat.cast_sub (by omega), sub_div, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        mul_div_assoc]
    have hlow := Shared.profileAlongCutoffs _ _ _ hP.toIsProfile _ _ h2x
    have hcount : P (2 * a) + c ≤ P (2 * s) := by
      refine le_of_tendsto_of_tendsto (hlow.add hc) (hP.tendsto (2 * s)) ?_
      filter_upwards [hblock] with n hn
      let A := prefixMembers (S n) (2 * x n - 1)
      have hdisj : Disjoint A (X n + X n) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz'
        have := (mem_prefixMembers.mp hz).1.2
        have := (Finset.mem_Icc.mp (hn.2.2 hp)).1
        have := (Finset.mem_Icc.mp (hn.2.2 hq)).1
        have := (mem_prefixMembers.mp hp).1.1
        have := hxn n
        omega
      have hE : 2 * E n ≤ ⌊2 * s * n⌋₊ := by
        apply Nat.le_floor
        push_cast
        linarith [hEn n]
      have hsub : A ∪ (X n + X n) ⊆ prefixMembers (S n) ⌊2 * s * n⌋₊ := by
        intro z hz
        apply mem_prefixMembers.mpr
        rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨⟨hz₁, hz₂⟩, hzS⟩ := mem_prefixMembers.mp hz
          have hxE : x n ≤ E n := (mem_prefixMembers.mp hn.1).1.2
          exact ⟨⟨hz₁, by omega⟩, hzS⟩
        · have hle := (hXX n z hz).trans hE
          obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hz
          have := (mem_prefixMembers.mp hp).1.1
          exact ⟨⟨by omega, hle⟩, (S n).add_mem (mem_prefixMembers.mp hp).2
            (mem_prefixMembers.mp hq).2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      change (A.card : ℝ) / n + _ ≤ ((prefixMembers (S n) ⌊2 * s * n⌋₊).card : ℝ) / n
      rw [← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg n)
    have h₀ := Shared.profileZeroBelowScale _ _ _ _ hP.toIsProfile hP.scale a le_rfl
    have hr := reflectedShell_minimum hP (by linarith) 0 (t := a) (s := 2 * s)
      (by linarith) (by linarith)
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hr
    rw [max_eq_right (by linarith)] at hr
    have hov := reflectedShell_minimum hP (by linarith) 1 (t := 2 * a) (s := s)
      (by linarith) (by linarith)
    simp only [Nat.cast_one, one_mul] at hov
    have he : a = 1 / 6 := by
      rcases le_max_iff.mp hov with h | h <;> linarith
    apply seven_high_equality hP he (by rwa [hcut])
    rw [hcut, show 1 / 3 = 2 * a by linarith]
    linarith
  · -- Type `(2,1)`: the fourfold interval on the even lattice contains `n`.
    have hρ : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 4 * ρ := by
      filter_upwards [h30] with n hn
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 30).trans hn)]
      have h4 : (4 : ZMod 2) = 0 := by decide
      rw [h4, zero_mul]
    norm_num at hwLo hwHi
    exact hhit 4 (by decide) hρ (by norm_num; linarith) (by norm_num; linarith)
  · omega

end Erdos361.Reciprocal
