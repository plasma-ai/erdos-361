module

public import Erdos361.UpperBound.General.LeastWindows
public import Erdos361.UpperBound.General.RepeatedSlots
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # The five-slot word

In the four-window range the word `(t₂, t₂, t₂, t₂, t₃)` carries `V₅ = 4 z₂ + p`. If
`V₅ > a`, the surplus word gives an order `e ≥ 8` not dividing the class, supports
`Γ₂ ⊇ Γ₃ ∋ 0` of ranks `k₂, k₃` with `4 k₂ + k₃ ≤ e + 3`, and `z₂ ≤ k₂ a / e`. The double
`2 Γ₂` is aperiodic with double missing the target, so Kneser's theorem and the half-word
bound give `4 k₂ + f_e ≤ e + 2`. The short donor packs into `Γ₃` at `W/e` per label. At
`e = 8` every nonzero label reaches the target in four copies, so `k₂ = 1` and `V₅ < a`;
at `e ≥ 32` the rank sum gives the linear cap `(35/32) a - (7/10) p`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared
open OpenMathAgents (sumFinset)

/-- The number `f_e` of solutions of `2 c = b` that the half-word bound removes at order `e`
for an even target: `2` at even `e`, `1` at odd `e`. -/
def halfCount (e : ℕ) : ℕ := if Even e then 2 else 1

/-- The cap `j_{e,k} = min(k, e + 3 - 4 k)` on the rank of the short support. -/
def fiveSlotRank (e k : ℕ) : ℕ := min k (e + 3 - 4 * k)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A nonzero label modulo eight reaches `4` in at most four copies. -/
private theorem reaches_four (γ : ZMod 8) (h0 : γ ≠ 0) :
    γ = 4 ∨ γ + γ = 4 ∨ γ + γ + γ = 4 ∨ γ + γ + γ + γ = 4 := by
  revert γ
  decide

/-- **Five-slot word.** On eventual multiples of 420 and of `D`, put `V₅ = 4 z₂ + p` with
`p = P(s - 3 a)` and `W = s - 4 a`. If `4 a ≤ s`, `5 s - 11 a ≤ 1 + a`, `p ≤ W/4`, `W < a` and
`17 W ≤ 10 a`, then `V₅ ≤ a`, or `V₅ ≤ (35/32) a - (7/10) p`, or for some order
`e ∈ repeatOrders D` and rank `k ≥ 1` with `4 k + f_e ≤ e + 2` and
`j = min(k, e + 3 - 4 k) ≥ 1`, both `p ≤ j W/e` and `V₅ ≤ 4 k a/e + p`. -/
theorem fiveSlot_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {D : ℕ}
    (hD : ∀ᶠ n in U, D ∣ n) (ha : 0 < a) {s : ℝ} (h4a : 4 * a ≤ s)
    (hF6 : 5 * s - 11 * a ≤ 1 + a) (hp : P (s - 3 * a) ≤ (s - 4 * a) / 4)
    (hF13 : s - 4 * a < a) (hF12 : 17 * (s - 4 * a) ≤ 10 * a) :
    4 * leastWindow P s a 2 + P (s - 3 * a) ≤ a ∨
      4 * leastWindow P s a 2 + P (s - 3 * a) ≤ 35 / 32 * a - 7 / 10 * P (s - 3 * a) ∨
      ∃ e ∈ repeatOrders D, ∃ k : ℕ, 1 ≤ k ∧ 4 * k + halfCount e ≤ e + 2 ∧
        1 ≤ fiveSlotRank e k ∧ P (s - 3 * a) ≤ fiveSlotRank e k * (s - 4 * a) / e ∧
        4 * leastWindow P s a 2 + P (s - 3 * a) ≤ 4 * k * a / e + P (s - 3 * a) := by
  classical
  by_contra! hgt
  obtain ⟨hgt, hlin, hfin⟩ := hgt
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  set p := P (s - 3 * a) with hpdef
  set W := s - 4 * a with hWdef
  set z₂ := leastWindow P s a 2 with hz₂def
  have hz₂ : z₂ = windowMass P a (s - 2 * a) := by
    simp only [z₂, leastWindow, leastWindowTop]
    norm_num
  -- The third least window is the short donor, since `P` vanishes below `a`.
  have hz₃ : windowMass P a (s - 3 * a) = p := by
    have h0 := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - 3 * a - a)
      (by linarith)
    simp only [windowMass, h0, sub_zero, p]
  set t : Fin 5 → ℝ := ![s - 2 * a, s - 2 * a, s - 2 * a, s - 2 * a, s - 3 * a] with htdef
  have hsumt : ∑ i, t i = 5 * s - 11 * a := by
    simp only [Fin.sum_univ_five, t]
    norm_num
    ring
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 5 t
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp [t] <;> linarith) (by rw [hsumt]; linarith)
  have hsum : a < ∑ i, windowMass P a (t i) := by
    simp only [Fin.sum_univ_five, t]
    norm_num
    rw [← hz₂, hz₃]
    linarith
  obtain ⟨e, b, A, he8, hb0, hev, h0, hbA, hap, hrank, hnest, hZA⟩ :=
    surplusWord hP h420 hy (by norm_num) hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum
  have : NeZero e := ⟨(by omega : 0 < e).ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hbn : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hev.mono fun n hn => hn.2.1
  have heD : ¬ e ∣ D := fun h => by
    obtain ⟨n, hn, hDn⟩ := (hbn.and hD).exists
    exact hb0 (hn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (h.trans hDn)))
  -- The four long slots share one support `Γ₂ ⊇ Γ₃`.
  have hA1 : A 1 = A 0 := Finset.Subset.antisymm (hnest 1 0 (by simp [t]))
    (hnest 0 1 (by simp [t]))
  have hA2 : A 2 = A 0 := Finset.Subset.antisymm (hnest 2 0 (by simp [t]))
    (hnest 0 2 (by simp [t]))
  have hA3 : A 3 = A 0 := Finset.Subset.antisymm (hnest 3 0 (by simp [t]))
    (hnest 0 3 (by simp [t]))
  have h43 : A 4 ⊆ A 0 := hnest 4 0 (by simp [t]; linarith)
  set k₂ := (A 0).card
  set k₃ := (A 4).card
  have hk₃ : k₃ ≤ k₂ := Finset.card_le_card h43
  have hk₂ : 1 ≤ k₂ := Finset.card_pos.mpr ⟨0, h0 0⟩
  have hk₃1 : 1 ≤ k₃ := Finset.card_pos.mpr ⟨0, h0 4⟩
  have hsum5 : 4 * k₂ + k₃ ≤ e + 3 := by
    rw [Fin.sum_univ_five, hA1, hA2, hA3] at hrank
    omega
  -- Four labels of `Γ₂` never sum to the target.
  have hfourmiss (c₁ c₂ c₃ c₄ : ZMod e) (h₁ : c₁ ∈ A 0) (h₂ : c₂ ∈ A 0) (h₃ : c₃ ∈ A 0)
      (h₄ : c₄ ∈ A 0) : c₁ + c₂ + c₃ + c₄ ≠ b := by
    intro hsum4
    refine hbA ((OpenMathAgents.mem_sumFinset_iff A b).mpr ⟨![c₁, c₂, c₃, c₄, 0], ?_, ?_⟩)
    · intro i
      fin_cases i
      · exact h₁
      · exact hA1 ▸ h₂
      · exact hA2 ▸ h₃
      · exact hA3 ▸ h₄
      · exact h0 4
    · simp only [Fin.sum_univ_five]
      simpa using hsum4
  -- The short donor packs into `Γ₃`.
  have hpack : e * p ≤ k₃ * W := by
    have h := mul_profile_le_of_labels hP (by omega) (h0 4) (T := T 4) (t := s - 3 * a)
      (η := a) (θ := fun n => |(y n : ℝ) - a * n| + 1) (hTlim 4) (by
        have h₁ : Tendsto (fun n : ℕ => |(y n : ℝ) / n - a| + 1 / (n : ℝ)) U
            (𝓝 (|a - a| + 0)) :=
          ((hy.tendsto.sub tendsto_const_nhds).abs).add
            ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl)
        simp only [sub_self, abs_zero, add_zero] at h₁
        refine h₁.congr' ?_
        filter_upwards [hl (eventually_gt_atTop 0)] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [show (y n : ℝ) / n - a = ((y n : ℝ) - a * n) / n by field_simp, abs_div,
          abs_of_pos hn']
        field_simp) (by
        filter_upwards [hev] with n hn z hz _ hzT
        have : ZMod.cast (z : ZMod (y n)) ∈ A 4 := by
          rw [← hn.2.2 4]
          exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
        rwa [ZMod.cast_natCast hn.1] at this) (Eventually.of_forall fun n z hz hz0 _ _ => by
        have hyz : y n ≤ z := Nat.sInf_le ⟨hz0, hz⟩
        have h₁ : (y n : ℝ) ≤ z := by exact_mod_cast hyz
        have h₂ := neg_abs_le ((y n : ℝ) - a * n)
        linarith)
    rw [show s - 3 * a - a = W by ring, max_eq_right (by linarith)] at h
    have : ((k₃ : ℝ) - 1) * W + W = k₃ * W := by ring
    linarith
  -- The long support carries `z₂ ≤ k₂ a / e`.
  have hz₂le : z₂ ≤ k₂ * a / e := by
    rw [hz₂]
    exact hZA 0
  have hV : 4 * z₂ + p ≤ 4 * k₂ * a / e + p := by
    have : 4 * (k₂ * a / e) = 4 * k₂ * a / e := by ring
    linarith
  rcases Nat.lt_or_ge e 9 with he9 | he9
  · -- Order eight: `Γ₂ = {0}`.
    obtain rfl : e = 8 := by omega
    have hb4 : b = 4 := by
      obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
      obtain ⟨m, rfl⟩ := (by norm_num : 4 ∣ 420).trans h420n
      rw [← hn] at hb0 ⊢
      push_cast at hb0 ⊢
      generalize (m : ZMod 8) = x at hb0 ⊢
      revert x
      decide
    have hk₂1 : k₂ = 1 := by
      refine le_antisymm (Finset.card_le_one.mpr fun γ hγ δ hδ => ?_) hk₂
      have hzero (c : ZMod 8) (hc : c ∈ A 0) : c = 0 := by
        by_contra hc0
        rcases reaches_four c hc0 with h | h | h | h
        · exact hfourmiss c 0 0 0 hc (h0 0) (h0 0) (h0 0) (by simpa [hb4] using h)
        · exact hfourmiss c c 0 0 hc hc (h0 0) (h0 0) (by simpa [hb4] using h)
        · exact hfourmiss c c c 0 hc hc hc (h0 0) (by simpa [hb4] using h)
        · exact hfourmiss c c c c hc hc hc hc (by rw [h, hb4])
      rw [hzero γ hγ, hzero δ hδ]
    rw [hk₂1] at hV
    norm_num at hV
    linarith
  -- The double of `Γ₂` is aperiodic and its double misses the target.
  have hap2 : Aperiodic (A 0 + A 0) := by
    have h := Shared.aperiodic_initial A hap 2 (by norm_num)
    rw [sumFinset_two] at h
    simpa [Shared.initial, hA1] using h
  have hgrow := Shared.sum_card_le_of_aperiodic (k := 2) (by norm_num) ![A 0, A 0]
    (fun i => by fin_cases i <;> exact ⟨0, h0 0⟩) (by rw [sumFinset_two]; exact hap2)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sumFinset_two] at hgrow
  obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
  have hhalf := halfWordZMod e n (A 0 + A 0) (by
    rw [hn]
    intro h
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.mem_add.mp h
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.mp hc
    obtain ⟨c₃, hc₃, c₄, hc₄, rfl⟩ := Finset.mem_add.mp hd
    exact hfourmiss c₁ c₂ c₃ c₄ hc₁ hc₂ hc₃ hc₄ (by rw [← hcd]; abel))
  have hf : 4 * k₂ + halfCount e ≤ e + 2 := by
    unfold halfCount
    split_ifs with he2
    · have := hhalf.2 he2 ((even_iff_two_dvd).mpr ((by norm_num : 2 ∣ 420).trans h420n))
      omega
    · have := hhalf.1 (Nat.not_even_iff_odd.mp he2)
      omega
  rcases Nat.lt_or_ge e 32 with he32 | he32
  · -- A finite order: the third arm holds at `k = k₂`.
    have hj : k₃ ≤ fiveSlotRank e k₂ := by
      unfold fiveSlotRank
      omega
    have hj' : (k₃ : ℝ) ≤ fiveSlotRank e k₂ := by exact_mod_cast hj
    have hpj : p ≤ fiveSlotRank e k₂ * W / e := by
      rw [le_div_iff₀ he']
      nlinarith
    exact (hfin e (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he9, by omega⟩, heD⟩) k₂ hk₂ hf
      (hk₃1.trans hj) hpj).not_ge hV
  · -- A large order: the rank sum gives the linear cap.
    have he32' : (32 : ℝ) ≤ e := by exact_mod_cast he32
    have hsum5' : 4 * (k₂ : ℝ) + k₃ ≤ e + 3 := by exact_mod_cast hsum5
    have hp0 : 0 ≤ p := profile_nonneg hP.toIsProfile (s - 3 * a)
    have hk₃a : (17 / 10) * (e * p) ≤ k₃ * a := by
      have : (k₃ : ℝ) * (17 * W) ≤ k₃ * (10 * a) :=
        mul_le_mul_of_nonneg_left hF12 (Nat.cast_nonneg _)
      nlinarith
    have hmain : e * (4 * z₂ + p) ≤ e * (35 / 32 * a - 7 / 10 * p) := by
      have h₁ : e * (4 * z₂) ≤ 4 * k₂ * a := by
        have := (le_div_iff₀ he').mp hz₂le
        nlinarith
      nlinarith
    exact hlin.not_ge (le_of_mul_le_mul_left hmain he')

end Erdos361
