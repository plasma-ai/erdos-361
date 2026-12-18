module

public import Erdos361.UpperBound.General.FiveSlot
public import Erdos361.UpperBound.Rows.Row24.UpperPackingSupport
import Erdos361.UpperBound.General.ConsecutiveTriple
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: the five-slot arms with the generator hole -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A forbidden physical interval makes the limiting prefix constant across it. -/
theorem upperPacking_flat (hP : StandingProfile U S P a) {β B : ℝ} (ha : 0 ≤ a)
    (haβ : a ≤ β) (hβB : β ≤ B)
    (hhole : ∀ᶠ n in U, ∀ z ∈ S n, ¬ (β * n ≤ z ∧ (z : ℝ) ≤ B * n)) :
    P β = P B := by
  classical
  have heq : ∀ᶠ n in U, prefixDensity (S n) n β = prefixDensity (S n) n B := by
    filter_upwards [hhole] with n hn
    have hcut : ⌊β * (n : ℝ)⌋₊ ≤ ⌊B * (n : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hβB (Nat.cast_nonneg n))
    have hempty : ((Finset.Ioc ⌊β * (n : ℝ)⌋₊ ⌊B * (n : ℝ)⌋₊).filter (· ∈ S n)) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨hz', hzS⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzβ, hzB⟩ := Finset.mem_Ioc.mp hz'
      have hβ : β * (n : ℝ) < z :=
        (Nat.floor_lt (mul_nonneg (ha.trans haβ) (Nat.cast_nonneg n))).mp hzβ
      have hB : (z : ℝ) ≤ B * n := (Nat.cast_le.mpr hzB).trans
        (Nat.floor_le (mul_nonneg (ha.trans (haβ.trans hβB)) (Nat.cast_nonneg n)))
      exact hn z hzS ⟨hβ.le, hB⟩
    unfold prefixDensity
    rw [semigroupPrefixCard_eq_add (S n) hcut, hempty, Finset.card_empty, add_zero]
  exact tendsto_nhds_unique_of_eventuallyEq (hP.tendsto β) (hP.tendsto B) heq

/-- The five-slot upper arm is the period or a finite rank carrying the short mass
in the physical width outside the generator hole. -/
def UpperPackingArm (s a p β B v : ℝ) : Prop :=
  v = a ∨ ∃ e ∈ repeatOrders 420, ∃ k : ℕ, 1 ≤ k ∧ 4 * k + halfCount e ≤ e + 2 ∧
    1 ≤ fiveSlotRank e k ∧ p ≤ fiveSlotRank e k * (s - 4 * a - (B - β)) / e ∧
    v = 4 * k * a / e + p

private theorem reaches_four (γ : ZMod 8) (h0 : γ ≠ 0) :
    γ = 4 ∨ γ + γ = 4 ∨ γ + γ + γ = 4 ∨ γ + γ + γ + γ = 4 := by
  revert γ
  decide

/-- Excluding the generator interval sharpens the finite five-slot arms. The
large-order arm is dominated by the period under the quadratic packing gate. -/
theorem packing_five_slot (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) {s β B : ℝ} (h4a : 4 * a ≤ s) (haβ : a ≤ β) (hβB : β ≤ B)
    (hF6 : 5 * s - 11 * a ≤ 1 + a) (hWlt : s - 4 * a < a)
    (hfloora : B - a < P (s - 3 * a)) (hfloor₈ : (s - 4 * a) / 8 < P (s - 3 * a))
    (hlarge : 3 * a * (s - 4 * a) / 32 ≤ (B - a) * (a - (s - 4 * a)))
    (hhole : ∀ᶠ n in U, ∀ z ∈ S n, ¬ (β * n ≤ z ∧ (z : ℝ) ≤ B * n)) :
    4 * leastWindow P s a 2 + P (s - 3 * a) ≤ a ∨
      ∃ e ∈ repeatOrders 420, ∃ k : ℕ, 1 ≤ k ∧ 4 * k + halfCount e ≤ e + 2 ∧
        1 ≤ fiveSlotRank e k ∧ P (s - 3 * a) ≤ fiveSlotRank e k * (s - 4 * a - (B - β)) / e ∧
        (∃ j : ℕ, 5 * j ≤ e + 3 ∧ ShortUpperPackingSupport U S a s e j) ∧
        4 * leastWindow P s a 2 + P (s - 3 * a) ≤ 4 * k * a / e + P (s - 3 * a) := by
  classical
  by_contra! hgt
  obtain ⟨hgt, hfin⟩ := hgt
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
  have heD : ¬ e ∣ 420 := fun h => by
    obtain ⟨n, hn, hDn⟩ := (hbn.and h420).exists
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
  let g := B - β
  have hW : 0 < W := by
    have hB := profile_sub_le hP.toIsProfile (show a ≤ s - 3 * a by linarith)
    have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
    linarith
  have hBt : B < s - 3 * a := by
    have hB := profile_sub_le hP.toIsProfile (show a ≤ s - 3 * a by linarith)
    have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
    linarith
  have hg : 0 ≤ g := sub_nonneg.mpr hβB
  have hWg : 0 ≤ W - g := by dsimp [g, W]; linarith
  have hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T 4 n → (z : ZMod e) ∈ A 4 := by
    filter_upwards [hev] with n hn z hz hzT
    rw [← hn.2.2 4]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hz hzT, ZMod.cast_natCast hn.1 z⟩
  have hsupport : ∃ j : ℕ, 5 * j ≤ e + 3 ∧ ShortUpperPackingSupport U S a s e j :=
    ⟨k₃, by omega, T 4, A 4, t 4, by simp [t], rfl, hTlim 4,
      (hev.and hlab).mono fun _ hn => ⟨hn.1.1, hn.2⟩⟩
  have hpack : e * p ≤ k₃ * (W - g) := by
    have hlow := Row3.window_layer hP (hTlim 4) hlab ha.le haβ (by simp [t]; linarith)
    have hhigh := Row3.window_layer hP (hTlim 4) hlab (ha.le.trans (haβ.trans hβB))
      hBt.le (by simp [t])
    have hflat := upperPacking_flat hP ha.le haβ hβB hhole
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
    change (P (s - 3 * a) - P B) * (e : ℝ) ≤ k₃ * (s - 3 * a - B) at hhigh
    dsimp [W, g]
    linear_combination hlow + hhigh + (e : ℝ) * hzero - (e : ℝ) * hflat
  have hpackW : e * p ≤ k₃ * W :=
    hpack.trans (mul_le_mul_of_nonneg_left (sub_le_self W hg) (Nat.cast_nonneg _))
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
    have hk₃' : (k₃ : ℝ) ≤ 1 := by exact_mod_cast (hk₃.trans_eq hk₂1)
    have hW' := mul_le_mul_of_nonneg_right hk₃' hW.le
    norm_num at hpackW
    nlinarith only [hfloor₈, hpackW, hW']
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
    have hpj : p ≤ fiveSlotRank e k₂ * (W - g) / e := by
      rw [le_div_iff₀ he']
      nlinarith only [hpack, mul_le_mul_of_nonneg_right hj' hWg]
    exact (hfin e (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he9, by omega⟩, heD⟩) k₂ hk₂ hf
      (hk₃1.trans hj) hpj hsupport).not_ge hV
  · have he32' : (32 : ℝ) ≤ e := by exact_mod_cast he32
    have hsum5' : 4 * (k₂ : ℝ) + k₃ ≤ e + 3 := by exact_mod_cast hsum5
    have hWa : 0 < a - W := sub_pos.mpr hWlt
    have hgain : 3 * a * W / 32 ≤ p * (a - W) :=
      hlarge.trans (mul_le_mul_of_nonneg_right hfloora.le hWa.le)
    have hgain' : (e : ℝ) * (3 * a * W / 32) ≤ (k₃ : ℝ) * W * (a - W) :=
      (mul_le_mul_of_nonneg_left hgain he'.le).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hpackW hWa.le)
    have hk₃a : (e : ℝ) * (3 * a / 32) ≤ (k₃ : ℝ) * (a - W) := by
      apply (mul_le_mul_iff_of_pos_right hW).mp
      nlinarith only [hgain']
    have hz := (le_div_iff₀ he').mp hz₂le
    have hcost : 4 * z₂ + p ≤ a := by
      apply (mul_le_mul_iff_of_pos_left he').mp
      nlinarith only [hz, hpackW, hk₃a, mul_le_mul_of_nonneg_right hsum5' ha.le,
        mul_le_mul_of_nonneg_right he32' ha.le]
    exact hgt.not_ge hcost

end Erdos361.Row24
