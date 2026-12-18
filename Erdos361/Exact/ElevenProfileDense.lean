module

public import Erdos361.Exact.ElevenProfileDefs
public import Erdos361.UpperBound.Rows.T6.DenseConductor
import Erdos361.Certificates.T6Dense.Ramp
import Erdos361.UpperBound.Rows.Row20.DenseReflection
import Erdos361.UpperBound.Rows.T6.DenseWidths
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality in the dense order-eleven estimate at three tenths

The width bounds on the nonzero classes leave room for equality
only if the zero class fills its entire interval. For late label
eight the reflected counts are applied before adding the zero class.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Erdos361.Certificates.Dense (Admissible conductor Exceptional LateEleven)
open Shared T6

private theorem late_pair_card {S : AddSubmonoid ℕ} {n T H : ℕ} {v : ZMod 11}
    (hn : n ∉ S) (hv : v = n) (hlo : n / 10 ≤ H) (hhi : 10 * T ≤ 3 * n)
    (hT : T ≤ H)
    (h₈ : ∀ x ∈ labelMembers S T 11 (v * 8), n ≤ 3 * x + H)
    (h₁₀ : ∀ x ∈ labelMembers S T 11 (v * 10), n ≤ 9 * x + H) :
    110 * ((labelMembers S T 11 (v * 8)).card + (labelMembers S T 11 (v * 10)).card) +
      n ≤ 10 * H + 999 := by
  let A := labelMembers S T 11 (v * 8)
  let B := labelMembers S T 11 (v * 10)
  let E := B.filter (· < n / 10)
  let R := B.filter (n / 10 ≤ ·)
  have hR (z : ℕ) (hz : z ∈ R) :
      z ∈ S ∧ n / 10 ≤ z ∧ z ≤ H ∧ (z : ZMod 11) = v * 10 := by
    obtain ⟨hzB, hzL⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨_, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hzB
    exact ⟨hzS, hzL, hzT.trans hT, hzr⟩
  have ha : (3 : ZMod 11) * (v * 8) + v * 10 = n := calc
    _ = 34 * v := by ring
    _ = _ := by rw [show (34 : ZMod 11) = 1 by decide, one_mul, hv]
  have he : (9 : ZMod 11) * (v * 10) + v * 10 = n := calc
    _ = 100 * v := by ring
    _ = _ := by rw [show (100 : ZMod 11) = 1 by decide, one_mul, hv]
  have ha' := Row20.reflection_charge hn hlo (k := 3) (by decide) ha (A := A) (R := R)
    (fun x hx => by
      obtain ⟨⟨_, hxT⟩, hxS, hxr⟩ := mem_labelMembers.mp hx
      exact ⟨hxS, h₈ x hx, by omega, hxr⟩) hR
  have he' := Row20.reflection_charge hn hlo (k := 9) (by decide) he (A := E) (R := R)
    (fun x hx => by
      obtain ⟨hxB, hxL⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hxS, hxr⟩ := mem_labelMembers.mp hxB
      exact ⟨hxS, h₁₀ x hxB, by omega, hxr⟩) hR
  have hsplit : E.card + R.card = B.card := by
    simpa [E, R, not_lt] using Finset.card_filter_add_card_filter_not (s := B) (· < n / 10)
  change 110 * (A.card + B.card) + n ≤ 10 * H + 999
  push_cast at ha' he'
  omega

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem late_pair_limit {u : ℕ}
    (D : DenseMassData U S P a (3 / 10) 11 u {8, 9, 10})
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod 11))
    (htail : DenseConductor U S 11)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = (1 : ℕ))
    (h8 : 1 - 3 / 10 ≤ 3 * D.height 8) :
    D.mass 8 + D.mass 10 ≤ 1 / 5 := by
  have hw := D.word_bound_on hP (by decide) hu htail hb (L := {10}) (by simp)
    (fun _ => 10) (by norm_num)
  norm_num [conductor] at hw
  have h10 : 1 - 3 / 10 ≤ 9 * D.height 10 := by linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  let H (n : ℕ) := ⌊(3 / 10 + ε) * n⌋₊
  let T (n : ℕ) := ⌊(3 / 10 : ℝ) * n⌋₊
  have hH : Tendsto (fun n => (H n : ℝ) / n) U (𝓝 (3 / 10 + ε)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (by positivity)))
  have hstart (r k : ℕ) (hr : r ∈ ({8, 9, 10} : Finset ℕ))
      (hk : 1 - 3 / 10 ≤ k * D.height r) :
      ∀ᶠ n : ℕ in U, ∀ x ∈ labelMembers (S n) (T n) 11 ((u : ZMod 11)⁻¹ * r),
        n ≤ k * x + H n := by
    have ht := ((D.first_limit r hr).const_mul (k : ℝ)).add hH
    have hlt : 1 < (k : ℝ) * D.height r + (3 / 10 + ε) := by linarith
    filter_upwards [ht.eventually (lt_mem_nhds hlt), D.first_mem_min r hr,
      hP.le_atTop (eventually_gt_atTop 0)] with n h nfirst hn
    intro x hx
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [← mul_div_assoc, ← add_div, lt_div_iff₀ hn', one_mul] at h
    have hm : n < k * D.first r n + H n := by exact_mod_cast h
    exact hm.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left k (nfirst.2 x hx)) _)
  have herr : Tendsto (fun n : ℕ => (999 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 999).mono_left hP.le_atTop
  have hlim := le_of_tendsto_of_tendsto
    ((((D.mass_limit 8).add (D.mass_limit 10)).const_mul 10).add (tendsto_const_nhds (x := (1 : ℝ))))
    ((hH.const_mul 10).add herr) (by
      filter_upwards [hP.omits, hb, hP.le_atTop (eventually_gt_atTop 0),
        hstart 8 3 (by simp) (by norm_num; linarith),
        hstart 10 9 (by simp) (by norm_num; linarith)] with n hn hbn hn0 hf8 hf10
      have hT : T n ≤ H n := Nat.floor_mono
        (mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) / 10 ≤ 3 / 10 + ε) (Nat.cast_nonneg n))
      have hlow : n / 10 ≤ H n := by
        refine Nat.le_floor ?_
        have hsmall : 10 * (↑(n / 10 : ℕ) : ℝ) ≤ n := by
          exact_mod_cast (show 10 * (n / 10) ≤ n by omega)
        linarith [mul_pos hε (show (0 : ℝ) < n by exact_mod_cast hn0)]
      have hhigh : 10 * T n ≤ 3 * n := by
        have hfloor : (T n : ℝ) ≤ 3 / 10 * n := Nat.floor_le (by positivity)
        exact_mod_cast (show (10 : ℝ) * T n ≤ 3 * n by linarith)
      have hv : (u : ZMod 11)⁻¹ = (n : ZMod 11) :=
        ZMod.inv_eq_of_mul_eq_one 11 _ _ (by simpa using hbn)
      have hcard := late_pair_card hn hv hlow hhigh hT (by simpa only [Nat.cast_ofNat] using hf8)
        (by simpa only [Nat.cast_ofNat] using hf10)
      have hc := Nat.cast_le (α := ℝ) |>.mpr hcard
      push_cast at hc ⊢
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
      have hdiv := div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)
      simp only [add_div, mul_div_assoc, div_self hn', T] at hdiv ⊢
      linarith only [hdiv])
  linarith

private theorem dense_nonzero_bound {u : ℕ} {E : Finset ℕ}
    (D : DenseMassData U S P a (3 / 10) 11 u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod 11))
    (hE : E ⊆ Finset.Ioo 0 11) (hadm : Admissible 11 1 E)
    (htail : DenseConductor U S 11)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = (1 : ℕ)) :
    ∑ r ∈ E, D.mass r ≤ 3 / 10 := by
  have hl : Row20.left ≤ 3 / 10 := by norm_num [Row20.left]
  by_cases hex : Exceptional 11 E
  · have h₉ : 9 ∈ E := by rcases hex.2 with h | h <;> simp [h]
    have h9 := D.mass_le_pure_width hP hl (by decide) (by decide) hu htail hb hadm
      (h := 5) h₉ (by decide) (by decide)
    norm_num at h9
    rcases hex.2 with he | he
    · subst E
      have h10 := D.mass_le_pure_width hP hl (by decide) (by decide) hu htail hb hadm
        (r := 10) (h := 10) (by simp) (by decide) (by decide)
      norm_num [Finset.sum_insert] at h10 ⊢
      linarith
    · subst E
      norm_num [Finset.sum_insert]
      by_cases h8 : 1 - 3 / 10 ≤ 3 * D.height 8
      · linarith [late_pair_limit D hP hu htail hb h8]
      let h₁ (r : ℕ) := if r = 8 then 3 else if r = 10 then 1 else 0
      let h₂ (r : ℕ) := if r = 8 ∨ r = 9 then 2 else 0
      have hw₁ := D.word_bound hP (by decide) hu htail hb h₁
        (by norm_num [h₁, Finset.sum_insert])
      have hw₂ := D.word_bound hP (by decide) hu htail hb h₂
        (by norm_num [h₂, Finset.sum_insert])
      norm_num [h₁, h₂, Finset.sum_insert, conductor] at hw₁ hw₂
      linarith [D.packing 8 (by simp), D.packing 9 (by simp), D.packing 10 (by simp)]
  · have hw := D.widthsHold hP hl (by decide) (by decide) hu htail hb hadm (by simp [LateEleven])
    have hcert := Erdos361.Certificates.T6Dense.ramp_width (Or.inl ⟨rfl, rfl⟩)
      hE hadm hex hw hl le_rfl
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hcert
    norm_num at hcert
    linarith

/-- On the order-eleven conductor branch, achieving the leading mass
forces the full density of multiples of eleven in the prefix. -/
theorem eleven_profile_dense (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n) (hnot : ∀ᶠ n in U, ¬11 ∣ n)
    (hm : 3 / 55 ≤ P (3 / 10)) (htail : DenseConductor U S 11) :
    ElevenFull U S 11 := by
  have hs : (0 : ℝ) ≤ 3 / 10 := by norm_num
  obtain ⟨b, u, E, _, hb, hbd, -, hu, hE, hadm, hrealize⟩ :=
    denseLabels_of_conductor hP hs le_rfl (by decide) (by decide) hS hnot htail
  have h1 : b = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hbd with h | h
    · exact h
    · omega
  subst b
  have hu' := (ZMod.isUnit_iff_coprime u 11).mpr hu
  obtain ⟨D⟩ := denseMassData_of_labels hP hs (by decide : 0 < 11) hu' hE
    (hrealize.mono fun _ h => h.2)
  have hbound := dense_nonzero_bound D hP hu' hE hadm htail (hrealize.mono fun _ h => h.1)
  have h0 : 0 ∉ E := fun h => (Finset.mem_Ioo.mp (hE h)).1.false
  have hmass := D.total
  rw [Finset.sum_insert h0] at hmass
  norm_num at hmass
  have ha : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun _ => by positivity)
  have heq : D.mass 0 = 3 / 10 := by linarith [D.zero_mass, le_min ha hs]
  simpa [ElevenFull, heq] using D.mass_limit 0

end Erdos361.Reciprocal
