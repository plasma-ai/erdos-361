module

public import Erdos361.UpperBound.Rows.T6.DenseMass

import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical width and word inequalities for the tripled certificates -/

@[expose] public section

open Filter Topology

namespace Erdos361.A15

open Shared T6

/-- The normalized residue has a complete tail above this limiting height. -/
def ProfileTail (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) {d : ℕ}
    (u r : ZMod d) (height : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in U, ∀ z : ℕ,
    u * (z : ZMod d) = r → (height + ε) * n ≤ z → z ∈ S n

/-- An occupied nonzero label has first height at least the minimum scale. -/
theorem first_height_ge_minimum {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) {r : ℕ} (hr : r ∈ E) : a ≤ D.height r := by
  apply le_of_tendsto_of_tendsto hP.scale (D.first_limit r hr)
  filter_upwards [D.first_mem_min r hr] with n hn
  obtain ⟨⟨hx₀, -⟩, hxS, -⟩ := mem_labelMembers.mp hn.1
  have hle : leastPositive (S n) ≤ D.first r n := Nat.sInf_le ⟨hx₀, hxS⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg n)

/-- A word of first representatives whose complementary residue has a tail
must pay at least one minus that tail height. -/
theorem first_word_ge_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {d u k : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod d)) (hH : 0 ≤ H) {b r : ZMod d}
    (htail : ProfileTail U S (u : ZMod d) r H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b)
    (w : Fin k → ℕ) (hw : ∀ i, w i ∈ E) (hres : (∑ i, (w i : ZMod d)) + r = b) :
    1 - H ≤ ∑ i, D.height (w i) := by
  by_contra! hlt
  let ε : ℝ := (1 - H - ∑ i, D.height (w i)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let M (n : ℕ) := ∑ i, D.first (w i) n
  have hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 (∑ i, D.height (w i))) := by
    simp only [M, Nat.cast_sum, Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => D.first_limit (w i) (hw i)
  have hsmall := hM.eventually (gt_mem_nhds (show (∑ i, D.height (w i)) < 1 - H - ε by dsimp [ε]; linarith))
  have hfirst : ∀ᶠ n : ℕ in U, ∀ i : Fin k, D.first (w i) n ∈
      labelMembers (S n) ⌊s * n⌋₊ d ((u : ZMod d)⁻¹ * (w i : ZMod d)) :=
    (eventually_all.mpr fun i => (D.first_mem_min (w i) (hw i)).mono fun _ h => h.1)
  have hfalse : ∀ᶠ n : ℕ in U, False := by
    filter_upwards [hsmall, hfirst, htail ε hε, hb, hP.omits,
      hP.le_atTop (eventually_gt_atTop 0)] with n hsmallₙ hfirstₙ htailₙ hbₙ hn hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hMlt := (div_lt_iff₀ hn').mp hsmallₙ
    have hMle : M n ≤ n := by
      have hcap : (1 : ℝ) - H - ε ≤ 1 := by linarith
      have hMle' : (M n : ℝ) ≤ n := hMlt.le.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcap hn'.le)
      exact_mod_cast hMle'
    have hMS : M n ∈ S n := (S n).sum_mem fun i _ => (mem_labelMembers.mp (hfirstₙ i)).2.1
    have hrestS : n - M n ∈ S n := by
      apply htailₙ
      · have hsum : (u : ZMod d) * (M n : ZMod d) = ∑ i, (w i : ZMod d) := by
          simp only [M, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(mem_labelMembers.mp (hfirstₙ i)).2.2, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
        rw [Nat.cast_sub hMle, mul_sub, hbₙ, hsum, ← hres, add_sub_cancel_left]
      · rw [Nat.cast_sub hMle]
        linarith only [hMlt]
    exact hn (by simpa [Nat.sub_add_cancel hMle] using (S n).add_mem hrestS hMS)
  exact hfalse.exists.choose_spec

/-- The unweighted sum counts repeated labels according to their multiplicity. -/
theorem word_width_le_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {d u k : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod d)) (hH : 0 ≤ H) {b r : ZMod d}
    (htail : ProfileTail U S (u : ZMod d) r H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b)
    (w : Fin k → ℕ) (hw : ∀ i, w i ∈ E) (hres : (∑ i, (w i : ZMod d)) + r = b) :
    ∑ i, D.mass (w i) ≤ k * s - 1 + H := by
  have hpack := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => D.packing (w i) (hw i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpack
  linarith only [hpack, first_word_ge_of_tail D hP hu hH htail hb w hw hres]

/-- A label with an eligible pure target hit lies below the symmetric width
around its reciprocal, using any verified lower floor for its first height. -/
theorem width_le_symmetric {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s floor : ℝ} {d u h : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hd : 0 < d) (hh : 2 ≤ h)
    (hu : IsUnit (u : ZMod d)) {b : ZMod d}
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b)
    {r : ℕ} (hr : r ∈ E) (hf : floor ≤ D.height r) (hhit : (h : ZMod d) * r = b) :
    D.mass r ≤ max (s - 1 / (h : ℝ)) (1 / (h : ℝ) - floor) := by
  let ρ := max (s - 1 / (h : ℝ)) (1 / (h : ℝ) - floor)
  let lo := 1 / (h : ℝ) - ρ
  let v : ZMod d := (u : ZMod d)⁻¹ * (r : ZMod d)
  let X (n : ℕ) := labelMembers (S n) ⌊s * n⌋₊ d v
  let θ (n : ℕ) := max 0 (lo * n - (D.first r n : ℝ))
  have hρ : 0 ≤ ρ := by
    have hfloor := hf.trans (D.height_mem r hr).2
    by_contra! h
    change max _ _ < 0 at h
    linarith [(max_lt_iff.mp h).1, (max_lt_iff.mp h).2]
  have hlo : lo ≤ D.height r := by dsimp [lo]; linarith [le_max_right (s - 1 / (h : ℝ)) (1 / (h : ℝ) - floor)]
  have hhi : s ≤ 1 / (h : ℝ) + ρ := by linarith [le_max_left (s - 1 / (h : ℝ)) (1 / (h : ℝ) - floor)]
  have hres : ∀ᶠ n : ℕ in U, (h : ZMod d) * v = n := by
    filter_upwards [hb] with n hn
    apply hu.mul_left_cancel
    rw [mul_left_comm (u : ZMod d) (h : ZMod d), show (u : ZMod d) * v = r by
      dsimp [v]; rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul], hhit, hn]
  have hθ : Tendsto (fun n => θ n / n) U (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := lo)).sub (D.first_limit r hr))
    rw [max_eq_left (sub_nonpos.mpr hlo)] at hlim
    refine hlim.congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    dsimp [θ]
    rw [← max_div_div_right hn'.le, zero_div, sub_div, mul_div_cancel_right₀ _ hn'.ne']
  have hX : ∀ᶠ n in U, ∀ z ∈ X n, z ∈ S n ∧ (z : ZMod d) = v ∧
      (1 / (h : ℝ) - ρ) * n - θ n ≤ z ∧ (z : ℝ) ≤ (1 / (h : ℝ) + ρ) * n + θ n := by
    filter_upwards [D.first_mem_min r hr] with n hn
    intro z hz
    obtain ⟨hzT, hzS, hzL⟩ := mem_labelMembers.mp hz
    have hfst : (D.first r n : ℝ) ≤ z := by exact_mod_cast hn.2 z hz
    have hfloor := (Nat.cast_le.mpr hzT.2).trans (Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n)))
    have hθ₀ : 0 ≤ θ n := le_max_left _ _
    have hθ₁ : lo * n - (D.first r n : ℝ) ≤ θ n := le_max_right _ _
    refine ⟨hzS, hzL, by change lo * n - θ n ≤ z; linarith, ?_⟩
    exact hfloor.trans ((mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg n)).trans (le_add_of_nonneg_right hθ₀))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (D.mass r / d)) := by
    refine ((D.mass_limit r).div_const (d : ℝ)).congr' (Eventually.of_forall fun n => ?_)
    change (d : ℝ) * (X n).card / n / d = _
    field_simp
  exact (div_le_div_iff_of_pos_right hd').mp (labelWidth_le_radius hd hh v hρ hP.le_atTop hP.omits hres hX hθ hmass)


private theorem double_zeroLabel_card {S : AddSubmonoid ℕ} {d n M E : ℕ} (hE : E ≤ n)
    (hn : n ∉ S) (hM : M ∈ S) (hlabel : (M : ZMod d) = n) :
    2 * (d : ℤ) * (labelMembers S E d 0).card ≤
      2 * max (E : ℤ) ((n : ℤ) - M) - ((n : ℤ) - M) + d := by
  classical
  let L := labelMembers S E d 0
  let A := L.image (fun z => M + z)
  let B := L.image (fun z => n - z)
  have hA : A.card = L.card := Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hB : B.card = L.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hx' := (mem_labelMembers.mp hx).1.2
    have hy' := (mem_labelMembers.mp hy).1.2
    dsimp at h
    omega
  have hab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz hw
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hw
    have hy' := (mem_labelMembers.mp hy).1.2
    have hsum : M + x + y = n := by omega
    exact hn (hsum ▸ S.add_mem (S.add_mem hM (mem_labelMembers.mp hx).2.1) (mem_labelMembers.mp hy).2.1)
  have hclass {z : ℕ} (hz : z ∈ A ∪ B) : (z : ZMod d) = n := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [Nat.cast_add, hlabel, (mem_labelMembers.mp hx).2.2, add_zero]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      rw [Nat.cast_sub ((mem_labelMembers.mp hy).1.2.trans hE), (mem_labelMembers.mp hy).2.2, sub_zero]
  have hpack := mul_card_le_of_modEq (F := A ∪ B) (A := min (M : ℤ) (n - E))
    (B := max ((M : ℤ) + E) n) (fun z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        have hx' : (x : ℤ) ≤ E := by exact_mod_cast (mem_labelMembers.mp hx).1.2
        push_cast
        exact ⟨(min_le_left _ _).trans (by omega), (show (M : ℤ) + x ≤ M + E by omega).trans (le_max_left _ _)⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        have hy' := (mem_labelMembers.mp hy).1.2
        rw [Nat.cast_sub (hy'.trans hE)]
        exact ⟨(min_le_right _ _).trans (by omega), (show (n : ℤ) - y ≤ n by omega).trans (le_max_right _ _)⟩)
    fun x hx y hy => (ZMod.natCast_eq_natCast_iff x y d).mp ((hclass hx).trans (hclass hy).symm)
  rw [Finset.card_union_of_disjoint hab, hA, hB] at hpack
  push_cast at hpack
  by_cases h : (n : ℤ) - M ≤ E
  · rw [max_eq_left (show (n : ℤ) ≤ M + E by omega), min_eq_right (show (n : ℤ) - E ≤ M by omega),
      max_eq_right (by omega)] at hpack
    rw [max_eq_left h]
    linarith only [hpack]
  · rw [max_eq_right (show (M : ℤ) + E ≤ n by omega), min_eq_left (show (M : ℤ) ≤ n - E by omega),
      max_eq_right (by omega)] at hpack
    rw [max_eq_right (le_of_not_ge h)]
    linarith only [hpack]

/-- A word hitting the target residue charges twice the zero-class width
against the first available tail in that class. -/
theorem zero_receiver_word_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {d u k : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod d)) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hH : s ≤ H) {b : ZMod d} (htail : ProfileTail U S (u : ZMod d) 0 H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b)
    (w : Fin k → ℕ) (hw : ∀ i, w i ∈ E) (hres : (∑ i, (w i : ZMod d)) = b) :
    2 * D.mass 0 + ∑ i, D.mass (w i) ≤ k * s - 1 + 2 * H := by
  let M (n : ℕ) := ∑ i, D.first (w i) n
  let F (n : ℕ) := ⌊s * n⌋₊
  let Hword := ∑ i, D.height (w i)
  have hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 Hword) := by
    simp only [M, Hword, Nat.cast_sum, Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => D.first_limit (w i) (hw i)
  have hF : Tendsto (fun n => (F n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have hfirst : ∀ᶠ n : ℕ in U, ∀ i : Fin k, D.first (w i) n ∈
      labelMembers (S n) (F n) d ((u : ZMod d)⁻¹ * (w i : ZMod d)) :=
    (eventually_all.mpr fun i => (D.first_mem_min (w i) (hw i)).mono fun _ h => h.1)
  have hword : ∀ᶠ n : ℕ in U, M n ∈ S n ∧ (M n : ZMod d) = n := by
    filter_upwards [hfirst, hb] with n hfirstₙ hbₙ
    refine ⟨(S n).sum_mem fun i _ => (mem_labelMembers.mp (hfirstₙ i)).2.1, hu.mul_left_cancel ?_⟩
    rw [hbₙ, ← hres]
    simp only [M, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(mem_labelMembers.mp (hfirstₙ i)).2.2, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hdn : Tendsto (fun n : ℕ => (d : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left hP.le_atTop
  have hμ := (D.mass_limit 0).const_mul 2
  have hshift := hone.sub hM
  have hlim := (((hF.max hshift).const_mul 2).sub hshift).add hdn
  simp only [add_zero] at hlim
  have hMbound : 2 * D.mass 0 ≤ 2 * max s (1 - Hword) - (1 - Hword) := by
    refine le_of_tendsto_of_tendsto hμ hlim ?_
    filter_upwards [hword, hP.omits] with n hwordₙ hn
    have hFE : F n ≤ n := by
      have h := (Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg (α := ℝ) n))).trans
        (by simpa using mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) n))
      exact_mod_cast h
    have h := double_zeroLabel_card hFE hn hwordₙ.1 hwordₙ.2
    have h' : 2 * (d : ℝ) * (labelMembers (S n) (F n) d 0).card ≤
        2 * max (F n : ℝ) ((n : ℝ) - M n) - ((n : ℝ) - M n) + d := by exact_mod_cast h
    have hdiv := div_le_div_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) n)
    simpa only [F, Nat.cast_zero, mul_zero, mul_assoc, mul_div_assoc, add_div, sub_div,
      ← max_div_div_right (Nat.cast_nonneg (α := ℝ) n)] using hdiv
  have htailWord := first_word_ge_of_tail D hP hu (hs.trans hH) htail hb w hw (by simpa using hres)
  have hi : max s (1 - Hword) ≤ H := max_le hH (by linarith [htailWord])
  have hpack := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => D.packing (w i) (hw i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpack
  linarith only [hMbound, hi, hpack]

end Erdos361.A15
