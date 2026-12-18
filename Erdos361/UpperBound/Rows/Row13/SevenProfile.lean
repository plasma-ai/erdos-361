module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row13.SevenClass
import Erdos361.UpperBound.Rows.Row13.SevenMass
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The order-seven physical tail rules out excess -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361

/-- A word of first representatives that reaches the reflected tail pays the full
complementary budget. A missing label has cost at least one and cannot invalidate the
budget inequality. -/
private theorem seven_word_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s ℓ : ℝ} {b : ZMod 7} (C : Finset (ZMod 7)) (F : ℕ → ℝ)
    (hP : StandingProfile U S P a) (hℓ : ℓ < 1)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = b) (hF : Tendsto (fun n => F n / n) U (𝓝 (1 - ℓ)))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 7) ∈ C → F n ≤ z → z ∈ S n)
    {k : ℕ} (r : Fin k → ZMod 7) (z : Fin k → ℝ) (hr : b - ∑ i, r i ∈ C)
    (hz : ∀ i, Tendsto (fun n => (row13_firstLabel (S n) n ⌊s * n⌋₊ (r i) : ℝ) / n) U (𝓝 (z i))) :
    ℓ ≤ ∑ i, z i := by
  let m (i : Fin k) (n : ℕ) := row13_firstLabel (S n) n ⌊s * n⌋₊ (r i)
  have hns := hP.le_atTop (eventually_gt_atTop 0)
  have hFn : Tendsto (fun n : ℕ => ((n : ℝ) - F n) / n) U (𝓝 ℓ) := by
    have h := hF.const_sub 1
    rw [show 1 - (1 - ℓ) = ℓ by ring] at h
    refine h.congr' ?_
    filter_upwards [hns] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [sub_div, div_self hn']
  have hFpos := hF.eventually (lt_mem_nhds (show 0 < 1 - ℓ by linarith))
  have hzlim : Tendsto (fun n => ∑ i, (m i n : ℝ) / n) U (𝓝 (∑ i, z i)) :=
    tendsto_finsetSum _ fun i _ => hz i
  refine le_of_tendsto_of_tendsto hFn hzlim ?_
  filter_upwards [hns, hFpos, hP.omits, hb, htail] with n hn hFpos hnS hbn htn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hF₀ : 0 ≤ F n := by simpa using ((lt_div_iff₀ hn').mp hFpos).le
  rw [← Finset.sum_div, div_le_div_iff_of_pos_right hn']
  by_contra! h
  let M := ∑ i, m i n
  have hM : (M : ℝ) < n - F n := by simpa only [M, Nat.cast_sum] using h
  have hMn : M < n := by exact_mod_cast (show (M : ℝ) < n by linarith)
  have hm (i : Fin k) : m i n ∈ labelMembers (S n) ⌊s * n⌋₊ 7 (r i) := by
    have hle : m i n ≤ M := Finset.single_le_sum (f := fun i => m i n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    exact row13_firstLabel_mem (hle.trans_lt hMn)
  have hMcast : (M : ZMod 7) = ∑ i, r i := by
    dsimp only [M]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (Shared.mem_labelMembers.mp (hm i)).2.2
  have hMS : M ∈ S n := (S n).sum_mem fun i _ => (Shared.mem_labelMembers.mp (hm i)).2.1
  have hterm : n - M ∈ S n := by
    apply htn
    · rwa [Nat.cast_sub hMn.le, hMcast, hbn]
    · rw [Nat.cast_sub hMn.le]
      linarith
  exact hnS (by simpa [Nat.sub_add_cancel hMn.le] using (S n).add_mem hterm hMS)

/-- On the order-seven quotient, reflection and the four support cases bound the full
prefix by one quarter of the cutoff. -/
theorem row13_orderSeven_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s ℓ : ℝ} {b : ZMod 7} (C : Finset (ZMod 7)) (F : ℕ → ℝ)
    (hP : StandingProfile U S P a) (ha : 0 ≤ a) (has : 3 * a ≤ s)
    (hs0 : 1 / 3 ≤ s) (hs1 : s ≤ 2 / 5) (hbudget : 1 - s - a / 2 ≤ ℓ)
    (hℓ : 17 * s / 12 ≤ ℓ) (hℓ₁ : ℓ < 1) (hC0 : 0 ∈ C) (hCsize : C.card = 3)
    (hCmiss : b ∉ C + C) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = b)
    (hF : Tendsto (fun n => F n / n) U (𝓝 (1 - ℓ)))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 7) ∈ C → F n ≤ z → z ∈ S n) :
    P s ≤ s / 4 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hCmiss (by simpa using Finset.add_mem_add hC0 hC0)
  have h6 : (6 : ZMod 7) ≠ 0 := by decide
  let c := (6 : ZMod 7) / b
  have hc : c ≠ 0 := div_ne_zero h6 hb0
  let g (x : ZMod 7) := c * x
  let f (x : ZMod 7) := c⁻¹ * x
  have hgf (x : ZMod 7) : g (f x) = x := by
    simp only [g, f, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hfg (x : ZMod 7) : f (g x) = x := by
    simp only [g, f, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hg : Function.Injective g := fun x y h => by rw [← hfg x, h, hfg]
  have hf : Function.Injective f := fun x y h => by rw [← hgf x, h, hgf]
  have hg0 : g 0 = 0 := mul_zero _
  have hgb : g b = 6 := div_mul_cancel₀ _ hb0
  have hgadd (x y : ZMod 7) : g (x + y) = g x + g y := mul_add ..
  have hgsub (x y : ZMod 7) : g (x - y) = g x - g y := mul_sub ..
  have hgnsmul (j : ℕ) (x : ZMod 7) : g (j • x) = j • g x := by
    simp only [g, nsmul_eq_mul]
    ring
  let C' := C.image g
  have hC'0 : 0 ∈ C' := Finset.mem_image.mpr ⟨0, hC0, hg0⟩
  have hC'card : C'.card = 3 := (Finset.card_image_of_injective _ hg).trans hCsize
  have hC'miss : (6 : ZMod 7) ∉ C' + C' := by
    intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp h
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    have hs : x' + y' = b := hg (by rw [hgadd, hxy, hgb])
    exact hCmiss (hs ▸ Finset.add_mem_add hx' hy')
  obtain ⟨j, hj⟩ := row13_sevenSupport_complete C' hC'0 hC'card hC'miss
  have hCmem (x : ZMod 7) : x ∈ C ↔ g x ∈ row13_sevenSupport j := by
    rw [← hj]
    exact ⟨fun hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩, fun hx => by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      exact hg hyx ▸ hy⟩
  let r (i : Fin 3) := f (row13_sevenLabels j i).1
  let h (i : Fin 3) := (row13_sevenLabels j i).2.1
  let k (i : Fin 3) := (row13_sevenLabels j i).2.2
  have hrInj : Function.Injective r := hf.comp (row13_sevenLabels_injective j)
  have hrSpec (i : Fin 3) :
      h i • r i = b ∧ b - k i • r i ∈ C ∧
        0 < h i ∧ 0 < k i ∧ ((h i = 2 ∧ k i = 2) ∨ 4 * k i ≤ 3 * h i) := by
    have hspec := (row13_sevenLabels_spec j).2 i
    change (h i : ZMod 7) * (row13_sevenLabels j i).1 = 6 ∧
      6 - (k i : ZMod 7) * (row13_sevenLabels j i).1 ∈ row13_sevenSupport j ∧ _ at hspec
    have hgr : g (r i) = (row13_sevenLabels j i).1 := hgf _
    refine ⟨hg ?_, (hCmem _).mpr ?_, hspec.2.2⟩
    · rw [hgnsmul, hgb, hgr, nsmul_eq_mul]
      exact hspec.1
    · rw [hgsub, hgnsmul, hgb, hgr, nsmul_eq_mul]
      exact hspec.2.1
  have hLabels (r' : ZMod 7) (hr0 : r' ≠ 0) (hrC : b - r' ∉ C) : ∃ i, r i = r' := by
    have hgr0 : g r' ≠ 0 := fun h => hr0 (hg (h.trans hg0.symm))
    have hgrC : 6 - g r' ∉ row13_sevenSupport j := by
      intro hm
      apply hrC
      apply (hCmem _).mpr
      rwa [hgsub, hgb]
    obtain ⟨i, hi⟩ := ((row13_sevenLabels_spec j).1 (g r')).mp ⟨hgr0, hgrC⟩
    exact ⟨i, by simp only [r, hi, hfg]⟩
  have hr0 (i : Fin 3) : r i ≠ 0 := by
    have h := ((row13_sevenLabels_spec j).1 (row13_sevenLabels j i).1).mpr ⟨i, rfl⟩
    intro heq
    apply h.1
    have hgr : g (r i) = (row13_sevenLabels j i).1 := hgf _
    rw [← hgr, heq, hg0]
  let E (n : ℕ) := ⌊s * n⌋₊
  let m (i : Fin 3) (n : ℕ) := row13_firstLabel (S n) n (E n) (r i)
  have hE (n : ℕ) : (E n : ℝ) ≤ s * n :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  have hEn (n : ℕ) : E n ≤ n := by
    exact_mod_cast (show (E n : ℝ) ≤ (n : ℝ) from (hE n).trans (by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (show s ≤ 1 by linarith) (Nat.cast_nonneg (α := ℝ) n))))
  have hns := hP.le_atTop (eventually_gt_atTop 0)
  have hxB (i : Fin 3) : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
      Tendsto (fun n => (m i n : ℝ) / n) U (𝓝 z) := by
    apply Shared.boundedTendsto
    filter_upwards [hns] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨by positivity, (div_le_iff₀ hn').mpr ?_⟩
    rw [one_mul]
    apply Nat.cast_le.mpr
    by_cases hne : (labelMembers (S n) (E n) 7 (r i)).Nonempty
    · dsimp only [m]
      rw [row13_firstLabel, dite_eq_left hne]
      exact (Shared.mem_labelMembers.mp ((labelMembers (S n) (E n) 7 (r i)).min'_mem hne)).1.2.trans
        (hEn n)
    · simp [m, row13_firstLabel, hne]
  choose z hz₀ hz₁ hz using hxB
  have hCost (i : Fin 3) : ℓ ≤ (k i : ℝ) * z i := by
    have h := seven_word_cost C F hP hℓ₁ hb hF htail (fun _ : Fin (k i) => r i) (fun _ => z i)
      (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using (hrSpec i).2.1)
      (fun _ => hz i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hPair (u v : Fin 3) (hPair : 6 - ((row13_sevenLabels j u).1 + (row13_sevenLabels j v).1)
      ∈ row13_sevenSupport j) : ℓ ≤ z u + z v := by
    have hhit : b - (r u + r v) ∈ C := by
      apply (hCmem _).mpr
      simpa only [hgsub, hgadd, hgb, r, hgf] using hPair
    have h := seven_word_cost C F hP hℓ₁ hb hF htail ![r u, r v] ![z u, z v]
      (by simpa [Fin.sum_univ_two] using hhit) (fun i => by
        fin_cases i
        · exact hz u
        · exact hz v)
    simpa [Fin.sum_univ_two] using h
  let X (n : ℕ) := labelMembers (S n) (E n) 7 (0 : ZMod 7)
  let V (i : Fin 3) (n : ℕ) := labelMembers (S n) (row13_earlyCut n (E n) (h i)) 7 (r i)
  let W (i : Fin 3) (n : ℕ) := row13_lateMembers (S n) n (E n) (h i) (r i)
  have hBound (G : ℕ → Finset ℕ) (hG : ∀ n, G n ⊆ Finset.Icc 1 (E n)) :
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ 3 ∧
        Tendsto (fun n => (7 : ℝ) * (G n).card / n) U (𝓝 q) := by
    apply Shared.boundedTendsto
    filter_upwards [hns] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcard : (G n).card ≤ E n := (Finset.card_le_card (hG n)).trans_eq (by simp)
    have hcard' : ((G n).card : ℝ) ≤ E n := by exact_mod_cast hcard
    refine ⟨by positivity, (div_le_iff₀ hn').mpr ?_⟩
    nlinarith [hE n, mul_le_mul_of_nonneg_right (show 7 * s ≤ 3 by linarith) hn'.le]
  obtain ⟨ρ, hρ₀, -, hρ⟩ := hBound X fun n w hw => Finset.mem_Icc.mpr (Shared.mem_labelMembers.mp hw).1
  have hμ (i : Fin 3) := hBound (V i) (fun n w hw => by
    have hn := (Shared.mem_labelMembers.mp hw).1
    exact Finset.mem_Icc.mpr ⟨hn.1, hn.2.trans (min_le_left _ _)⟩)
  have hL (i : Fin 3) := hBound (W i) (fun n w hw =>
    Finset.mem_Icc.mpr (Shared.mem_labelMembers.mp (Finset.mem_filter.mp hw).1).1)
  choose μ hμ₀ hμ₁ hμ using hμ
  choose L hL₀ hL₁ hL using hL
  have hρ₁ : ρ ≤ s := by
    have hθ : Tendsto (fun n : ℕ => (7 : ℝ) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
    have H := (tendsto_const_nhds (x := s)).add hθ
    rw [add_zero] at H
    refine le_of_tendsto_of_tendsto hρ H ?_
    filter_upwards [hns] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    have hC : 7 * (X n).card ≤ E n + 7 := by
      simpa only [Nat.sub_zero] using card_mul_le_of_same_label (lo := 0) (hi := E n)
        (by decide : 0 < 7) (X n) 0 (fun w hw =>
          ⟨Nat.zero_le _, (Shared.mem_labelMembers.mp hw).1.2, (Shared.mem_labelMembers.mp hw).2.2⟩)
    have hC' : (7 : ℝ) * (X n).card ≤ (E n : ℝ) + 7 := by exact_mod_cast hC
    rw [add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith [hE n]
  have hEst (i : Fin 3) := row13_sevenClass_estimate hP ha has hs0 hs1 hbudget hb
    (hrSpec i).1 (hrSpec i).2.2.1 (hrSpec i).2.2.2.2 (hz₀ i) (hCost i) (hz i) (hμ i) (hL i) hρ
  have hallowed : ∀ᶠ n in U, ∀ w ∈ S n, w ≤ E n → (w : ZMod 7) = 0 ∨ ∃ i, r i = w := by
    have hFn := hF.eventually (gt_mem_nhds (show 1 - ℓ < 1 - s by linarith))
    filter_upwards [hns, hFn, hP.omits, hb, htail] with n hn hFn hnS hbn htn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn'] at hFn
    intro w hw hwE
    by_cases hw0 : (w : ZMod 7) = 0
    · exact Or.inl hw0
    · refine Or.inr (hLabels w hw0 ?_)
      intro hwC
      have hw' : (w : ℝ) ≤ E n := by exact_mod_cast hwE
      have hwn : w ≤ n := hwE.trans (hEn n)
      have hcomp := htn (n - w) (by rwa [Nat.cast_sub hwn, hbn])
        (by rw [Nat.cast_sub hwn]; nlinarith [hE n])
      exact hnS (by simpa [Nat.sub_add_cancel hwn] using (S n).add_mem hcomp hw)
  have hcount : 7 * P s ≤ ρ + ∑ i, (μ i + L i) := by
    let D := Finset.univ.image r
    have hD0 : (0 : ZMod 7) ∉ D := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hr0 i hi
    have hcountF : ∀ᶠ n in U, semigroupPrefixCard (S n) (E n) =
        (X n).card + ∑ i, ((V i n).card + (W i n).card) := by
      filter_upwards [hallowed] with n hn
      unfold semigroupPrefixCard
      rw [Finset.card_eq_sum_card_fiberwise (f := fun w : ℕ => (w : ZMod 7)) (t := insert 0 D) ?_]
      · have heq (r' : ZMod 7) : (((Finset.Icc 1 (E n)).filter (· ∈ S n)).filter
            (fun w : ℕ => (w : ZMod 7) = r')) = labelMembers (S n) (E n) 7 r' := by
          ext w
          simp only [Finset.mem_filter, Shared.mem_labelMembers, Finset.mem_Icc]
          tauto
        simp_rw [heq]
        rw [Finset.sum_insert hD0, Finset.sum_image (fun _ _ _ _ heq => hrInj heq)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [← row13_card_label_split (S n) n (E n) (h i) (r i)]
      · intro w hw
        obtain ⟨hwB, hwS⟩ := Finset.mem_filter.mp hw
        rcases hn w hwS (Finset.mem_Icc.mp hwB).2 with h | ⟨i, hi⟩
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
    have hSum : Tendsto (fun n => ∑ i, ((7 : ℝ) * (V i n).card / n + 7 * (W i n).card / n)) U
        (𝓝 (∑ i, (μ i + L i))) := tendsto_finsetSum _ fun i _ => (hμ i).add (hL i)
    refine le_of_tendsto_of_tendsto ((hP.tendsto s).const_mul 7) (hρ.add hSum) ?_
    filter_upwards [hcountF] with n hn
    change (7 : ℝ) * ((semigroupPrefixCard (S n) (E n) : ℝ) / n) ≤ _
    rw [hn]
    push_cast
    simp only [add_div, mul_add, Finset.mul_sum, Finset.sum_div, mul_div_assoc]
    exact le_rfl
  refine row13_orderSeven_mass j μ L z hs0 hs1 hℓ (by linarith) (by linarith) ?_
    (fun i => (hEst i).1) (fun i => (hEst i).2) ?_ ?_
  · linarith
  · rintro rfl _ _
    exact hPair 0 2 row13_sevenLabels_late_pair.1
  · rintro rfl _ _
    exact hPair 1 2 row13_sevenLabels_late_pair.2

end Erdos361
