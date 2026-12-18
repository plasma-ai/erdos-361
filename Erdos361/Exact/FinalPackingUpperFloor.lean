module

public import Erdos361.UpperBound.Rows.Row24.Triple
import Erdos361.UpperBound.Rows.Row19.SplitWords
import Erdos361.UpperBound.General.ConsecutiveTriple
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three windows with an open gap at the upper packing boundary

In a saturated triple the short prefix occupies one residue class. Count that
class on the two sides of the gap separately. This saves enough to cover the
case where the least scale equals the lower end of the gap.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row24 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Count the sites of one label on both sides of a profile plateau. -/
private theorem single_label_gap (hP : StandingProfile U S P a) {e : ℕ} (he : 0 < e)
    {β B t : ℝ} (ha : 0 < a) (hβ : a ≤ β) (hB : β ≤ B) (ht : B ≤ t)
    (hgap : P β = P B)
    (hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊t * n⌋₊ → (z : ZMod e) ∈ ({0} : Finset (ZMod e))) :
    e * P t ≤ t - a - (B - β) := by
  have h₀ := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hlim : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have h₁ := Row19.mul_profile_sub_le_of_labels hP.toIsProfile he hlim hlab ha.le hβ
  have h₂ := Row19.mul_profile_sub_le_of_labels hP.toIsProfile he hlim hlab
    (by linarith : 0 ≤ B) ht
  rw [min_eq_left (hB.trans ht), max_eq_right (sub_nonneg.mpr hβ),
    max_eq_left (sub_nonpos.mpr (hB.trans ht)), h₀, hgap] at h₁
  rw [min_self, max_eq_right (sub_nonneg.mpr ht), sub_self, max_self] at h₂
  simp only [Finset.card_singleton, Nat.cast_one] at h₁ h₂
  linarith

set_option maxHeartbeats 1000000 in
/-- The saturated-triple argument with the gap charged to the short prefix. -/
private theorem upper_triple_gap (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (h4a : 4 * a ≤ s) (hs : 2 * s < 1 + a)
    (hg₁ : 3 * s - 3 * a ≤ 1 + a) (hg₂ : 4 * s ≤ 1 + 8 * a)
    {β B : ℝ} (hβ : a ≤ β) (hB : β ≤ B) (ht : B ≤ s - 3 * a) (hgap : P β = P B)
    (hbudget : s - 4 * a - (B - β) + (4 * s - 1 - 7 * a) / 2 < 9 * (P s - a)) :
    leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 ≤ a := by
  classical
  by_contra! hgt
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  have hn0 : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n := hl (eventually_gt_atTop 0)
  obtain ⟨T, hTle, hTlim, hTbud, hTbud₁, hTanti⟩ :=
    exists_commonTrim hP ha (s := s) (by linarith) hg₁
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  set t : Fin 3 → ℝ := ![s, s - a, s - 2 * a] with htdef
  have ht0 : t 0 = s := rfl
  have ht1 : t 1 = s - a := rfl
  have ht2 : t 2 = s - 2 * a := rfl
  have hTnest (i j : Fin 3) (hij : t i ≤ t j) (n : ℕ) : T i n ≤ T j n := by
    obtain ⟨h₂₁, h₁₀⟩ := hTanti n
    fin_cases i <;> fin_cases j
    all_goals first
      | exact le_rfl
      | exact h₂₁
      | exact h₁₀
      | exact h₂₁.trans h₁₀
      | (exfalso; norm_num [htdef] at hij; linarith)
  have hsumt : ∑ i, t i = 3 * s - 3 * a := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    ring
  set δ := leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 - a with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : ∑ i, windowMass P a (t i) = a + δ := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    simp only [δ, leastWindow, leastWindowTop, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_mul, one_mul, sub_zero]
    ring
  have hR0 : Tendsto (fun n => ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) / n) U
      (𝓝 (windowMass P a s)) :=
    projectedPrefixLimit U S P y a hP.toIsProfile hy (T 0) s (hTlim 0)
  obtain ⟨e, b, A, θ, he, -, hθ, hev, ⟨hb0, he8⟩, ⟨h0, hcardA, hsumA, hnest⟩, ⟨hholes, -⟩, -,
    hpure⟩ := saturatedTriple U S P a y a δ t T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [hsumt] at hpure
  rw [sumFinset_three] at hsumA
  have h10 : A 1 ⊆ A 0 := hnest 1 0 (by rw [ht0, ht1]; linarith)
  have h21 : A 2 ⊆ A 1 := hnest 2 1 (by rw [ht1, ht2]; linarith)
  -- The period of a label, normalized, tends to `a / e`.
  have hφlim : Tendsto (fun n => ((y n / e : ℕ) : ℝ) / n) U (𝓝 (a / e)) := by
    refine (hy.tendsto.div_const (e : ℝ)).congr' ?_
    filter_upwards [hev] with n hn
    rw [Nat.cast_div hn.1 he'.ne']
    ring
  -- Fewer holes than one label period, with `δ n / 2` to spare.
  have hgood : ∀ᶠ n in U, (∑ i, ∑ β ∈ A i, (windowHoles (S n) (y n) e (T i n) β : ℝ)) +
      δ / 2 * n < ((y n / e : ℕ) : ℝ) := by
    filter_upwards [hholes.eventually (gt_mem_nhds (show a / e - δ < a / e - 3 * δ / 4 by
        linarith)), hφlim.eventually (lt_mem_nhds (show a / e - δ / 4 < a / e by linarith)),
      hn0] with n h₁ h₂ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn'] at h₁
    rw [lt_div_iff₀ hn'] at h₂
    linarith
  set η := 1 - (3 * s - 3 * a) + 2 * a + e * δ with hηdef
  by_cases hcase : ∃ α ∈ A 2, α ≠ 0
  swap
  · -- `A₂ = {0}`: the consecutive triple bound, whose purity hypothesis is vacuous.
    push Not at hcase
    have hzero : (∀ β ∈ A 2, β = 0) → 2 * (A 0).card ≤ e + 1 := by
      intro _
      have := two_mul_card_lt_of_holes hP ha he (T := T 0) (s := s) (by linarith) (by linarith)
        hδ (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 0⟩) hR0 hholes
        (Eventually.of_forall fun n => by
          rw [Fin.sum_univ_three]
          have h₁ : (0 : ℝ) ≤ ∑ α ∈ A 1, (windowHoles (S n) (y n) e (T 1 n) α : ℝ) := by
            positivity
          have h₂ : (0 : ℝ) ≤ ∑ α ∈ A 2, (windowHoles (S n) (y n) e (T 2 n) α : ℝ) := by
            positivity
          linarith)
      omega
    have hbud : ∀ᶠ n in U, 2 * s * n < n + y n := by
      filter_upwards [hy.tendsto.eventually (lt_mem_nhds (show 2 * s - 1 < a by linarith)),
        hn0] with n h hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [lt_div_iff₀ hn'] at h
      linarith
    obtain ⟨n, hn⟩ := (hev.and (hy.mem.and (hP.omits.and (h420.and (hgood.and
      (hbud.and (hTbud₁.and ((hy.tendsto.eventually (lt_mem_nhds ha)).and
        hn0)))))))).exists
    obtain ⟨⟨hey, hnb, -, -⟩, hyS, hnS, h420n, hNn, hb₀, hb₁, hyn, hn⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hy0 : 0 < y n := by
      rw [lt_div_iff₀ hn', zero_mul] at hyn
      exact_mod_cast hyn
    have hT₀ : (T 0 n : ℝ) ≤ s * n := hTle 0 n
    have hT₁ : (T 1 n : ℝ) ≤ (s - a) * n := hTle 1 n
    refine consecutiveTriple_finite (S := S n) (n := n) (x := y n) (T := fun i => T i n)
      (A := A) hyS hy0 hnS hey he8 (fun _ => ?_) h0 h10 hcardA (fun z => by rw [hsumA, hnb])
      ?_ ?_ ?_ ?_ (fun β hβ hβ0 => absurd (hcase β hβ) hβ0) hzero
    · exact (even_iff_two_dvd).mpr ((by norm_num : 2 ∣ 420).trans h420n)
    · have : ((T 0 n + T 0 n : ℕ) : ℝ) < ((n + y n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · show 3 * T 1 n < n + leastPositive (S n)
      omega
    · show T 1 n ≤ n
      have h := mul_nonneg (show (0 : ℝ) ≤ 1 - (s - a) by linarith) hn'.le
      have : (T 1 n : ℝ) ≤ n := by linarith
      exact_mod_cast this
    · have : (∑ i, ∑ α ∈ A i, (windowHoles (S n) (y n) e (T i n) α : ℝ)) <
          ((y n / e : ℕ) : ℝ) := by linarith [mul_pos hδ hn']
      exact_mod_cast this
  obtain ⟨α, hα, hα0⟩ := hcase
  -- Purity puts the bottom of the slot-2 fiber of `α` in holes: `2 e δ ≤ 4 s - 1 - 7 a`.
  have hfin : ∀ᶠ n in U, (e : ℝ) * ((y n / e : ℕ) : ℝ) ≤
      e * (∑ i, ∑ β ∈ A i, (windowHoles (S n) (y n) e (T i n) β : ℝ)) +
        (max 0 ((s - 2 * a - η) * n + θ n) + e) := by
    filter_upwards [hev, hpure] with n hn hpn
    obtain ⟨hey, -, -, -⟩ := hn
    have hT₂ : (T 2 n : ℝ) ≤ (s - 2 * a) * n := hTle 2 n
    have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsn := mul_nonneg (show (0 : ℝ) ≤ 1 - (s - 2 * a) by linarith) hn0'
    have hcount := card_mul_le_of_same_label he (windowFiber (S n) (y n) e (T 2 n) α) α
      (lo := ⌈η * n - θ n⌉₊) (hi := T 2 n) fun z hz => by
        obtain ⟨hzW, hzα, hzS⟩ := Finset.mem_filter.mp hz
        have hzT := (mem_lastWindow.mp hzW).1
        have hzn : z ≤ n := by
          have : (z : ℝ) ≤ n := (Nat.cast_le.mpr hzT).trans (hT₂.trans (by linarith))
          exact_mod_cast this
        exact ⟨Nat.ceil_le.mpr (hpn z hzS hzn (hzα ▸ hα0)).le, hzT, hzα⟩
    have hreal : (e : ℝ) * (windowFiber (S n) (y n) e (T 2 n) α).card ≤
        max 0 ((s - 2 * a - η) * n + θ n) + e := by
      have h₁ : ((e * (windowFiber (S n) (y n) e (T 2 n) α).card : ℕ) : ℝ) ≤
          ((T 2 n - ⌈η * n - θ n⌉₊ : ℕ) : ℝ) + e := by exact_mod_cast hcount
      push_cast at h₁
      have h₂ := natSub_ceil_le (T 2 n) (η * n - θ n)
      have h₃ : max 0 ((T 2 n : ℝ) - (η * n - θ n)) ≤ max 0 ((s - 2 * a - η) * n + θ n) :=
        max_le_max le_rfl (by linarith)
      linarith
    have hφ : ((y n / e : ℕ) : ℝ) = (windowHoles (S n) (y n) e (T 2 n) α : ℝ) +
        (windowFiber (S n) (y n) e (T 2 n) α).card := by
      have := card_windowFiber_le_div (S := S n) he hey (T 2 n) α
      unfold windowHoles
      rw [Nat.cast_sub this]
      ring
    have hone : (windowHoles (S n) (y n) e (T 2 n) α : ℝ) ≤
        ∑ i, ∑ β ∈ A i, (windowHoles (S n) (y n) e (T i n) β : ℝ) := by
      have h := holes_le (fun i β => windowHoles (S n) (y n) e (T i n) β) hα
      exact_mod_cast h
    rw [hφ, mul_add]
    linarith [mul_le_mul_of_nonneg_left hone he'.le]
  have hδe : 2 * (e * δ) ≤ 4 * s - 1 - 7 * a := by
    have hlhs : Tendsto (fun n => (e : ℝ) * (((y n / e : ℕ) : ℝ) / n) -
        e * ((∑ i, ∑ β ∈ A i, (windowHoles (S n) (y n) e (T i n) β : ℝ)) / n)) U
        (𝓝 (e * (a / e) - e * (a / e - δ))) :=
      (hφlim.const_mul _).sub (hholes.const_mul _)
    have hrhs : Tendsto (fun n => max 0 ((s - 2 * a - η) + θ n / n) + (e : ℝ) / n) U
        (𝓝 (max 0 ((s - 2 * a - η) + 0) + 0)) :=
      (tendsto_const_nhds.max (tendsto_const_nhds.add hθ)).add
        ((tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl)
    have hle := le_of_tendsto_of_tendsto hlhs hrhs (by
      filter_upwards [hfin, hn0] with n h hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hmax : max 0 ((s - 2 * a - η) * n + θ n) / n =
          max 0 ((s - 2 * a - η) + θ n / n) := by
        rw [← max_div_div_right hn'.le, zero_div, add_div, mul_div_cancel_right₀ _ hn'.ne']
      have h' := div_le_div_of_nonneg_right h hn'.le
      rw [add_div, add_div, hmax] at h'
      simp only [mul_div_assoc] at h'
      linarith)
    rw [add_zero, add_zero, mul_sub, sub_sub_cancel] at hle
    rcases le_max_iff.mp hle with h | h
    · linarith [mul_pos he' hδ]
    · rw [hηdef] at h
      linarith
  -- The short prefix has only label zero.
  have hθlt : ∀ᶠ n in U, θ n < e * δ * n := by
    filter_upwards [hθ.eventually (gt_mem_nhds (mul_pos he' hδ)), hn0] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rwa [div_lt_iff₀ hn'] at h
  have hdonorT (n z : ℕ) (hzT : z ≤ ⌊(s - 3 * a) * n⌋₊) : (z : ℝ) ≤ (s - 3 * a) * n ∧ z ≤ n := by
    have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hzT' : (z : ℝ) ≤ (s - 3 * a) * n :=
      (Nat.cast_le.mpr hzT).trans (Nat.floor_le (mul_nonneg (by linarith) hn0'))
    have hsn := mul_nonneg (show (0 : ℝ) ≤ 1 - (s - 3 * a) by linarith) hn0'
    refine ⟨hzT', ?_⟩
    have : (z : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hdonor := single_label_gap hP he ha hβ hB ht hgap (by
    filter_upwards [hpure, hθlt] with n hpn hθn z hz hzT
    rw [Finset.mem_singleton]
    by_contra hne
    obtain ⟨hzT', hzn⟩ := hdonorT n z hzT
    have h := hpn z hz hzn hne
    rw [hηdef] at h
    linarith [mul_nonneg (show (0 : ℝ) ≤ 1 + 8 * a - 4 * s by linarith)
      (Nat.cast_nonneg (α := ℝ) n)])
  -- Order eight: the slot-1 and slot-2 fibers of `α`, lowered, fill the half-target label.
  have he9 : 9 ≤ e := by
    by_contra hlt
    have hc : 0 < min δ a := lt_min hδ ha
    obtain ⟨n, hn⟩ := (hev.and (hy.mem.and (hP.omits.and (h420.and (hgood.and
      ((hy.tendsto.eventually (lt_mem_nhds (show a - min δ a / 2 < a by linarith))).and
        (hl (eventually_gt_atTop ⌈100 / min δ a⌉₊)))))))).exists
    obtain ⟨⟨hey, hnb, -, -⟩, hyS, hnS, h420n, hgn, hxn, hnc⟩ := hn
    obtain rfl : e = 8 := by omega
    set c := min δ a with hcdef
    have hcδ : c ≤ δ := min_le_left _ _
    have hca : c ≤ a := min_le_right _ _
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hnc
    have hcn : 100 < c * n := by
      have h₁ := Nat.le_ceil (100 / c)
      have h₂ : (⌈100 / c⌉₊ : ℝ) < n := by exact_mod_cast hnc
      have h₃ := (div_lt_iff₀ hc).mp (h₁.trans_lt h₂)
      linarith
    rw [lt_div_iff₀ hn'] at hxn
    have hy0 : 0 < y n := by
      have : (0 : ℝ) < y n := by linarith [mul_pos (show 0 < a - c / 2 by linarith) hn']
      exact_mod_cast this
    -- The target is `4` modulo eight and `α` is odd.
    have hb4 : b = 4 := by
      have h4 : 4 ∣ n := (by norm_num : 4 ∣ 420).trans h420n
      have hn4 : (n : ZMod 8) = 4 * ((n / 4 : ℕ) : ZMod 8) := by
        rw [← Nat.cast_ofNat (R := ZMod 8) (n := 4), ← Nat.cast_mul, Nat.mul_div_cancel' h4]
      rcases four_mul_zmod8 ((n / 4 : ℕ) : ZMod 8) with h | h
      · exact absurd (hnb.symm.trans (hn4.trans h)) hb0
      · exact hnb.symm.trans (hn4.trans h)
    have hα1 : α ∈ A 1 := h21 hα
    have hα0' : α ∈ A 0 := h10 hα1
    have h4α : α + α + (α + α) = 4 := by
      refine four_mul_eq_four α hα0 (fun h => ?_) (fun h => ?_)
      · refine (hsumA _).mp (Finset.add_mem_add (Finset.add_mem_add hα0' (h0 1)) (h0 2)) ?_
        rw [add_zero, add_zero, h, hb4]
      · refine (hsumA _).mp (Finset.add_mem_add (Finset.add_mem_add hα0' hα1) (h0 2)) ?_
        rw [add_zero, h, hb4]
    -- Lowered by `k ≈ c n`, the two fibers still have more members than one label period.
    set k := ⌊c * n⌋₊ with hkdef
    have hkle : (k : ℝ) ≤ c * n := Nat.floor_le (mul_nonneg hc.le hn'.le)
    have hkgt : c * n - 1 < k := Nat.sub_one_lt_floor _
    have hH (i : Fin 3) : windowHoles (S n) (y n) 8 (T i n) α +
        (windowFiber (S n) (y n) 8 (T i n) α).card = y n / 8 := by
      have := card_windowFiber_le_div (S := S n) (by norm_num : 0 < 8) hey (T i n) α
      unfold windowHoles
      omega
    have hpair : windowHoles (S n) (y n) 8 (T 1 n) α + windowHoles (S n) (y n) 8 (T 2 n) α ≤
        ∑ i, ∑ β ∈ A i, windowHoles (S n) (y n) 8 (T i n) β :=
      holes_pair_le (fun i β => windowHoles (S n) (y n) 8 (T i n) β) hα1 hα fun h => by
        have := congrArg Sigma.fst h
        simp at this
    have hcard : y n / 8 < (windowFiber (S n) (y n) 8 (T 1 n - k) α).card +
        (windowFiber (S n) (y n) 8 (T 2 n - k) α).card := by
      have hH₁ : ((windowHoles (S n) (y n) 8 (T 1 n) α : ℕ) : ℝ) +
          (windowFiber (S n) (y n) 8 (T 1 n) α).card = ((y n / 8 : ℕ) : ℝ) := by
        exact_mod_cast hH 1
      have hH₂ : ((windowHoles (S n) (y n) 8 (T 2 n) α : ℕ) : ℝ) +
          (windowFiber (S n) (y n) 8 (T 2 n) α).card = ((y n / 8 : ℕ) : ℝ) := by
        exact_mod_cast hH 2
      have hp : ((windowHoles (S n) (y n) 8 (T 1 n) α : ℕ) : ℝ) +
          windowHoles (S n) (y n) 8 (T 2 n) α ≤
          ∑ i, ∑ β ∈ A i, (windowHoles (S n) (y n) 8 (T i n) β : ℝ) := by
        exact_mod_cast hpair
      have hs₁ : (8 : ℝ) * (windowFiber (S n) (y n) 8 (T 1 n) α).card ≤
          8 * (windowFiber (S n) (y n) 8 (T 1 n - k) α).card + k + 8 := by
        exact_mod_cast card_windowFiber_le_sub (S := S n) (x := y n) (T := T 1 n)
          (by norm_num : 0 < 8) k α
      have hs₂ : (8 : ℝ) * (windowFiber (S n) (y n) 8 (T 2 n) α).card ≤
          8 * (windowFiber (S n) (y n) 8 (T 2 n - k) α).card + k + 8 := by
        exact_mod_cast card_windowFiber_le_sub (S := S n) (x := y n) (T := T 2 n)
          (by norm_num : 0 < 8) k α
      have hδn : c * n ≤ δ * n := mul_le_mul_of_nonneg_right hcδ hn'.le
      have : ((y n / 8 : ℕ) : ℝ) < (windowFiber (S n) (y n) 8 (T 1 n - k) α).card +
          (windowFiber (S n) (y n) 8 (T 2 n - k) α).card := by
        linarith
      exact_mod_cast this
    -- The lowered cutoffs sum to at most `n/2 + x - 8`.
    have h2 : 2 ∣ n := (by norm_num : 2 ∣ 420).trans h420n
    have hcn' : c * n ≤ 1 * n := mul_le_mul_of_nonneg_right (by linarith) hn'.le
    have hn16 : 16 ≤ n := by
      have : (16 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hbud : T 1 n - k + (T 2 n - k) + 8 ≤ n / 2 + y n := by
      have hT₁ : (T 1 n : ℝ) ≤ (s - a) * n := hTle 1 n
      have hT₂ : (T 2 n : ℝ) ≤ (s - 2 * a) * n := hTle 2 n
      have h₁ : ((T 1 n - k : ℕ) : ℝ) ≤ (s - a - c) * n + 1 := by
        rw [natCast_sub_eq_max]
        exact max_le (by linarith)
          (by linarith [mul_nonneg (show 0 ≤ s - a - c by linarith) hn'.le])
      have h₂ : ((T 2 n - k : ℕ) : ℝ) ≤ (s - 2 * a - c) * n + 1 := by
        rw [natCast_sub_eq_max]
        exact max_le (by linarith)
          (by linarith [mul_nonneg (show 0 ≤ s - 2 * a - c by linarith) hn'.le])
      have hh : ((n / 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ) = n := by
        exact_mod_cast (show n / 2 + n / 2 = n by omega)
      have : ((T 1 n - k + (T 2 n - k) + 8 : ℕ) : ℝ) ≤ ((n / 2 + y n : ℕ) : ℝ) := by
        push_cast
        linarith [mul_nonneg (show (0 : ℝ) ≤ 1 + 8 * a - 4 * s by linarith) hn'.le]
      exact_mod_cast this
    exact orderEight_fill hyS hy0 hnS hey h2 (hnb.trans hb4) h4α hn16 hcard hbud
  -- The surplus and the donor bound the prefix.
  have htele : leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 =
      P s - P (s - 3 * a) := by
    simp only [leastWindow, leastWindowTop, windowMass, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_mul, one_mul, sub_zero]
    rw [show s - a - a = s - 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring]
    ring
  have hPs' : P s - a = P (s - 3 * a) + δ := by
    rw [hδdef, htele]
    ring
  have hmain : (e : ℝ) * (P s - a) ≤ s - 4 * a - (B - β) + (4 * s - 1 - 7 * a) / 2 := by
    rw [hPs', mul_add]
    linarith only [hdonor, hδe]
  have hnine : (9 : ℝ) ≤ e := by exact_mod_cast he9
  have hpa : 0 ≤ P s - a := by linarith [profile_nonneg hP.toIsProfile (s - 3 * a)]
  linarith only [hmain, hbudget, mul_le_mul_of_nonneg_right hnine hpa]

/-- The short prefix floor and strict order-eight gate, including the boundary scale. -/
theorem final_packing_upper_floor_of_gap (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (ha₀ : 4 * s ≤ 1 + 8 * a) (ha₁ : a ≤ (24 * s - 7) / 33)
    (heq : P s = (5 * s - 1) / 11) (hgap : P ((24 * s - 7) / 33) = P ((5 * s - 1) / 11)) :
    (5 * s - 1) / 11 - a ≤ P (s - 3 * a) ∧ (s - 4 * a) / 8 < (5 * s - 1) / 11 - a := by
  have h := upper_triple_gap hP h420 (by linarith) (by linarith) (by linarith) (by linarith)
    ha₀ ha₁ (by linarith) (by linarith) hgap (by linarith)
  simp only [leastWindow, leastWindowTop, windowMass, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_mul, one_mul, sub_zero] at h
  rw [show s - a - a = s - 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring] at h
  constructor <;> linarith


end Erdos361.Reciprocal
