module

public import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Outer.Counting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Label profiles, tails and packing

The lattice label of a positive prefix member is its residue modulo a fixed modulus. Along
an ultrafilter the label masses and the minimum scales of positive-mass labels converge
simultaneously. Label tails and costs use arbitrary positive slack about their limiting heights. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361

open Shared

/-- All natural numbers of label `c` above any positive relaxation of `C` eventually belong
to the submonoid. -/
def LabelTail (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (e : ℕ) (c : ZMod e) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in l, ∀ z : ℕ, (z : ZMod e) = c → (C + ε) * n ≤ z → z ∈ S n

/-- Label `c` has representatives eventually costing at most `κ` with any positive slack. -/
def LabelCost (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (e : ℕ) (c : ZMod e) (κ : ℝ) : Prop :=
  ∃ m : ℕ → ℕ, (∀ᶠ n in l, m n ∈ S n ∧ (m n : ZMod e) = c) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, (m n : ℝ) ≤ (κ + ε) * n

/-- The label masses and, on positive-mass labels, the limits of the least members through `s`. -/
structure LabelProfile (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (s : ℝ) (e : ℕ)
    (μ lam : ZMod e → ℝ) : Prop where
  mass : ∀ r, Tendsto (fun n => (e * (labelMembers (S n) ⌊s * n⌋₊ e r).card : ℝ) / n) l (𝓝 (μ r))
  least : ∀ r, 0 < μ r → ∃ m : ℕ → ℕ,
    (∀ᶠ n in l, m n ∈ labelMembers (S n) ⌊s * n⌋₊ e r ∧
      ∀ z ∈ labelMembers (S n) ⌊s * n⌋₊ e r, m n ≤ z) ∧
    Tendsto (fun n => (m n : ℝ) / n) l (𝓝 (lam r))

/-- The positive prefix members of a fixed label have the stated cutoff, membership and residue. -/
theorem mem_labelMembers {S : AddSubmonoid ℕ} {E e z : ℕ} {r : ZMod e} :
    z ∈ labelMembers S E e r ↔ 1 ≤ z ∧ z ≤ E ∧ z ∈ S ∧ (z : ZMod e) = r := by
  classical
  simp only [labelMembers, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- A residue fiber in `[lo, hi]` uses at most one slot per step `e`, plus its initial point. -/
theorem card_mul_le_of_same_label {e lo hi : ℕ} (he : 0 < e) (A : Finset ℕ) (r : ZMod e)
    (hA : ∀ z ∈ A, lo ≤ z ∧ z ≤ hi ∧ (z : ZMod e) = r) : e * A.card ≤ hi - lo + e := by
  classical
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  let m := A.min' h
  have hm := hA m (A.min'_mem h)
  have hcard := card_le_div_add_one (T := A) (a := m) (b := hi) (d := e) (fun z hz =>
    ⟨A.min'_le z hz, (hA z hz).2.1,
      (ZMod.natCast_eq_natCast_iff' z m e).mp ((hA z hz).2.2.trans hm.2.2.symm)⟩)
  calc
    e * A.card ≤ e * ((hi - m) / e + 1) := Nat.mul_le_mul_left e hcard
    _ ≤ hi - lo + e := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm e ((hi - m) / e)]
      have := (Nat.le_div_iff_mul_le he).mp (le_rfl (a := (hi - m) / e))
      omega

/-- The label fibers partition the positive semigroup prefix. -/
theorem sum_labelMembers_card {e : ℕ} [NeZero e] (S : AddSubmonoid ℕ) (E : ℕ) :
    ∑ r : ZMod e, (labelMembers S E e r).card = semigroupPrefixCard S E := by
  classical
  symm
  unfold semigroupPrefixCard
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ => (z : ZMod e))
    (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_labelMembers, and_assoc]

/-- The target label modulo any fixed positive modulus is eventually constant along an
ultrafilter. -/
theorem eventually_targetLabel (U : Ultrafilter ℕ) (e : ℕ) [NeZero e] :
    ∃ b : ZMod e, ∀ᶠ n : ℕ in U, (n : ZMod e) = b := by
  obtain ⟨b, _, hb⟩ := boundedEventuallyConst U (fun n => (n : ZMod e).val) e
    (Eventually.of_forall fun n => (ZMod.val_lt (n : ZMod e)).le)
  refine ⟨(b : ZMod e), hb.mono fun n hn => ?_⟩
  rw [← ZMod.natCast_zmod_val (n : ZMod e), hn]

/-- Each label mass is nonnegative. -/
theorem labelMass_nonneg {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {s : ℝ} {e : ℕ} {μ lam : ZMod e → ℝ} (h : LabelProfile l S s e μ lam) (r : ZMod e) :
    0 ≤ μ r := ge_of_tendsto' (h.mass r) fun _ => by positivity

/-- The sum of the label masses is `e * P s`. -/
theorem sum_labelMass {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s : ℝ} {e : ℕ} [NeZero e] {μ lam : ZMod e → ℝ}
    (hP : IsProfile l S P) (h : LabelProfile l S s e μ lam) :
    ∑ r : ZMod e, μ r = e * P s := by
  have hsum := tendsto_finsetSum Finset.univ (fun r _ => h.mass r)
  refine tendsto_nhds_unique hsum ((tendsto_const_nhds.mul (hP.tendsto s)).congr fun n => ?_)
  simp only [prefixDensity, ← mul_div_assoc, ← Finset.sum_div, ← Finset.mul_sum,
    ← Nat.cast_sum, sum_labelMembers_card]

/-- **Extraction.** The label masses and the least scales of the positive-mass labels exist for
every fixed positive modulus and nonnegative cutoff. -/
theorem exists_labelProfile (U : Ultrafilter ℕ) {S : ℕ → AddSubmonoid ℕ} {s : ℝ} (hs : 0 ≤ s)
    (e : ℕ) [NeZero e] : ∃ μ lam : ZMod e → ℝ, LabelProfile U S s e μ lam := by
  classical
  let F (n : ℕ) (r : ZMod e) := labelMembers (S n) ⌊s * n⌋₊ e r
  have hbnd (n : ℕ) (r : ZMod e) : (e * (F n r).card : ℝ) / n ≤ e * s := by
    have hcard : (F n r).card ≤ semigroupPrefixCard (S n) ⌊s * n⌋₊ := by
      unfold semigroupPrefixCard
      exact Finset.card_le_card fun z hz => by
        obtain ⟨hz1, hzE, hzS, _⟩ := mem_labelMembers.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hzE⟩, hzS⟩
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (by exact_mod_cast hcard)
      (Nat.cast_nonneg n)).trans (prefixDensity_le (S n) n hs)) (Nat.cast_nonneg e)
  choose μ hμ using fun r : ZMod e => boundedTendsto U (fun n => (e * (F n r).card : ℝ) / n)
    0 (e * s) (Eventually.of_forall fun n => ⟨by positivity, hbnd n r⟩)
  have hleast (r : ZMod e) : ∃ v : ℝ, 0 < μ r → ∃ m : ℕ → ℕ,
      (∀ᶠ n in U, m n ∈ F n r ∧ ∀ z ∈ F n r, m n ≤ z) ∧
      Tendsto (fun n => (m n : ℝ) / n) U (𝓝 v) := by
    by_cases hr : 0 < μ r
    · let m (n : ℕ) := if h : (F n r).Nonempty then (F n r).min' h else 0
      have hpos : ∀ᶠ n in U, 0 < (e * (F n r).card : ℝ) / n :=
        (hμ r).2.2.eventually (lt_mem_nhds hr)
      have hm : ∀ᶠ n in U, m n ∈ F n r ∧ ∀ z ∈ F n r, m n ≤ z := hpos.mono fun n hn => by
        have hne : (F n r).Nonempty := by
          by_contra h
          simp [Finset.not_nonempty_iff_eq_empty.mp h] at hn
        simp only [m, dite_eq_left hne]
        exact ⟨(F n r).min'_mem hne, fun z hz => (F n r).min'_le z hz⟩
      obtain ⟨v, _, _, hv⟩ := boundedTendsto U (fun n => (m n : ℝ) / n) 0 s
        (hm.mono fun n hn => ⟨by positivity, by
          rcases Nat.eq_zero_or_pos n with rfl | hnpos
          · simpa using hs
          · rw [div_le_iff₀ (by exact_mod_cast hnpos : (0 : ℝ) < n)]
            exact (Nat.cast_le.mpr (mem_labelMembers.mp hn.1).2.1).trans
              (Nat.floor_le (by positivity))⟩)
      exact ⟨v, fun _ => ⟨m, hm, hv⟩⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose lam hlam using hleast
  exact ⟨μ, lam, ⟨fun r => (hμ r).2.2, hlam⟩⟩

/-- A tail given with a sublinear error yields a label tail in the positive-slack form. -/
theorem labelTail_of_error {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {c : ZMod e}
    {C : ℝ} {θ : ℕ → ℝ} (hl : l ≤ atTop)
    (hθ : Tendsto (fun n => θ n / n) l (𝓝 0))
    (htail : ∀ᶠ n in l, ∀ z : ℕ, (z : ZMod e) = c → C * n + θ n < z → z ∈ S n) :
    LabelTail l S e c C := by
  intro ε hε
  filter_upwards [htail, hθ.eventually (gt_mem_nhds hε), hl (eventually_gt_atTop 0)]
    with n htn hθn hn
  intro z hz hbound
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have herror := (div_lt_iff₀ hn').mp hθn
  exact htn z hz (by linarith)

/-- **Target tail.** A tail of the target label has height at least one. -/
theorem one_le_of_labelTail_target {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} {b : ZMod e} {C : ℝ} (hP : StandingProfile l S P a)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod e) = b) (htail : LabelTail l S e b C) : 1 ≤ C := by
  by_contra! hC
  have hf : ∀ᶠ n in l, False := by
    filter_upwards [hP.omits, hb, htail ((1 - C) / 2) (by linarith)] with n hn hbn htn
    exact hn (htn n hbn ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans_eq
      (one_mul (n : ℝ))))
  obtain ⟨_, hf⟩ := hf.exists
  exact hf

/-- **Packing.** A positive-mass label uses at most the width above its least scale, which is at
least the global least scale. -/
theorem labelPacking {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} {e : ℕ} (he : 0 < e) {μ lam : ZMod e → ℝ} (hP : StandingProfile l S P a)
    (hs : 0 ≤ s) (h : LabelProfile l S s e μ lam) {r : ZMod e} (hr : 0 < μ r) :
    lam r + μ r ≤ s ∧ a ≤ lam r := by
  obtain ⟨m, hm, hlim⟩ := h.least r hr
  have hsmall : Tendsto (fun n : ℕ => s + (e : ℝ) / n) l (𝓝 s) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop)
  constructor
  · apply le_of_tendsto_of_tendsto (hlim.add (h.mass r)) hsmall
    filter_upwards [hm, hP.le_atTop (eventually_gt_atTop 0)] with n hmn hn
    have hcount := card_mul_le_of_same_label he (labelMembers (S n) ⌊s * n⌋₊ e r) r (fun z hz =>
      ⟨hmn.2 z hz, (mem_labelMembers.mp hz).2.1, (mem_labelMembers.mp hz).2.2.2⟩)
    have htop := (mem_labelMembers.mp hmn.1).2.1
    have hpacked : m n + e * (labelMembers (S n) ⌊s * n⌋₊ e r).card ≤ ⌊s * n⌋₊ + e := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      _ = ((m n : ℝ) + e * (labelMembers (S n) ⌊s * n⌋₊ e r).card) / n := by rw [add_div]
      _ ≤ ((⌊s * n⌋₊ : ℝ) + e) / n := div_le_div_of_nonneg_right (by exact_mod_cast hpacked) hn'.le
      _ ≤ (s * n + e) / n := div_le_div_of_nonneg_right
        (add_le_add (Nat.floor_le (mul_nonneg hs hn'.le)) le_rfl) hn'.le
      _ = s + (e : ℝ) / n := by rw [add_div, mul_div_cancel_right₀ _ hn'.ne']
  · apply le_of_tendsto_of_tendsto hP.scale hlim
    filter_upwards [hm] with n hmn
    obtain ⟨hmpos, _, hmS, _⟩ := mem_labelMembers.mp hmn.1
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le ⟨hmpos, hmS⟩)) (Nat.cast_nonneg n)

/-- Every label, including label zero, uses at most the nonnegative width above the least scale. -/
theorem labelMass_le_width {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} {e : ℕ} (he : 0 < e) {μ lam : ZMod e → ℝ} (hP : StandingProfile l S P a)
    (hs : 0 ≤ s) (h : LabelProfile l S s e μ lam) (r : ZMod e) : μ r ≤ max 0 (s - a) := by
  by_cases hr : 0 < μ r
  · obtain ⟨hpack, hleast⟩ := labelPacking he hP hs h hr
    exact (show μ r ≤ s - a by linarith).trans (le_max_right _ _)
  · exact (le_of_not_gt hr).trans (le_max_left _ _)

end Erdos361
