module

public import Erdos361.UpperBound.Outer.LowBands.Strips
public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mass bounds from half-full fibers on Band 5 -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- The kernel of projection to a divisor consists of the multiples of that divisor. -/
private theorem cast_eq_zero_iff_nsmul {d e : ℕ} [NeZero d] (hed : e ∣ d) (x : ZMod d) :
    (ZMod.cast x : ZMod e) = 0 ↔ ∃ y : ZMod d, e • y = x := by
  constructor
  · intro h
    have hc : (x.val : ZMod e) = 0 := by
      rw [← ZMod.cast_natCast hed, ZMod.natCast_zmod_val]
      exact h
    obtain ⟨v, hv⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hc
    refine ⟨(v : ZMod d), ?_⟩
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← hv, ZMod.natCast_zmod_val]
  · rintro ⟨y, rfl⟩
    let π := ZMod.castHom hed (ZMod e)
    change π (e • y) = 0
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Unit normalization preserves equality of projected labels. -/
theorem band5_cast_addEquiv_eq_iff {d e : ℕ} [NeZero d] (hed : e ∣ d)
    (σ : ZMod d ≃+ ZMod d) {x y : ZMod d} :
    (ZMod.cast (σ x) : ZMod e) = ZMod.cast (σ y) ↔
      (ZMod.cast x : ZMod e) = ZMod.cast y := by
  have h : (ZMod.cast (σ (x - y)) : ZMod e) = 0 ↔ (ZMod.cast (x - y) : ZMod e) = 0 := by
    rw [cast_eq_zero_iff_nsmul hed, cast_eq_zero_iff_nsmul hed]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨σ.symm z, by rw [← map_nsmul, hz, AddEquiv.symm_apply_apply]⟩
    · rintro ⟨z, hz⟩
      exact ⟨σ z, by rw [← map_nsmul, hz]⟩
  simpa only [map_sub, ZMod.cast_sub hed, sub_eq_zero] using h

/-- A coarse label is the union of its finer labels. -/
private theorem sum_labelMembers_card_cast {S : AddSubmonoid ℕ} {E d e : ℕ} [NeZero d]
    (hed : e ∣ d) (q : ZMod e) :
    ∑ r ∈ (Finset.univ : Finset (ZMod d)).filter (fun r => ZMod.cast r = q),
      (labelMembers S E d r).card = (labelMembers S E e q).card := by
  classical
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : ℕ => (y : ZMod d))
    (t := Finset.univ.filter (fun r : ZMod d => ZMod.cast r = q)) (by
      intro y hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.cast_natCast hed]
      exact (mem_labelMembers.mp hy).2.2.2)]
  apply Finset.sum_congr rfl
  intro r hr
  have hq := (Finset.mem_filter.mp hr).2
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨hy, hyr⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy0, hyE, hyS, -⟩ := mem_labelMembers.mp hy
    exact mem_labelMembers.mpr ⟨hy0, hyE, hyS, hyr⟩
  · intro hy
    obtain ⟨hy0, hyE, hyS, hyr⟩ := mem_labelMembers.mp hy
    have hyq : (y : ZMod e) = q := by rw [← ZMod.cast_natCast hed, hyr, hq]
    exact Finset.mem_filter.mpr ⟨mem_labelMembers.mpr ⟨hy0, hyE, hyS, hyq⟩, hyr⟩

/-- Projecting labels scales their normalized masses by the index of the divisor. -/
theorem band5_sum_labelMass_cast {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {s : ℝ}
    {d e : ℕ} [NeZero d] [NeZero e] {μ z : ZMod d → ℝ} {ν w : ZMod e → ℝ}
    (hed : e ∣ d) (hL : LabelProfile U S s d μ z) (hK : LabelProfile U S s e ν w)
    (q : ZMod e) :
    ∑ r ∈ (Finset.univ : Finset (ZMod d)).filter (fun r => ZMod.cast r = q), μ r =
      ((d : ℝ) / e) * ν q := by
  classical
  let Q := (Finset.univ : Finset (ZMod d)).filter (fun r => ZMod.cast r = q)
  have he : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
  refine tendsto_nhds_unique (tendsto_finsetSum Q fun r _ => hL.mass r)
    ((tendsto_const_nhds.mul (hK.mass q)).congr fun n => ?_)
  simp only [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum, Q, sum_labelMembers_card_cast hed]
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ he]

/-- A half-full bound and a lower edge give the corresponding limiting strip bound. -/
theorem band5_labelMass_le_halfStrip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s L : ℝ} {d : ℕ} {μ z : ZMod d → ℝ} {r : ZMod d} {E : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hd : 0 < d)
    (hL : LabelProfile U S s d μ z)
    (hE : Tendsto (fun n : ℕ => (E n : ℝ) / n) U (𝓝 L))
    (hlo : ∀ᶠ n : ℕ in U, E n ≤ ⌊s * n⌋₊ ∧ ∀ y ∈ labelMembers (S n) ⌊s * n⌋₊ d r, E n ≤ y)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊s * n⌋₊ r).card ≤ leastPositive (S n) / d) :
    μ r ≤ (s - L) / 2 + a / 4 := by
  have hrem := (tendsto_const_div_atTop_nhds_zero_nat (4 * (d : ℝ))).mono_left hP.le_atTop
  have hbound : 4 * μ r ≤ 2 * (s - L) + a + 0 := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hL.mass r))
      (((tendsto_const_nhds.mul (tendsto_const_nhds.sub hE)).add hP.scale).add hrem)
    filter_upwards [hlo, hfib, hP.le_atTop (eventually_gt_atTop 0)] with n hEn hfn hn
    have hcard := card_labelMembers_le_strip (leastPositive_mem hfn.1) hfn.1 hd hfn.2.1
      ⌊s * n⌋₊ hEn.2 hfn.2.2
    have hcardR : 4 * (d : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ d r).card ≤
        2 * ((⌊s * n⌋₊ - E n : ℕ) : ℝ) + leastPositive (S n) + 4 * (d : ℝ) := by
      exact_mod_cast hcard
    rw [Nat.cast_sub hEn.1] at hcardR
    have hfloor := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))
    have hcard' : 4 * ((d : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ d r).card) ≤
        2 * (s * n - E n) + leastPositive (S n) + 4 * (d : ℝ) := by linarith
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc
      _ = 4 * ((d : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ d r).card) / n := by ring
      _ ≤ (2 * (s * n - E n) + leastPositive (S n) + 4 * (d : ℝ)) / n :=
        div_le_div_of_nonneg_right hcard' (Nat.cast_nonneg n)
      _ = _ := by
        rw [add_div, add_div, mul_div_assoc, sub_div, mul_div_cancel_right₀ _ hnR]
  linarith

/-- Every collection of finer labels in a half-full coarse label satisfies its strip bound. -/
theorem band5_labelGroup_le_halfStrip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s L : ℝ} {d e : ℕ} [NeZero d] [NeZero e] {μ z : ZMod d → ℝ}
    {q : ZMod e} {F : Finset (ZMod d)} {E : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hed : e ∣ d)
    (hL : LabelProfile U S s d μ z) (hF : ∀ r ∈ F, ZMod.cast r = q)
    (hE : Tendsto (fun n : ℕ => (E n : ℝ) / n) U (𝓝 L))
    (hlo : ∀ᶠ n : ℕ in U, E n ≤ ⌊s * n⌋₊ ∧ ∀ y ∈ labelMembers (S n) ⌊s * n⌋₊ e q, E n ≤ y)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
      2 * (windowFiber (S n) (leastPositive (S n)) e ⌊s * n⌋₊ q).card ≤ leastPositive (S n) / e) :
    ∑ r ∈ F, μ r ≤ ((d / e : ℕ) : ℝ) * ((s - L) / 2 + a / 4) := by
  classical
  obtain ⟨ν, w, hK⟩ := exists_labelProfile (S := S) U hs e
  have he := Nat.pos_of_ne_zero (NeZero.ne e)
  have hstrip := band5_labelMass_le_halfStrip hP hs he hK hE hlo hfib
  calc
    _ ≤ ∑ r ∈ (Finset.univ : Finset (ZMod d)).filter (fun r => ZMod.cast r = q), μ r :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF r hr⟩)
        (fun r _ _ => labelMass_nonneg hL r)
    _ = ((d / e : ℕ) : ℝ) * ν q := by
      rw [band5_sum_labelMass_cast hed hL hK, Nat.cast_div hed (Nat.cast_ne_zero.mpr (NeZero.ne e))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hstrip (Nat.cast_nonneg _)

/-- A half-full label whose double is absent starts above half the cutoff. -/
theorem band5_labelMass_le_absent_double {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d : ℕ} {μ z : ZMod d → ℝ} {r : ZMod d}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hd : 0 < d) (hL : LabelProfile U S s d μ z)
    (hout : ∀ᶠ n : ℕ in U, r + r ∉ rowResidues (S n) d ⌊s * n⌋₊)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊s * n⌋₊ r).card ≤ leastPositive (S n) / d) :
    μ r ≤ s / 4 + a / 4 := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  by_cases hμ : 0 < μ r
  · obtain ⟨m, hm, hmLim⟩ := hL.least r hμ
    have hmin : s / 2 ≤ z r := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hmLim
      filter_upwards [hm, hout, hP.le_atTop (eventually_gt_atTop 0)] with n hmn houtn hn
      obtain ⟨-, -, hmS, hmr⟩ := mem_labelMembers.mp hmn.1
      have htop : ⌊s * n⌋₊ < m n + m n := by
        by_contra! hle
        have hmem := natCast_mem_rowResidues (x := d) ((S n).add_mem hmS hmS) hle
        rw [Nat.cast_add, hmr] at hmem
        exact houtn hmem
      have hreal : s * n < (m n + m n : ℕ) := Nat.lt_of_floor_lt htop
      push_cast at hreal
      apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
      nlinarith
    have hlo : ∀ᶠ n : ℕ in U, m n ≤ ⌊s * n⌋₊ ∧
        ∀ y ∈ labelMembers (S n) ⌊s * n⌋₊ d r, m n ≤ y :=
      hm.mono fun _ h => ⟨(mem_labelMembers.mp h.1).2.1, h.2⟩
    linarith [band5_labelMass_le_halfStrip hP hs hd hL hmLim hlo hfib]
  linarith

/-- Completing the target with three labels forces the repeated label's fiber to be half full
at most. -/
theorem band5_halfFiber_of_completion {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d : ℕ} {A : Finset (ZMod d)} {b r : ZMod d}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs' : s ≤ 1 / 5) (hd : 0 < d)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊s * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n))
    (hword : Erdos361.Certificates.LowBandsDense.WordSum A 3 (b - (r + r))) :
    ∀ᶠ n : ℕ in U, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊s * n⌋₊ r).card ≤
      leastPositive (S n) / d := by
  rcases U.em fun n : ℕ => 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊s * n⌋₊ r).card ≤
      leastPositive (S n) / d with h | h
  · exact h
  have hdense : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊s * n⌋₊ r).card :=
    (hx.and h).mono fun _ h => ⟨h.1.1, h.1.2, lt_of_not_ge h.2⟩
  have hmiss := eventually_not_wordSum_of_halfFull hP hs hd (k := 3) (by norm_num; linarith) hdense
  obtain ⟨n, hAn, hbn, hmissn⟩ := (hA.and (hb.and hmiss)).exists
  rw [hAn, hbn] at hmissn
  exact (hmissn hword).elim

end Erdos361
