module

public import Erdos361.Exact.RampMore
import Erdos361.Exact.OrderFiveBigGap
import Erdos361.Exact.OrderFiveShortMass
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row10.Ordinary
import Erdos361.UpperBound.Rows.Row10.SmallMin
import Erdos361.UpperBound.Rows.Row10.UpperConductors
import Erdos361.UpperBound.Rows.Row10.WindowBudget
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The order-five conductor at 9/22

The first strip has a strict margin at its left endpoint. Check the
same plans with a slightly smaller benchmark. Any conductor through
that endpoint would force positive growth to the right of it.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

open Row10 Certificates T1Windows

private def nineStrip : Strip := { strip0 with left := ⟨10227, 24999⟩ }

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem nine_checked : chainOK nineStrip ⟨2, 24⟩ ⟨1, 99⟩ pieces0 = true := by
  decide +kernel

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Count the multiples of the conductor order between the two cutoffs. -/
private theorem nine_growth (hP : StandingProfile U S P a) {d : ℕ} (hd : 0 < d)
    {C : ℝ} (hC : C ≤ 9 / 22) (h : HasConductor U S d C) : P (9 / 22) < P (5 / 12) := by
  classical
  let l : ℝ := 9 / 22
  let r : ℝ := 5 / 12
  let s : ℝ := (l + r) / 2
  have hs : l < s := by norm_num [s, l, r]
  have hr : s < r := by norm_num [s, l, r]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hh (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun n : ℕ => (⌊z / d * n⌋₊ : ℝ) / n) U (𝓝 (z / d)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by positivity)))
  have hbound : P l + r / d ≤ P r + s / d := by
    refine le_of_tendsto_of_tendsto ((hP.tendsto l).add (hh r (by norm_num [r])))
      ((hP.tendsto r).add (hh s (by norm_num [s, l, r]))) ?_
    filter_upwards [h s (hC.trans_lt hs)] with n hn
    let A (t : ℝ) := (Icc 1 ⌊t * n⌋₊).filter (· ∈ S n)
    let B := (Ioc ⌊s / d * n⌋₊ ⌊r / d * n⌋₊).image (d * ·)
    have hB : ∀ x ∈ B, l * n < (x : ℝ) ∧ x ∈ A r := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hi₁, hi₂⟩ := mem_Ioc.mp hi
      have hlow : s * n < ((d * i : ℕ) : ℝ) := by
        have hlt : s / d * n < (i : ℝ) := Nat.lt_of_floor_lt hi₁
        rw [div_mul_eq_mul_div, div_lt_iff₀ hd'] at hlt
        rwa [Nat.cast_mul, mul_comm (d : ℝ)]
      have hu : (↑(d * i) : ℝ) ≤ r * n := by
        have hle := (Nat.cast_le (α := ℝ)).mpr hi₂
        have hle' := hle.trans (Nat.floor_le (show 0 ≤ r / d * n by unfold r; positivity))
        rw [div_mul_eq_mul_div, le_div_iff₀ hd'] at hle'
        rwa [Nat.cast_mul, mul_comm (d : ℝ)]
      refine ⟨(mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg n)).trans_lt hlow,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (by omega), Nat.le_floor hu⟩,
          hn _ (dvd_mul_right _ _) hlow.le⟩⟩
    have hdis : Disjoint (A l) B := by
      apply disjoint_left.mpr
      intro x hx hy
      have hle := (mem_Icc.mp (mem_filter.mp hx).1).2
      exact (hB x hy).1.not_ge ((Nat.cast_le.mpr hle).trans
        (Nat.floor_le (by unfold l; positivity)))
    have hsub : A l ∪ B ⊆ A r := by
      refine union_subset ?_ (fun x hx => (hB x hx).2)
      exact filter_subset_filter _ (Icc_subset_Icc_right
        (Nat.floor_mono (mul_le_mul_of_nonneg_right (hs.trans hr).le (Nat.cast_nonneg n))))
    have ht := card_le_card hsub
    rw [card_union_of_disjoint hdis] at ht
    unfold B at ht
    rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => d * i) from
      fun _ _ he => Nat.eq_of_mul_eq_mul_left hd he), Nat.card_Ioc] at ht
    change ((A l).card : ℝ) / n + _ ≤ ((A r).card : ℝ) / n + _
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (show (A l).card + ⌊r / d * n⌋₊ ≤ (A r).card + ⌊s / d * n⌋₊ by omega)) (Nat.cast_nonneg _)
  change P l < P r
  linarith [div_lt_div_of_pos_right hr hd']

/-- The ordinary window argument uses only the length of the list of
ceilings and the upper cutoff. This also applies to the tighter plan. -/
private theorem nine_plan {b : Strip} {s : ℝ} {p : Plan}
    (hsize : b.ceilings.length ≤ 5) (hright : (b.right.val : ℝ) ≤ 1 / 2)
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hplan : Valid b p a s)
    (hno : ∀ ce ∈ b.ceilings.zipIdx, ¬ HasConductor U S (5 + 2 * ce.2) (ce.1.val : ℝ)) :
    P b.right.val ≤ (2 * (b.left.val : ℝ) - 1 / 4) / 5 := by
  obtain ⟨hk, hlen, _, hs, htrim, hgate, hbound⟩ := hplan
  have hx := leastPositive_actualPeriod hP ha
  have htrim' : 4 * s ≤ 1 + (2 * (p.k : ℝ) - 1) * a := by
    simpa [Nat.cast_sub (show 1 ≤ 2 * p.k by omega)] using htrim
  have hz (u : ℝ) (hu : u ≤ 0) : windowMass P a u = 0 := by
    unfold windowMass
    rw [Shared.profile_of_nonpos hP.toIsProfile hu,
      Shared.profile_of_nonpos hP.toIsProfile (show u - a ≤ 0 by linarith), sub_self]
  have hsingle (u : ℝ) (hu : u ≤ s) : windowMass P a u ≤ a / 2 := by
    by_cases h : 0 ≤ u
    · have := Shared.twoSlots U S P a _ a hP hx u u h h (by linarith)
      linarith
    · rw [hz u (le_of_not_ge h)]
      linarith
  have hpack (u : ℝ) : windowMass P a u ≤ max 0 (u - a) := by
    have h := windowPrefix_packing hP u
    have hnon := Shared.profile_nonneg hP.toIsProfile (u - a)
    unfold windowMass
    linarith
  apply le_trans (windowPlan_bound hP hs p hlen ?_ ?_) hbound
  · rintro ⟨d, j⟩ hj
    change windowMass P a (s - ((p.k : ℝ) - 1 - j) * a) + windowMass P a (s - (j : ℝ) * a) ≤
      (pairTerm j d).eval a s
    have hjh := List.snd_lt_add_of_mem_zipIdx hj
    have hjl := List.le_snd_of_mem_zipIdx hj
    change (p.k + 1) / 2 ≤ j at hjl
    change j < (p.k + 1) / 2 + p.pairs.length at hjh
    have hj₁ : (j : ℝ) + 1 ≤ p.k := by exact_mod_cast (show j + 1 ≤ p.k by omega)
    have hj₂ : (p.k : ℝ) ≤ 2 * j := by exact_mod_cast (show p.k ≤ 2 * j by omega)
    let u := s - (j : ℝ) * a
    let v := s - ((p.k : ℝ) - 1 - j) * a
    have huv : u ≤ v := by
      dsimp [u, v]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj₂) ha.le, ha.le]
    have hvs : v ≤ s := by
      dsimp [v]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj₁) ha.le]
    have hbud : 2 * (u + v) ≤ 1 + a := by dsimp [u, v]; linarith only [htrim']
    by_cases hd : d = 0
    · subst d
      have h := add_le_add (hsingle v hvs) (hpack u)
      simpa [pairTerm, Term.eval, NQ.val_ofFrac, u, v, Nat.cast_add, add_mul, sub_sub, add_assoc,
        one_mul, div_eq_mul_inv, mul_comm, mul_add] using h
    · obtain ⟨⟨h5, _, hdMax⟩, gates⟩ := hgate (d, j) hj hd
      change 5 ≤ d at h5
      change d ≤ 5 + 2 * b.ceilings.length at hdMax
      have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have cRate : ((rate d).val : ℝ) = ((d : ℝ) + 1) / (2 * d) := by
        simp [rate, NQ.val_ofFrac _ (show 0 < 2 * d by omega)]
      simp only [pairTerm, hd, ↓reduceIte, Term.eval, Option.elim_none, add_zero, cRate]
      change windowMass P a v + windowMass P a u ≤ _
      by_cases hu : 0 ≤ u
      · rw [add_comm]
        apply window_pair_cap hP hS ha hu huv hbud h5 (by omega)
        intro e he he5 hed H
        let i := (e - 5) / 2
        have hei : 5 + 2 * i = e := by obtain ⟨m, hm⟩ := he; dsimp [i]; omega
        have hi : i < b.ceilings.length := by omega
        let C := b.ceilings[i]
        have hce : (C, i) ∈ b.ceilings.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [C])
        have hg := gates (C, i) hce (by simpa only [hei] using hed)
        change (gateLeft (5 + 2 * i) d : ℝ) * s ≤
          (gateRight j (5 + 2 * i) d : ℝ) * a + 2 * d * (C.val : ℝ) at hg
        rw [hei] at hg
        simp only [gateLeft, gateRight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hg
        have hthreshold : (copies e d : ℝ) * (u - (d + (e : ℝ)) / (2 * d) * a) ≤ C.val := by
          apply le_of_mul_le_mul_left (a := 2 * (d : ℝ)) _ (by positivity)
          dsimp [u]
          field_simp
          nlinarith only [hg]
        apply hno (C, i) hce
        intro θ hθ
        simpa only [hei] using H θ (hthreshold.trans_lt hθ)
      · rw [hz u (le_of_not_ge hu), add_zero]
        apply (hsingle v hvs).trans
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * (d : ℝ))]
        linarith
  · intro ho
    let j := p.k / 2
    have hkj : p.k = 2 * j + 1 := by dsimp [j]; omega
    have hkj' : (p.k : ℝ) = 2 * (j : ℝ) + 1 := by exact_mod_cast hkj
    let u := s - (j : ℝ) * a
    have hu : 4 * u ≤ 1 + a := by dsimp [u]; nlinarith only [htrim', congrArg (· * a) hkj']
    cases hp : p.centralPacking
    · change windowMass P a u ≤ 2 * a / 7
      by_cases h : 0 ≤ u
      · exact window_self_cap hP hS ha h hu
      · rw [hz u (le_of_not_ge h)]
        linarith
    · change windowMass P a u ≤ max 0 (s - ((j : ℝ) + 1) * a)
      convert hpack u using 2
      dsimp [u]
      ring

/-- On the first strip the non-five ceilings lie below the left endpoint.
Their tails would force growth beyond the common upper bound. -/
private theorem nine_excluded (hP : StandingProfile U S P a)
    (h6 : ∀ᶠ n in U, 6 ∣ n) (hm : P (9 / 22) = (2 * (9 / 22) - 1 / 4) / 5)
    (h5 : ¬ HasConductor U S 5 (9 / 22)) :
    ∀ ce ∈ strip0.ceilings.zipIdx, ¬ HasConductor U S (5 + 2 * ce.2) ce.1.val := by
  intro ce hce hC
  have hb : strip0 ∈ strips := by simp [strips]
  rcases strip_conductor_rows hb hce with ⟨h0, hC'⟩ | ⟨he, g, hg, hl, hr, hC'⟩
  · rw [h0, hC'] at hC
    apply h5
    simpa [strip0, NQ.val, NQ.den] using hC
  · have hceil : (ce.1.val : ℝ) ≤ 9 / 22 := by
      have hmem : ce.1 ∈ strip0.ceilings :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hce)
      simp only [strip0, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h <;> rw [h] <;> norm_num [NQ.val, NQ.den]
    have ht := nine_growth hP (by omega) hceil hC
    rw [← hC'] at hC
    have h := profile_le_of_upper_conductor he hg hP h6 hC
    obtain ⟨_, _, _, _, _, hbound⟩ := T1Conductor.gate_geometry he hg
    rw [hl] at hbound
    rw [hr] at h
    norm_num [strip0, NQ.val, NQ.den] at h hbound
    linarith

/-- The two short-prefix estimates meet the ordinary strips at 9/22. -/
theorem order_five_nine : OrderFivePositive (9 / 22) := by
  intro U S P a hP hS ha hm
  by_cases hb : 2 / 25 < a
  · have h := order_five_nine_pos hP hS hm
    have hg : a < 1 / 11 := by
      by_contra! hge
      have ht := windowPrefix_packing hP (1 / 11)
      rw [max_eq_left (sub_nonpos.mpr hge)] at ht
      exact h.not_ge ht
    exact order_five_big_gap hP hS le_rfl (by norm_num) hb (by linarith) hm
  by_contra h5
  have hno := nine_excluded hP (hS.mono fun _ h => h.1) hm h5
  rcases le_or_gt a (1 / 100) with h | h
  · obtain ⟨C7, C9, hm7, hm9, hC7, hC9⟩ :=
      smallCeilingRows (show strip0 ∈ strips by simp [strips])
    have h7 : ¬ HasConductor U S 7 (1 / 3) := fun h => hno (C7, 1) hm7 (h.mono hC7)
    have h9 : ¬ HasConductor U S 9 (1 / 3) := fun h => hno (C9, 2) hm9 (h.mono hC9)
    linarith [smallMin_profile_saving hP hS le_rfl (by norm_num) h h5 h7 h9]
  obtain ⟨p, s, hp⟩ := chain_sound nine_checked (a := a)
    (by simpa [NQ.val, NQ.den] using h.le) (by simpa [NQ.val, NQ.den] using le_of_not_gt hb)
    (by intro he; cases he)
  have ht := nine_plan (by decide) (by norm_num [nineStrip, strip0, NQ.val, NQ.den])
    hP hS ha hp hno
  norm_num [nineStrip, strip0, NQ.val, NQ.den] at ht
  linarith [Shared.profile_monotone hP.toIsProfile (show (9 : ℝ) / 22 ≤ 5 / 12 by norm_num)]

end Erdos361.Reciprocal
