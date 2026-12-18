module

public import Erdos361.UpperBound.Outer.LowBands.Band5CoarseRows
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical rows for the aperiodic Band 5 onset certificates -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared Certificates Certificates.LowBandsDense Certificates.Band5Onset

private theorem cast_onset_shiftedTarget {d b : ℕ} [NeZero d] (r : ZMod d) :
    (Band5Onset.shiftedTarget d b r.val : ZMod d) = (b : ZMod d) - (r + r) := by
  have hle : 2 * r.val % d ≤ b + d :=
    (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))).le.trans (Nat.le_add_left _ _)
  rw [Band5Onset.shiftedTarget, ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
  ring

/-- The least missing majority supplies each physical inequality of its onset certificate. -/
theorem band5_onset_physical_of_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {d b : ℕ} [NeZero d] {A : Finset (ZMod d)} {μ z : ZMod d → ℝ} {c r : ZMod d}
    {σ : ZMod d ≃+ ZMod d} (hσ : σ c = b)
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 42)
    (hL : LabelProfile U S u d μ z) (hZ : PositiveLabelOnsets U S u d A z) (hz₀ : z 0 = a)
    (hA0 : 0 ∈ A) (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊u * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = c)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊u * n⌋₊ r).card)
    (hsparse : ∀ e : ℕ, 0 < e → e < d → ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) → ¬ e ∣ n →
      ∀ q : ZMod e, 2 * (windowFiber (S n) (leastPositive (S n)) e ⌊u * n⌋₊ q).card ≤
        leastPositive (S n) / e) :
    Band5Onset.Physical d b (σ r).val (band5Labels A σ) a
      (fun j => μ (σ.symm (j : ZMod d))) (fun j => z (σ.symm (j : ZMod d))) := by
  let B := band5Labels A σ
  let f (j : ℕ) := σ.symm (j : ZMod d)
  have hf₀ : f 0 = 0 := by simp [f]
  have hσf (j : ℕ) : σ (f j) = j := σ.apply_symm_apply _
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hu0 : 0 ≤ u := by norm_num [u]
  have hu' : u ≤ 1 / 5 := by norm_num [u]
  have hau : a ≤ u := ha.trans (by norm_num [u])
  have ha0 : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hdvd := hfib.mono fun _ h => h.2.1
  have hperiod : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) :=
    hfib.mono fun _ h => ⟨h.1, h.2.1⟩
  have hfA {j : ℕ} (hj : j ∈ B) : f j ∈ A := (mem_band5Labels.mp hj).2
  have hwm {W : List ℕ} (hW : ∀ j ∈ W, j ∈ B) : ∀ x ∈ W.map f, x ∈ A := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hfA (hW j hj)
  have hsum (W : List ℕ) : (W.map f).sum = f (Band5Transport.label d W) := by
    rw [show W.map f = (W.map fun i : ℕ => (i : ZMod d)).map σ.symm from by simp [List.map_map, f],
      ← map_list_sum, ← Nat.cast_list_sum]
    simp [f, Band5Transport.label, ZMod.natCast_mod]
  have hhit (W : List ℕ) (hW : Band5Transport.label d W = b) : (W.map f).sum = c := by
    apply σ.injective
    rw [hsum, hσf, hW, hσ]
  have hcom {i j : ℕ} (hh : Completes d b B i j) : WordSum A 3 (c - (f i + f j)) := by
    obtain ⟨v, hv, w, hw, g, hg, heq⟩ := hh
    refine ⟨[f v, f w, f g], by simp, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hfA hv
      · exact hfA hw
      · exact hfA hg
    · apply σ.injective
      simp only [List.sum_cons, List.sum_nil, add_zero, map_add, map_sub, hσf, hσ]
      have hcast := congrArg (fun j : ℕ => (j : ZMod d)) heq
      rw [ZMod.natCast_mod] at hcast
      push_cast at hcast
      rw [eq_sub_iff_add_eq]
      convert hcast using 1
      ring
  have hxE : ∀ᶠ n : ℕ in U, leastPositive (S n) ≤ ⌊u * n⌋₊ := by
    obtain ⟨m, hm, _⟩ := hZ 0 hA0
    exact hm.mono fun n hn => by
      obtain ⟨hpos, htop, hmS, _⟩ := mem_labelMembers.mp hn.1
      have hmin : leastPositive (S n) ≤ m n := Nat.sInf_le ⟨hpos, hmS⟩
      exact hmin.trans htop
  have hcoarse (e q : ℕ) (he : 0 < e) (helt : e < d) (hed : e ∣ d) (hmiss : b % e ≠ 0) :
      ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
        2 * (windowFiber (S n) (leastPositive (S n)) e ⌊u * n⌋₊ (ZMod.cast (f q) : ZMod e)).card ≤
          leastPositive (S n) / e := by
    filter_upwards [hperiod, hb, hsparse e he helt] with n hn hbn hsp
    have hdiv := hed.trans hn.2
    have hbn' : σ (n : ZMod d) = b := by simpa only [hbn] using hσ
    exact ⟨hn.1, hdiv, hsp hdiv (band5_not_dvd_of_normalized_target hed σ hbn' hmiss) _⟩
  change Band5Onset.Physical d b (σ r).val B a (μ ∘ f) (z ∘ f)
  refine ⟨ha0, ha, fun j _ => labelMass_nonneg hL (f j), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (hZ.bounds hP hu0 hd hL (hfA hj)).1
  · intro j hj
    exact (hZ.bounds hP hu0 hd hL (hfA hj)).2
  · simpa only [Function.comp_apply, hf₀] using hz₀
  · intro W hW
    have hrow := hZ.closure hP hA (W.map f) (hwm fun j hj => (hW.2 j hj).2)
      (by simpa using hW.1)
    rw [hsum, List.map_map] at hrow
    have hmem : Band5Transport.label d W ∈ B ↔ f (Band5Transport.label d W) ∈ A := by
      rw [show B = band5Labels A σ from rfl, mem_band5Labels]
      exact ⟨And.right, fun h => ⟨Nat.mod_lt _ hd, h⟩⟩
    simpa only [hmem, Function.comp_apply] using hrow
  · intro W hW ht
    have hWsum : σ ((W.map f).sum) = (b : ZMod d) - (σ r + σ r) := by
      rw [hsum, hσf, ht, cast_onset_shiftedTarget]
    have htarget : r + r + (W.map f).sum = c := by
      apply σ.injective
      simp only [map_add, hWsum, hσ]
      abel
    have hrow := band5_shifted_onset_row hP hu0 hau hZ hb le_rfl hd hfib (W.map f)
      (hwm fun j hj => (hW.2 j hj).2) htarget
    simpa only [List.map_map] using hrow
  · intro i hi j hj hcase
    rcases hcase with hout | hc'
    · have hfadd : f ((i + j) % d) = f i + f j := by simp [f, ZMod.natCast_mod]
      have hnot : f i + f j ∉ A := fun hin =>
        hout (mem_band5Labels.mpr ⟨Nat.mod_lt _ hd, show f ((i + j) % d) ∈ A by rwa [hfadd]⟩)
      have hrow := hZ.closure hP hA [f i, f j] (by simpa using ⟨hfA hi, hfA hj⟩) (by simp)
      have hfit₁ := (hZ.bounds hP hu0 hd hL (hfA hi)).2
      have hfit₂ := (hZ.bounds hP hu0 hd hL (hfA hj)).2
      simp [hnot] at hrow
      dsimp
      linarith
    · exact band5_pair_mass_le hP hu0 hu' hd hL hA hb hperiod (hcom hc')
  · intro i hi hcomp
    obtain ⟨m, hm, hmlim⟩ := hZ _ (hfA hi)
    have hlo : ∀ᶠ n : ℕ in U, m n ≤ ⌊u * n⌋₊ ∧
        ∀ y ∈ labelMembers (S n) ⌊u * n⌋₊ d (f i), m n ≤ y :=
      hm.mono fun _ h => ⟨(mem_labelMembers.mp h.1).2.1, h.2⟩
    have hhalf := band5_halfFiber_of_completion hP hu0 hu' hd hA hb hperiod (hcom hcomp)
    dsimp
    linarith [band5_labelMass_le_halfStrip hP hu0 hd hL hmlim hlo
      ((hperiod.and hhalf).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩)]
  · intro e q he he' hed hmissing _
    let : NeZero e := ⟨by omega⟩
    exact band5_normalized_coarse_half (A := A) hP hu0 hed σ hL hxE
      (hcoarse e q (by omega) he' hed hmissing)
  · intro e q he he' hed hmissing _ habs
    let : NeZero e := ⟨by omega⟩
    exact band5_normalized_coarse_absent_half hP hu0 hed σ hL hA habs
      (hcoarse e q (by omega) he' hed hmissing)
  · intro hdense W hW ht
    have hrow := band5_zero_onset_row hP hu0 hau hd hL hZ hA0 hdvd hb
      (by simpa only [Function.comp_apply, hf₀] using hdense) (W.map f)
      (hwm fun j hj => (hW.2 j hj).2) (hhit W ht)
    simpa only [List.map_map, Function.comp_apply, hf₀] using hrow
  · intro i hi _ hdense W hW ht hk
    let V := W.filter (· != i)
    have hlift := (band5_word_split f i W).trans (hhit W ht)
    have hrow := packingLevRow_of_profile hP hd hu0 hdvd hL hA hb hdense hk (V.map f)
      (hwm fun j hj => (hW.2 j (List.mem_of_mem_filter hj)).2) hlift
    have hlen : W.count i + V.length = W.length := by
      simpa [V, nsmul_eq_mul] using band5_word_split (fun _ => (1 : ℕ)) i W
    have hmass : (W.count i : ℝ) * μ (f i) + (V.map (μ ∘ f)).sum = (W.map (μ ∘ f)).sum := by
      simpa only [V, nsmul_eq_mul, Function.comp_apply] using band5_word_split (μ ∘ f) i W
    rw [List.map_map, List.length_map, hmass, ← Nat.cast_add, hlen] at hrow
    linarith

end Erdos361
