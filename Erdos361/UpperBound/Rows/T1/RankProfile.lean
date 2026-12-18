module

public import Erdos361.Certificates.Ranks.Sound
public import Erdos361.UpperBound.General.RankProfilePacking
import Erdos361.UpperBound.General.SaturatedPair
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-! # From a saturated half-support to the rank costs for a divisibility class -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.T1

open Certificates.Ranks

/-- A filled tail with a convergent rescaled threshold supplies the corresponding
label tail at its limiting height. -/
theorem labelTail_of_scaled_threshold {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {e : ℕ} {r : ZMod e} {H : ℕ → ℝ} {h : ℝ} (hl : l ≤ atTop)
    (hH : Tendsto (fun n => H n / n) l (𝓝 h))
    (hmem : ∀ᶠ n in l, ∀ z : ℕ, (z : ZMod e) = r → H n ≤ z → z ∈ S n) :
    LabelTail l S e r h := by
  intro ε hε
  filter_upwards [hH.eventually (gt_mem_nhds (lt_add_of_pos_right h hε)), hmem,
    hl (eventually_gt_atTop 0)] with n hcut htn hn
  intro z hz hheight
  exact htn z hz (((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hcut).le.trans hheight)

/-- Sort the positive nonzero labels of a saturated pair. Half-support omission bounds
their number, the physical rank words bound their minima, and packing bounds their mass. -/
theorem saturated_rank_profile_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c ℓ : ℝ} {D e : ℕ} [NeZero e] {b : ZMod e} (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n in U, D ∣ n) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1)
    (hgap : c < ℓ) (hℓ : ℓ ≤ 1) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (C : Finset (ZMod e)) (hC0 : 0 ∈ C) (hC : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ r ∈ C, LabelTail U S e r (1 - ℓ)) :
    ∃ (m : ℕ) (z : ℕ → ℝ), m ≤ (e - 1) / 2 ∧
      (e : ℝ) * P c ≤ ((m : ℝ) + 1) * c - a - ∑ j ∈ Finset.Icc 1 m, z j ∧
      RankCosts D e m ℓ z := by
  classical
  have hc₀ := ha.trans hac
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  obtain ⟨μ, lam, hprof⟩ := exists_labelProfile U (S := S) hc₀ e
  let Q := Finset.univ.filter fun r : ZMod e => r ≠ 0 ∧ 0 < μ r
  have hnot₀ : 0 ∉ Q := by simp [Q]
  have himg : (C.image (b - ·)).card = C.card :=
    Finset.card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have hdisj : Disjoint (insert 0 Q) (C.image (b - ·)) := by
    rw [Finset.disjoint_left]
    intro r hr hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_insert.mp hr with hz | hr
    · exact hmiss (by simpa [sub_eq_zero.mp hz] using Finset.add_mem_add ht hC0)
    · have hμ := (Finset.mem_filter.mp hr).2.2
      have hzero := labelMass_zero_of_complementTail hP hc₀ (by linarith) (by linarith)
        hb hprof (htail t ht)
      linarith
  have hcard := Finset.card_le_card (Finset.subset_univ (insert 0 Q ∪ C.image (b - ·)))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hnot₀, himg, Finset.card_univ, ZMod.card] at hcard
  have hm : Q.card ≤ (e - 1) / 2 := by omega
  let E := (Q.equivFinOfCardEq rfl).symm
  let raw (i : Fin Q.card) := lam (E i).1
  let σ := Tuple.sort raw
  let r (i : Fin Q.card) := (E (σ i)).1
  have hrinj : Function.Injective r := Subtype.val_injective.comp (E.injective.comp σ.injective)
  have hrmono : Monotone (fun i => lam (r i)) := Tuple.monotone_sort raw
  let R (j : ℕ) := if hj : j ∈ Finset.Icc 1 Q.card then r ⟨j-1, by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; omega⟩ else 0
  have hpos (j : ℕ) (hj : j ∈ Finset.Icc 1 Q.card) : R j ≠ 0 ∧ 0 < μ (R j) := by
    simp only [R, dite_eq_left hj]
    exact (Finset.mem_filter.mp (E (σ _)).2).2
  have hinj : Set.InjOn R (Finset.Icc 1 Q.card) := by
    intro i hi j hj h
    change i ∈ Finset.Icc 1 Q.card at hi
    change j ∈ Finset.Icc 1 Q.card at hj
    simp only [R, dite_eq_left hi, dite_eq_left hj] at h
    have hval := congrArg Fin.val (hrinj h)
    have hi' := (Finset.mem_Icc.mp hi).1
    have hj' := (Finset.mem_Icc.mp hj).1
    change i - 1 = j - 1 at hval
    omega
  have hexh (q : ZMod e) (hq : q ≠ 0) (hμ : 0 < μ q) : ∃ j ∈ Finset.Icc 1 Q.card, R j = q := by
    let x : Q := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hμ⟩⟩
    let i := (σ.trans E).symm x
    have hi : i.val + 1 ∈ Finset.Icc 1 Q.card := Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩
    refine ⟨i.val + 1, hi, ?_⟩
    simp only [R, dite_eq_left hi]
    have hi' : (⟨i.val + 1 - 1, by omega⟩ : Fin Q.card) = i := Fin.ext (Nat.add_sub_cancel _ _)
    rw [hi']
    exact congrArg Subtype.val ((σ.trans E).apply_symm_apply x)
  have hsort (i : ℕ) (hi : i ∈ Finset.Icc 1 Q.card) (j : ℕ) (hj : j ∈ Finset.Icc 1 Q.card)
      (hij : i ≤ j) : lam (R i) ≤ lam (R j) := by
    simp only [R, dite_eq_left hi, dite_eq_left hj]
    apply hrmono
    change i - 1 ≤ j - 1
    omega
  let z (j : ℕ) := max 0 (lam (R j))
  have hz (j : ℕ) (hj : j ∈ Finset.Icc 1 Q.card) : z j = lam (R j) :=
    max_eq_right (ha.trans (labelPacking he hP hc₀ hprof (hpos j hj).2).2)
  have hpack := profileLabelMass_le_packing hP hprof hc₀ le_rfl hac R hpos hinj hexh
  have hword {k : ℕ} (js : Fin k → ℕ) (hjs : ∀ i, js i ∈ Finset.Icc 1 Q.card)
      (hpass : ∀ d, d ∣ e → ¬d ∣ D → threshold e d ≤ ∑ i, projection e d (js i)) :
      ℓ ≤ ∑ i, z (js i) := by
    have hcost := one_sub_tail_le_rankLabelScales hP hprof hc₀ hb C hC0 hC (by linarith)
      htail R hpos hinj hsort js hjs (fun d _ hd hb' => by
        have hD : ¬ d ∣ D := by
          intro h
          obtain ⟨n, hn, hbn⟩ := (hn.and hb).exists
          rw [← hbn, ZMod.cast_natCast hd] at hb'
          exact hb' ((ZMod.natCast_eq_zero_iff n d).mpr (h.trans hn))
        change halfSupportRank e d ≤ ∑ i, projection e d (js i)
        simpa only [threshold_eq, halfSupportRank] using hpass d hd hD)
    rw [Finset.sum_congr rfl (fun i _ => hz (js i) (hjs i))]
    linarith
  refine ⟨Q.card, z, hm, ?_, ⟨fun j => le_max_left _ _, ?_, ?_⟩⟩
  · rw [Finset.sum_congr rfl hz]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hpack
    simp only [Nat.add_sub_cancel] at hpack
    linarith
  · intro j hj hjm k _ h
    have hw := hword (fun _ : Fin k => j) (fun _ => Finset.mem_Icc.mpr ⟨hj, hjm⟩)
      (fun d hd hd' => by simpa [nsmul_eq_mul] using h d hd hd')
    simpa [nsmul_eq_mul] using hw
  · intro j k hj hjm hk hkm h
    have hw := hword ![j, k] (fun i => by
      fin_cases i <;> exact Finset.mem_Icc.mpr (by constructor <;> assumption))
      (fun d hd hd' => by simpa [Fin.sum_univ_two] using h d hd hd')
    simpa [Fin.sum_univ_two] using hw

end Erdos361.T1
