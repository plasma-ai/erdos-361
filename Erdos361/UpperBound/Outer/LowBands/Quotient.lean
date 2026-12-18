module

public import Erdos361.Certificates.LowBandsDense.Sound
public import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ZMod.Units

/-! # The aperiodic quotient of a row and the unit normalization of the target

A row that misses the target in `h` copies has, by Kneser's theorem, a quotient of order
`d ∣ x` with `d ∤ n` in which its `h`-fold sums are aperiodic, still miss the target, and
`h (|A| - 1) + 2 ≤ d` (`exists_rowQuotient`). The supports, the packing rows and the shifted
rows are invariant under additive automorphisms of `ZMod d`. Multiplying by a unit takes the
target to a divisor of `d` divisible by every common divisor of `d` and `n`, so the caps of the
kernel checks, stated at such divisors, bound the masses at every target (`sum_le_of_topCap`,
`sum_le_of_shiftedCap`). -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

open Certificates.LowBandsDense

/-! ## Automorphisms -/

section Automorphism

variable {d : ℕ} (σ : ZMod d ≃+ ZMod d)

/-- The image of a word of labels of `A` is a word of labels of `σ A`. -/
theorem wordSum_image {A : Finset (ZMod d)} {k : ℕ} {y : ZMod d} (h : WordSum A k y) :
    WordSum (A.image σ) k (σ y) := by
  obtain ⟨w, hlen, hw, rfl⟩ := h
  refine ⟨w.map σ, by rwa [List.length_map], fun r hr => ?_, (map_list_sum σ w).symm⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact Finset.mem_image_of_mem σ (hw a ha)

/-- The image under `σ⁻¹` of the image under `σ` is the set itself. -/
theorem image_symm_image (A : Finset (ZMod d)) : (A.image σ).image σ.symm = A := by
  rw [Finset.image_image]
  convert Finset.image_id (s := A)
  ext r
  simp

/-- Words of `σ A` are the images of words of `A`. -/
theorem wordSum_image_iff {A : Finset (ZMod d)} {k : ℕ} {y : ZMod d} :
    WordSum (A.image σ) k (σ y) ↔ WordSum A k y := by
  refine ⟨fun h => ?_, wordSum_image σ⟩
  have := wordSum_image σ.symm h
  rwa [image_symm_image, AddEquiv.symm_apply_apply] at this

/-- The image of a support is a support. -/
theorem Certificates.LowBandsDense.Support.image {k : ℕ} {A : Finset (ZMod d)} (hA : Support d k A) :
    Support d k (A.image σ) := by
  refine ⟨?_, ?_, fun g hg => ?_⟩
  · simpa using Finset.mem_image_of_mem σ hA.zero_mem
  · rw [Finset.card_image_of_injective _ σ.injective]
    exact hA.card
  · have : σ.symm g = 0 := hA.aperiodic _ fun y hy => by
      have := hg _ ((wordSum_image_iff σ).mpr hy)
      rwa [← σ.apply_symm_apply g, ← map_add, wordSum_image_iff] at this
    simpa using congrArg σ this

/-- A word of labels of `σ A`, pulled back by `σ`, is a word of labels of `A`. -/
theorem mem_of_mem_map_symm {A : Finset (ZMod d)} {w : List (ZMod d)}
    (hw : ∀ r ∈ w, r ∈ A.image σ) : ∀ r ∈ w.map σ.symm, r ∈ A := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hw a ha)
  simpa using hb

/-- The packing rows are invariant under automorphisms. -/
theorem PackingRows.image {A : Finset (ZMod d)} {b : ZMod d} {t : ℝ} {μ : ZMod d → ℝ}
    (h : PackingRows d A b t μ) : PackingRows d (A.image σ) (σ b) t (fun r => μ (σ.symm r)) := by
  have hmap (w : List (ZMod d)) :
      ((w.map σ.symm).map μ).sum = (w.map fun r => μ (σ.symm r)).sum := by
    rw [List.map_map]
    rfl
  have hsum (w : List (ZMod d)) : (w.map σ.symm).sum = σ.symm w.sum := (map_list_sum σ.symm w).symm
  refine ⟨fun r => h.nonneg _, fun r hr => h.zero_of_notMem _ fun hA => hr ?_,
    fun r => h.le _, fun w hw hout => ?_, fun hz w hw hb => ?_, fun i hi m hm w hw hb => ?_⟩
  · simpa using Finset.mem_image_of_mem σ hA
  · have := h.closure _ (mem_of_mem_map_symm σ hw) fun hin => hout (by
      rw [hsum] at hin
      simpa using Finset.mem_image_of_mem σ hin)
    rwa [hmap, List.length_map] at this
  · have := h.zero (by simpa using hz) _ (mem_of_mem_map_symm σ hw) (by
      rw [hsum, hb, AddEquiv.symm_apply_apply])
    rw [hmap, List.length_map] at this
    simpa using this
  · have := h.lev _ hi m hm _ (mem_of_mem_map_symm σ hw) (by
      rw [hsum, ← map_nsmul, ← map_add, hb, AddEquiv.symm_apply_apply])
    rwa [hmap, List.length_map] at this

/-- The shifted rows are invariant under automorphisms. -/
theorem ShiftedRows.image {A : Finset (ZMod d)} {b c : ZMod d} {t C : ℝ} {μ : ZMod d → ℝ}
    (h : ShiftedRows d A b t μ c C) :
    ShiftedRows d (A.image σ) (σ b) t (fun r => μ (σ.symm r)) (σ c) C := by
  intro w hw hb
  have := h _ (mem_of_mem_map_symm σ hw) (by
    rw [← map_list_sum, ← σ.symm_apply_apply c, ← map_add, hb, AddEquiv.symm_apply_apply])
  rw [List.map_map, List.length_map] at this
  exact this

end Automorphism

/-! ## Unit normalization -/

/-- Some automorphism takes the residue of `n` to a proper divisor of `d` divisible by every
common divisor of `d` and `n`. -/
theorem exists_divisor_target {d n : ℕ} [NeZero d] (hdn : ¬ d ∣ n) :
    ∃ σ : ZMod d ≃+ ZMod d, ∃ b : ℕ, b ∣ d ∧ b < d ∧ (∀ g, g ∣ d → g ∣ n → g ∣ b) ∧
      σ (n : ZMod d) = b := by
  obtain ⟨b, hbd, u, hu, hn⟩ := ZMod.eq_unit_mul_divisor (n : ZMod d)
  let σ := DistribMulAction.toAddEquiv (ZMod d) hu.unit⁻¹
  have hσ (y : ZMod d) : σ y = ((hu.unit⁻¹ : (ZMod d)ˣ) : ZMod d) * y := rfl
  have hσn : σ (n : ZMod d) = b := by
    rw [hσ, hn, ← mul_assoc, hu.val_inv_mul, one_mul]
  refine ⟨σ, b, hbd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) hbd)
    fun hb => hdn ?_, fun g hg hgn => ?_, hσn⟩
  · rw [← ZMod.natCast_eq_zero_iff, hn, hb, ZMod.natCast_self, mul_zero]
  · rw [← ZMod.natCast_eq_zero_iff]
    have := congrArg (ZMod.castHom hg (ZMod g)) hσn
    rw [hσ, map_mul, map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff n g).mpr hgn,
      mul_zero] at this
    exact this.symm

/-- **Top cap at any target.** Caps at the proper divisors of `d` divisible by every common
divisor of `d` and `n` bound the masses of a support whose sums miss `n`. -/
theorem sum_le_of_topCap {d k n : ℕ} [NeZero d] {t cap : ℝ}
    (hcap : ∀ b : ℕ, b ∣ d → b < d → (∀ g, g ∣ d → g ∣ n → g ∣ b) → TopCap d b k t cap)
    (hdn : ¬ d ∣ n) {A : Finset (ZMod d)} (hA : Support d k A)
    (hmiss : ¬ WordSum A k (n : ZMod d)) {μ : ZMod d → ℝ} (hrows : PackingRows d A n t μ) :
    ∑ r, μ r ≤ d * cap := by
  obtain ⟨σ, b, hbd, hbl, hgb, hσ⟩ := exists_divisor_target hdn
  have := hcap b hbd hbl hgb _ (hA.image σ) (by rwa [← hσ, wordSum_image_iff]) _
    (hσ ▸ hrows.image σ)
  rwa [show ∑ r, μ (σ.symm r) = ∑ r, μ r from Equiv.sum_comp σ.symm.toEquiv μ] at this

/-- **Shifted cap at any target.** -/
theorem sum_le_of_shiftedCap {d k n : ℕ} [NeZero d] {t cap : ℝ}
    (hcap : ∀ b : ℕ, b ∣ d → b < d → (∀ g, g ∣ d → g ∣ n → g ∣ b) → ShiftedCap d b k t cap)
    (hdn : ¬ d ∣ n) {A : Finset (ZMod d)} (hA : Support d k A) {r : ZMod d} (hr : r ∈ A)
    (hmiss : ¬ WordSum A k ((n : ZMod d) - (r + r))) {μ : ZMod d → ℝ}
    (hrows : PackingRows d A n t μ) (hshift : ShiftedRows d A n t μ (r + r) (2 * t)) :
    ∑ r, μ r ≤ d * cap := by
  obtain ⟨σ, b, hbd, hbl, hgb, hσ⟩ := exists_divisor_target hdn
  have := hcap b hbd hbl hgb _ (hA.image σ) (σ r) (Finset.mem_image_of_mem σ hr)
    (by rwa [← hσ, ← map_add, ← map_sub, wordSum_image_iff]) _ (hσ ▸ hrows.image σ)
    (by simpa only [hσ, map_add] using hshift.image σ)
  rwa [show ∑ r, μ (σ.symm r) = ∑ r, μ r from Equiv.sum_comp σ.symm.toEquiv μ] at this

/-! ## The aperiodic quotient of a row -/

/-- With zero a label, the `h`-fold sumset is the set of sums of at most `h` labels. -/
theorem mem_sumFinset_iff_wordSum {d h : ℕ} {B : Finset (ZMod d)} (h0 : 0 ∈ B) {y : ZMod d} :
    y ∈ OpenMathAgents.sumFinset (fun _ : Fin h => B) ↔ WordSum B h y := by
  rw [OpenMathAgents.mem_sumFinset_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨List.ofFn f, by simp, fun r hr => ?_, List.sum_ofFn⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact hf i
  · rintro ⟨w, hw, hwB, rfl⟩
    obtain ⟨v, hv, hvB, hvs⟩ : ∃ v : List (ZMod d), v.length = h ∧ (∀ r ∈ v, r ∈ B) ∧
        v.sum = w.sum := by
      refine ⟨w ++ List.replicate (h - w.length) 0, by simp; omega, fun r hr => ?_, by simp⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hwB r hr
      · rw [List.eq_of_mem_replicate hr]
        exact h0
    subst hv
    exact ⟨fun i => v[i.1], fun i => hvB _ (List.getElem_mem i.2), by
      rw [Fin.sum_univ_getElem, hvs]⟩

/-- The image of a row modulo a multiple `x` of `d` is the row modulo `d`. -/
theorem image_cast_rowResidues {S : AddSubmonoid ℕ} {x d Y : ℕ} (hdx : d ∣ x) :
    (rowResidues S x Y).image (ZMod.cast : ZMod x → ZMod d) = rowResidues S d Y := by
  classical
  unfold rowResidues
  rw [Finset.image_image]
  exact Finset.image_congr fun y _ => ZMod.cast_natCast hdx y

/-- **Aperiodic quotient.** A row of `h` copies within the padding budget has a quotient of
order `d ∣ x` with `d ∤ n` whose row is a support of arity `h` with sums missing `n`. -/
theorem exists_rowQuotient {S : AddSubmonoid ℕ} {n x Y h : ℕ} (hn : n ∉ S) (hxS : x ∈ S)
    (hx : 0 < x) (hh : 0 < h) (hbudget : h * Y < n + x) :
    ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ 0 < d ∧ Support d h (rowResidues S d Y) ∧
      ¬ WordSum (rowResidues S d Y) h (n : ZMod d) := by
  classical
  let : NeZero x := ⟨hx.ne'⟩
  let A : Fin h → Finset (ZMod x) := fun _ => rowResidues S x Y
  have hmiss : (n : ZMod x) ∉ OpenMathAgents.sumFinset A :=
    natCast_notMem_sumFinset_rowResidues hxS hn hbudget
  obtain ⟨d, hdx, hd, hpre, hap, -, hrank, -⟩ :=
    Shared.kneserZModQuotient x h A hh fun _ => ⟨0, zero_mem_rowResidues S x Y⟩
  let : NeZero d := ⟨hd.ne'⟩
  set B := rowResidues S d Y
  have hB : ∀ i : Fin h, (A i).image (ZMod.cast : ZMod x → ZMod d) = B := fun _ =>
    image_cast_rowResidues hdx
  simp only [hB] at hpre hap hrank
  have h0 : (0 : ZMod d) ∈ B := zero_mem_rowResidues S d Y
  have hmissd : ¬ WordSum B h (n : ZMod d) := by
    rw [← mem_sumFinset_iff_wordSum h0, ← ZMod.cast_natCast hdx n, ← hpre]
    exact hmiss
  have hdn : ¬ d ∣ n := fun hdn => hmissd ⟨[], by simp, by simp,
    by rw [List.sum_nil, (ZMod.natCast_eq_zero_iff n d).mpr hdn]⟩
  have hsum := hrank _ hmiss
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hsub : h * (B.card - 1) + h = h * B.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  refine ⟨d, hdx, hdn, hd, ⟨h0, by change h * (B.card - 1) + 2 ≤ d; omega, fun g hg => hap g ?_⟩,
    hmissd⟩
  have hsub : g +ᵥ OpenMathAgents.sumFinset (fun _ : Fin h => B) ⊆
      OpenMathAgents.sumFinset (fun _ : Fin h => B) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_vadd_finset.mp hy
    exact (mem_sumFinset_iff_wordSum h0).mpr (hg z ((mem_sumFinset_iff_wordSum h0).mp hz))
  exact Finset.eq_of_subset_of_card_le hsub (Finset.card_vadd_finset g _).ge

end Erdos361
