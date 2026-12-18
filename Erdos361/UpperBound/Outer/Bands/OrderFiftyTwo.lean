module

public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Outer.Bands.ProjectionCounts
import Erdos361.UpperBound.Outer.Bands.CandidateProjection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The exceptional order 52 above the order-26 projection -/

@[expose] public section

namespace Erdos361

open OpenMathAgents (sumFinset)
open scoped Pointwise

/-- Nine copies of four labels modulo 26 cover every residue if their reductions
to the two proper prime quotients have at least two and three labels. -/
theorem nineSum_full_mod26 (Q : Finset (ZMod 26)) (hQ : 4 ≤ Q.card)
    (h₂ : 2 ≤ (Q.image (ZMod.cast : ZMod 26 → ZMod 2)).card)
    (h₁₃ : 3 ≤ (Q.image (ZMod.cast : ZMod 26 → ZMod 13)).card) (z : ZMod 26) :
    z ∈ sumFinset (fun _ : Fin 9 => Q) := by
  classical
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d, hd, _, _, _, _, hr, _⟩ :=
    Shared.kneserZModQuotient 26 9 (fun _ => Q) (by decide) (fun _ => hne)
  by_contra hn
  have h := hr z hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hd' : d ∈ Nat.divisors 26 := Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have hds : (Nat.divisors 26) = {1, 2, 13, 26} := by decide +kernel
  rw [hds] at hd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
  rcases hd' with rfl | rfl | rfl | rfl
  · have := Finset.card_pos.mpr (hne.image (ZMod.cast : ZMod 26 → ZMod 1))
    omega
  · omega
  · omega
  · have he : Q.image (ZMod.cast : ZMod 26 → ZMod 26) = Q := by
      ext q
      simp
    rw [he] at h
    omega

private def reduce52 := (ZMod.castHom (by decide : 26 ∣ 52) (ZMod 26)).toAddMonoidHom

private theorem nested_cast_image {x m e : ℕ} (hem : e ∣ m) (hmx : m ∣ x)
    (D : Finset (ZMod x)) :
    (D.image (ZMod.cast : ZMod x → ZMod m)).image (ZMod.cast : ZMod m → ZMod e) =
      D.image (ZMod.cast : ZMod x → ZMod e) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun z _ => DFunLike.congr_fun (ZMod.castHom_comp hem hmx) z

private theorem fiber52_le_two (b : ZMod 26) :
    (Finset.univ.filter (fun z : ZMod 52 => reduce52 z = b)).card ≤ 2 := by
  classical
  let T := Finset.univ.filter (fun z : ZMod 52 => reduce52 z = b)
  have h := Shared.card_mul_card_le_card_image_mul reduce52
    (ZMod.castHom_surjective (by decide : 26 ∣ 52)) T
  have hsingle : T.image reduce52 ⊆ {b} := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hy).2
  have hc := Finset.card_le_card hsingle
  simp only [Finset.card_singleton] at hc
  simp only [ZMod.card] at h
  change T.card ≤ 2
  omega

/-- A six-label aperiodic support modulo 52 whose tenfold sum misses a target
cannot fill either-point fiber over 26, provided the two prime projections of
its image have ranks at least two and three. -/
theorem exists_missing_lift_mod52 (P : Finset (ZMod 52)) (hP : 6 ≤ P.card)
    (hap : Aperiodic P) {target : ZMod 52} (homit : target ∉ sumFinset (fun _ : Fin 10 => P))
    (h₂ : 2 ≤ ((P.image (ZMod.cast : ZMod 52 → ZMod 26)).image
      (ZMod.cast : ZMod 26 → ZMod 2)).card)
    (h₁₃ : 3 ≤ ((P.image (ZMod.cast : ZMod 52 → ZMod 26)).image
      (ZMod.cast : ZMod 26 → ZMod 13)).card) (b : ZMod 26) :
    ∃ z : ZMod 52, ZMod.cast z = b ∧ z ∉ P := by
  classical
  let Q := P.image reduce52
  by_cases hQ : 4 ≤ Q.card
  · have hh := nineSum_full_mod26 Q hQ h₂ h₁₃ (reduce52 target - b)
    change _ ∈ sumFinset (fun _ : Fin 9 => P.image reduce52) at hh
    rw [← OpenMathAgents.image_sumFinset reduce52] at hh
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hh
    refine ⟨target - v, ?_, fun h => homit ?_⟩
    · change reduce52 (target - v) = b
      rw [map_sub, he]
      abel
    · change target ∈ sumFinset (fun _ : Fin 9 => P) + P
      exact Finset.mem_add.mpr ⟨v, hv, target - v, h, by abel⟩
  · let T := Finset.univ.filter (fun z : ZMod 52 => reduce52 z ∈ Q)
    have hsub : P ⊆ T := fun z hz => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩
    have hsize := Finset.card_le_mul_card_image_of_maps_to
      (f := reduce52) (s := T) (t := Q) (fun _ hz => (Finset.mem_filter.mp hz).2) 2
      (fun r _ => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))).trans
        (fiber52_le_two r))
    have heq : P = T := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hperiod : (26 : ZMod 52) +ᵥ P = P := by
      apply Finset.eq_of_subset_of_card_le _ (by simp)
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_vadd_finset.mp hw
      rw [heq] at hv ⊢
      have hz : reduce52 (26 : ZMod 52) = 0 := by decide +kernel
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [vadd_eq_add, map_add, hz, zero_add] using (Finset.mem_filter.mp hv).2⟩
    exact False.elim ((by decide : (26 : ZMod 52) ≠ 0) (hap 26 hperiod))

private theorem two_parities_of_aperiodic_ten (P : Finset (ZMod 52)) (hP : 6 ≤ P.card)
    (hap : Aperiodic (sumFinset (fun _ : Fin 10 => P))) :
    2 ≤ (P.image (ZMod.cast : ZMod 52 → ZMod 2)).card := by
  classical
  let f := (ZMod.castHom (by decide : 2 ∣ 52) (ZMod 2)).toAddMonoidHom
  let W := sumFinset (fun _ : Fin 10 => P)
  have hcard := Shared.sum_card_le_of_aperiodic (by decide : 1 ≤ 10) (fun _ => P)
    (fun _ => Finset.card_pos.mp (by omega)) hap
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcard
  change 10 * P.card ≤ W.card + (10 - 1) at hcard
  by_contra! hsmall
  obtain ⟨c, hc⟩ := Finset.card_le_one_iff_subset_singleton.mp (show (P.image f).card ≤ 1 by
    change (P.image (ZMod.cast : ZMod 52 → ZMod 2)).card ≤ 1
    omega)
  have hsub : W.image f ⊆ {10 • c} := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v, hv, hvw⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hw
    rw [Finset.mem_singleton, ← hvw, map_sum]
    calc ∑ i, f (v i) = ∑ _i : Fin 10, c := Finset.sum_congr rfl fun i _ =>
          Finset.mem_singleton.mp (hc (Finset.mem_image_of_mem _ (hv i)))
      _ = _ := by simp
  have hf := Shared.card_mul_card_le_card_image_mul f
    (ZMod.castHom_surjective (by decide : 2 ∣ 52)) W
  have hs := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hs
  simp only [ZMod.card] at hf
  omega

open Classical in
/-- At the exceptional fine top of order 52, every sampled row at or below that
top has at most half the available sites in each class modulo 26. -/
theorem order52_top_half26 {S : AddSubmonoid ℕ} {n x Y : ℕ} {s : ℝ}
    (hs : 1 / 11 ≤ s) (hs' : s ≤ 1 / 10) (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hdiv : ∀ i, 0 < i → i ≤ 11 → i ∣ n)
    (h₅₂ : 52 ∣ x) (h₁₃ : ¬ 13 ∣ n) (hY : Y ≤ ⌊s*n⌋₊)
    (hex : n * lowCutoffCandidate s n + 6 < (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ)) :
    let P := projectedBandRow S x ⌊s*n⌋₊ 52
    6 ≤ P.card → Aperiodic (sumFinset (fun _ : Fin 10 => P)) →
      (n : ZMod 52) ∉ sumFinset (fun _ : Fin 10 => P) →
      ∀ b : ZMod 26, 52 * ((rowResidues S x Y).filter
        (fun z => (ZMod.cast z : ZMod 26) = b)).card ≤ x := by
  intro P hP hap homit b
  let : NeZero x := ⟨hx.ne'⟩
  have hp : Aperiodic P := Shared.Aperiodic.of_add (Y := sumFinset (fun _ : Fin 9 => P)) (by
    rw [add_comm]
    exact hap)
  have hQ : 3 ≤ (P.image (ZMod.cast : ZMod 52 → ZMod 13)).card := by
    change 3 ≤ (((rowResidues S x ⌊s*n⌋₊).image (ZMod.cast : ZMod x → ZMod 52)).image
      (ZMod.cast : ZMod 52 → ZMod 13)).card
    rw [nested_cast_image (by decide : 13 ∣ 52) h₅₂]
    by_contra! hsmall
    exact (not_lt.mpr (semigroupPrefixCard_le_of_twoProjectedClasses (k := 10) (by decide)
      (by norm_num at hs ⊢; exact hs) (by norm_num at hs' ⊢; exact hs') hn hxS hx hmin
      ((by decide : 13 ∣ 52).trans h₅₂) (by decide) h₁₃ hdiv (by omega))) hex
  obtain ⟨z, hzb, hz⟩ := exists_missing_lift_mod52 P hP hp homit (by
    rw [nested_cast_image (by decide : 2 ∣ 26) (by decide : 26 ∣ 52)]
    exact two_parities_of_aperiodic_ten P hP hap) (by
    rw [nested_cast_image (by decide : 13 ∣ 26) (by decide : 26 ∣ 52)]
    exact hQ) b
  let F := (rowResidues S x Y).filter fun u => (ZMod.cast u : ZMod 26) = b
  let C := F.image (ZMod.cast : ZMod x → ZMod 52)
  let T := Finset.univ.filter fun v : ZMod 52 => reduce52 v = b
  have hsub : C ⊆ T := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (DFunLike.congr_fun (ZMod.castHom_comp (by decide : 26 ∣ 52) h₅₂) u).trans
        (Finset.mem_filter.mp hu).2⟩
  have hzC : z ∉ C := by
    intro hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    exact hz (Finset.mem_image_of_mem _ (rowResidues_mono S x hY (Finset.mem_filter.mp hu).1))
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzb⟩, hzC⟩)
  have hsize := fiber52_le_two b
  change T.card ≤ 2 at hsize
  have hf := Shared.card_mul_card_le_card_image_mul
    (ZMod.castHom h₅₂ (ZMod 52)).toAddMonoidHom (ZMod.castHom_surjective h₅₂) F
  simp only [ZMod.card] at hf
  change F.card * 52 ≤ C.card * x at hf
  change 52 * F.card ≤ x
  rw [Nat.mul_comm]
  exact hf.trans ((Nat.mul_le_mul_right x (show C.card ≤ 1 by omega)).trans_eq (Nat.one_mul _))

end Erdos361
