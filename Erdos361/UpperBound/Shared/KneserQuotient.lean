module

public import Erdos361.UpperBound.Shared.Statements
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Kneser's theorem in the stabilizer quotient

For nonempty finite sets `A₁, …, A_h` in a finite abelian group, let `K` be the stabilizer of
their sum `Σ`. Any surjective homomorphism `ψ` with kernel `K` maps `Σ` onto an aperiodic set
whose preimage is `Σ`, and Kneser's theorem holds there with trivial stabilizer. The two
instances are the quotient map onto `G ⧸ K` and, in `ZMod m`, reduction of labels onto `ZMod e`
with `e` the index of `K`.

The half-word refinement counts the solutions of `2c = b`: a set `C` with `b ∉ C + C` is
disjoint from `b - C`, and both avoid those solutions. Kneser's theorem for two sets and the
Cauchy–Davenport theorem for `k` sets modulo a prime come from the vendored Kneser library and
from Mathlib. -/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset addStab subFin)

namespace Erdos361.Shared

/-- **Kneser's theorem.** -/
theorem kneser : Kneser := fun A B hA hB => OpenMathAgents.kneser_two A B hA hB

/-- **Cauchy–Davenport, `k` sets.** -/
theorem cauchyDavenportMulti : CauchyDavenportMulti := by
  intro p k hp A hk hA
  induction k with
  | zero => omega
  | succ k ih =>
    change min p (∑ i, (A i).card - k) ≤
      (sumFinset (fun i => A i.castSucc) + A (Fin.last k)).card
    rw [Fin.sum_univ_castSucc]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [sumFinset]
    have hprev := ih (fun i => A i.castSucc) hk0 (fun i => hA _)
    have hcd := ZMod.cauchy_davenport hp.out
      (OpenMathAgents.sumFinset_nonempty _ fun i => hA i.castSucc) (hA (Fin.last k))
    have hmono := Finset.card_le_card_add_right (s := sumFinset (fun i => A i.castSucc))
      (hA (Fin.last k))
    -- Every slot is nonempty, so the slots before the last hold at least `k` elements.
    have hge : k ≤ ∑ i : Fin k, (A i.castSucc).card := by
      calc k = ∑ _i : Fin k, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hA _)
    omega

section Aperiodic

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- A finite set is aperiodic exactly when its stabilizer is trivial. -/
theorem aperiodic_iff_addStab_eq_bot (X : Finset G) : Aperiodic X ↔ addStab X = ⊥ := by
  constructor
  · intro h
    ext g
    rw [AddSubgroup.mem_bot, OpenMathAgents.mem_addStab_iff]
    exact ⟨h g, fun hg => by rw [hg, zero_vadd]⟩
  · intro h g hg
    have hmem : g ∈ addStab X := (OpenMathAgents.mem_addStab_iff X g).mpr hg
    rwa [h, AddSubgroup.mem_bot] at hmem

/-- A period of a summand is a period of the sum, so a summand of an aperiodic sum is
aperiodic. -/
theorem Aperiodic.of_add {X Y : Finset G} (h : Aperiodic (X + Y)) : Aperiodic X := by
  intro g hg
  apply h g
  rw [← vadd_add_assoc, hg]

/-- Kneser's theorem for an aperiodic sum: `∑ |C i| ≤ |∑ C i| + (k - 1)`. -/
theorem sum_card_le_of_aperiodic [Fintype G] {k : ℕ} (hk : 1 ≤ k) (C : Fin k → Finset G)
    (hC : ∀ i, (C i).Nonempty) (hap : Aperiodic (sumFinset C)) :
    ∑ i, (C i).card ≤ (sumFinset C).card + (k - 1) := by
  have hkneser := OpenMathAgents.kneser_multi k hk C hC
  rw [(aperiodic_iff_addStab_eq_bot _).mp hap] at hkneser
  have hbot : subFin (⊥ : AddSubgroup G) = {0} := by
    ext x
    simp [OpenMathAgents.mem_subFin]
  simpa [hbot] using hkneser

/-- The initial segment of length `k` of a family of `h` sets. -/
abbrev initial {α : Type} {h k : ℕ} (hk : k ≤ h) (A : Fin h → α) : Fin k → α :=
  fun i => A (Fin.castLE hk i)

/-- The initial sum of length `k + 1` adds the next slot to the initial sum of length `k`. -/
theorem sumFinset_initial_succ {h k : ℕ} (hk : k + 1 ≤ h) (A : Fin h → Finset G) :
    sumFinset (initial hk A) =
      sumFinset (initial (Nat.le_of_succ_le hk) A) + A ⟨k, hk⟩ := by
  rfl

/-- Initial sums of an aperiodic sum are aperiodic. -/
theorem aperiodic_initial {h : ℕ} (A : Fin h → Finset G) (hap : Aperiodic (sumFinset A)) :
    ∀ (k : ℕ) (hk : k ≤ h), Aperiodic (sumFinset (initial hk A)) := by
  suffices ∀ d k (hk : k ≤ h), h - k = d → Aperiodic (sumFinset (initial hk A)) from
    fun k hk => this _ k hk rfl
  intro d
  induction d with
  | zero =>
    intro k hk hd
    obtain rfl : k = h := by omega
    exact hap
  | succ d ih =>
    intro k hk hd
    have hk1 : k + 1 ≤ h := by omega
    have hnext := ih (k + 1) hk1 (by omega)
    rw [sumFinset_initial_succ hk1] at hnext
    exact Aperiodic.of_add hnext

end Aperiodic

section Hom

variable {G G' : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup G'] [Fintype G'] [DecidableEq G']

/-- Every fiber of `ψ` inside a finite set has at most `|ker ψ|` points, so
`|A| |G'| ≤ |ψ(A)| |G|` for a surjective `ψ`. -/
theorem card_mul_card_le_card_image_mul (ψ : G →+ G') (hψ : Function.Surjective ψ)
    (A : Finset G) : A.card * Fintype.card G' ≤ (A.image ψ).card * Fintype.card G := by
  have hfiber : ∀ b ∈ A.image ψ, (A.filter fun x => ψ x = b).card ≤ Nat.card ψ.ker := by
    intro b hb
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
    calc (A.filter fun x => ψ x = ψ a).card ≤ (a +ᵥ subFin ψ.ker).card := by
          apply Finset.card_le_card
          intro x hx
          have hxa : ψ x = ψ a := (Finset.mem_filter.mp hx).2
          refine Finset.mem_vadd_finset.mpr ⟨x - a, ?_, by simp⟩
          rw [OpenMathAgents.mem_subFin, AddMonoidHom.mem_ker, map_sub, hxa, sub_self]
      _ = Nat.card ψ.ker := by
          rw [Finset.card_vadd_finset]
          simp [subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hle := Finset.card_le_mul_card_image A _ hfiber
  have hindex : Nat.card ψ.ker * Fintype.card G' = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← ψ.ker.card_mul_index,
      AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective ψ hψ,
      AddSubgroup.card_top]
  calc A.card * Fintype.card G' ≤ Nat.card ψ.ker * (A.image ψ).card * Fintype.card G' :=
        Nat.mul_le_mul_right _ hle
    _ = (A.image ψ).card * Fintype.card G := by rw [← hindex]; ring

/-- **Corollary, for any surjective homomorphism whose kernel is the stabilizer of the sum.** -/
theorem kneser_of_ker_eq (ψ : G →+ G') (hψ : Function.Surjective ψ) {h : ℕ} (hh : 1 ≤ h)
    (A : Fin h → Finset G) (hA : ∀ i, (A i).Nonempty)
    (hker : ψ.ker = addStab (sumFinset A)) :
    (∀ g, g ∈ sumFinset A ↔ ψ g ∈ sumFinset (fun i => (A i).image ψ)) ∧
    Aperiodic (sumFinset (fun i => (A i).image ψ)) ∧
    (∀ (k : ℕ) (hk : k ≤ h), 1 ≤ k →
      Aperiodic (sumFinset (fun i : Fin k => (A (Fin.castLE hk i)).image ψ)) ∧
      ∑ i : Fin k, ((A (Fin.castLE hk i)).image ψ).card ≤
        (sumFinset (fun i : Fin k => (A (Fin.castLE hk i)).image ψ)).card + (k - 1)) ∧
    (∀ g, g ∉ sumFinset A →
      ψ g ∉ sumFinset (fun i => (A i).image ψ) ∧
      ∑ i, ((A i).image ψ).card + 2 ≤ Fintype.card G' + h) ∧
    ∀ i, (A i).card * Fintype.card G' ≤ ((A i).image ψ).card * Fintype.card G := by
  set W := sumFinset (fun i => (A i).image ψ)
  have himage : (sumFinset A).image ψ = W := OpenMathAgents.image_sumFinset ψ A
  -- The sum is a union of cosets of the kernel.
  have hpre : ∀ g, g ∈ sumFinset A ↔ ψ g ∈ W := by
    intro g
    constructor
    · intro hg
      rw [← himage]
      exact Finset.mem_image_of_mem ψ hg
    · intro hg
      rw [← himage] at hg
      obtain ⟨s, hs, hψs⟩ := Finset.mem_image.mp hg
      have hK : g - s ∈ addStab (sumFinset A) := by
        rw [← hker, AddMonoidHom.mem_ker, map_sub, hψs, sub_self]
      have hstab : (g - s) +ᵥ sumFinset A = sumFinset A := hK
      rw [← hstab]
      exact Finset.mem_vadd_finset.mpr ⟨s, hs, by simp⟩
  -- A period of the image lifts to a period of the sum, which lies in the kernel.
  have hap : Aperiodic W := by
    intro g' hg'
    obtain ⟨g, rfl⟩ := hψ g'
    have hsub : g +ᵥ sumFinset A ⊆ sumFinset A := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_vadd_finset.mp hx
      rw [hpre, vadd_eq_add, map_add, ← hg']
      exact Finset.mem_vadd_finset.mpr ⟨ψ s, (hpre s).mp hs, rfl⟩
    have heq : g +ᵥ sumFinset A = sumFinset A :=
      Finset.eq_of_subset_of_card_le hsub (Finset.card_vadd_finset _ _).ge
    have hK : g ∈ ψ.ker := by
      rw [hker]
      exact heq
    exact AddMonoidHom.mem_ker.mp hK
  have hpartial : ∀ (k : ℕ) (hk : k ≤ h), 1 ≤ k →
      Aperiodic (sumFinset (fun i : Fin k => (A (Fin.castLE hk i)).image ψ)) ∧
      ∑ i : Fin k, ((A (Fin.castLE hk i)).image ψ).card ≤
        (sumFinset (fun i : Fin k => (A (Fin.castLE hk i)).image ψ)).card + (k - 1) := by
    intro k hk hk1
    have hapk := aperiodic_initial (fun i => (A i).image ψ) hap k hk
    exact ⟨hapk, sum_card_le_of_aperiodic hk1 _ (fun i => (hA _).image ψ) hapk⟩
  refine ⟨hpre, hap, hpartial, ?_, fun i => card_mul_card_le_card_image_mul ψ hψ (A i)⟩
  intro g hg
  have hmiss : ψ g ∉ W := fun h' => hg ((hpre g).mpr h')
  refine ⟨hmiss, ?_⟩
  have hfull : ∑ i, ((A i).image ψ).card ≤ W.card + (h - 1) :=
    sum_card_le_of_aperiodic hh _ (fun i => (hA i).image ψ) hap
  have hlt : W.card < Fintype.card G' := Finset.card_lt_univ_of_notMem hmiss
  omega

end Hom

open Classical in
/-- **Corollary in the stabilizer quotient.** -/
theorem kneserQuotient : KneserQuotient := by
  intro G _ _ _ h A hh hA
  set K := addStab (sumFinset A)
  have hψ : Function.Surjective (QuotientAddGroup.mk' K) := QuotientAddGroup.mk'_surjective K
  have hmain := kneser_of_ker_eq (QuotientAddGroup.mk' K) hψ hh A hA (QuotientAddGroup.ker_mk' K)
  have hcard : Fintype.card (G ⧸ K) = K.index := by
    rw [AddSubgroup.index, Nat.card_eq_fintype_card]
  obtain ⟨hpre, hap, hpartial, hmiss, hsize⟩ := hmain
  refine ⟨hpre, (aperiodic_iff_addStab_eq_bot _).mp hap, ?_, ?_, ?_⟩
  · intro k hk hk1
    obtain ⟨hapk, hbound⟩ := hpartial k hk hk1
    exact ⟨(aperiodic_iff_addStab_eq_bot _).mp hapk, hbound⟩
  · intro g hg
    obtain ⟨hg', hbound⟩ := hmiss g hg
    exact ⟨hg', by rw [← hcard]; convert hbound⟩
  · intro i
    rw [← hcard]
    convert hsize i

/-- In `ZMod m`, the kernel of reduction modulo the index `e` of a subgroup is that subgroup. -/
theorem ker_castHom_index {m : ℕ} [NeZero m] (K : AddSubgroup (ZMod m))
    (he : K.index ∣ m) :
    (ZMod.castHom he (ZMod K.index)).toAddMonoidHom.ker = K := by
  have hcard : Nat.card K * K.index = m := by rw [AddSubgroup.card_mul_index, Nat.card_zmod]
  have hcpos : 0 < Nat.card K := Nat.card_pos
  ext z
  rw [AddMonoidHom.mem_ker]
  change (z.cast : ZMod K.index) = 0 ↔ z ∈ K
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨q, hq⟩
    have hmem := K.nsmul_mem (K.nsmul_index_mem (1 : ZMod m)) q
    rw [← ZMod.natCast_zmod_val z, hq]
    simpa [nsmul_eq_mul, Nat.cast_mul, mul_comm] using hmem
  · intro hz
    -- `|K| z = 0`, so `m = |K| e` divides `|K| z`.
    have h0 : Nat.card K • z = 0 :=
      congrArg Subtype.val (card_nsmul_eq_zero' (G := K) (x := ⟨z, hz⟩))
    have hzero : ((Nat.card K * z.val : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, h0]
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ m).mp hzero
    refine (Nat.mul_dvd_mul_iff_left hcpos).mp ⟨c, ?_⟩
    rw [hcard]
    exact hc

/-- **Corollary in cyclic groups.** -/
theorem kneserZModQuotient : KneserZModQuotient := by
  intro m h _ A hh hA
  set K := addStab (sumFinset A)
  have he : K.index ∣ m := by simpa using K.index_dvd_card
  have hepos : 0 < K.index := Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  have : NeZero K.index := ⟨K.index_ne_zero_of_finite⟩
  set ψ := (ZMod.castHom he (ZMod K.index)).toAddMonoidHom
  have hψ : Function.Surjective ψ := ZMod.castHom_surjective he
  have hψcast : (ψ : ZMod m → ZMod K.index) = ZMod.cast := by
    funext x
    simp [ψ, ZMod.castHom_apply]
  have hmain := kneser_of_ker_eq ψ hψ hh A hA (ker_castHom_index K he)
  rw [hψcast] at hmain
  obtain ⟨hpre, hap, hpartial, hmiss, hsize⟩ := hmain
  refine ⟨K.index, he, hepos, hpre, hap, hpartial, ?_, ?_⟩
  · intro x hx
    have hbound := (hmiss x hx).2
    simp only [ZMod.card] at hbound
    exact hbound
  · intro i
    have hbound := hsize i
    simp only [ZMod.card] at hbound
    exact hbound

/-- **Half-word refinement.** If `b ∉ C + C`, then `C`, `b - C` and the solutions of `2c = b`
are pairwise disjoint. -/
theorem halfWord : HalfWord := by
  intro G _ _ _ C b hb
  classical
  set F := Finset.univ.filter (fun c : G => c + c = b)
  set R := C.image (fun c => b - c)
  have hR : R.card = C.card := Finset.card_image_of_injective _ (sub_right_injective)
  have hCR : Disjoint C R := by
    rw [Finset.disjoint_left]
    intro c hc hcR
    obtain ⟨c', hc', hcc'⟩ := Finset.mem_image.mp hcR
    exact hb (Finset.mem_add.mpr ⟨c, hc, c', hc', by rw [← hcc']; abel⟩)
  have hCF : Disjoint C F := by
    rw [Finset.disjoint_left]
    intro c hc hcF
    exact hb (Finset.mem_add.mpr ⟨c, hc, c, hc, (Finset.mem_filter.mp hcF).2⟩)
  have hRF : Disjoint R F := by
    rw [Finset.disjoint_left]
    intro c hcR hcF
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hcR
    have h2 := (Finset.mem_filter.mp hcF).2
    have hcc : b - c' = c' := by
      have : (b - c') + (b - c') + c' + c' = b + b := by abel
      rw [h2] at this
      have : c' + c' = b := by
        have h3 : b + c' + c' = b + b := this
        calc c' + c' = b + c' + c' - b := by abel
          _ = b := by rw [h3]; abel
      rw [← this]
      abel
    exact hb (Finset.mem_add.mpr ⟨c', hc', c', hc', by rw [← h2, hcc]⟩)
  have hunion := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hCF, hRF⟩)
  rw [Finset.card_union_of_disjoint hCR] at hunion
  have hle := Finset.card_le_univ (C ∪ R ∪ F)
  omega

/-- **Half-word bound in `ZMod e`.** -/
theorem halfWordZMod : HalfWordZMod := by
  intro e n _ C hC
  have hbase := halfWord C (n : ZMod e) hC
  rw [ZMod.card] at hbase
  constructor
  · intro hodd
    obtain ⟨k, hk⟩ := hodd
    have hfix : (Finset.univ.filter (fun c : ZMod e => c + c = n)).Nonempty := by
      refine ⟨((n * (k + 1) : ℕ) : ZMod e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [← Nat.cast_add, show n * (k + 1) + n * (k + 1) = n + n * e by rw [hk]; ring,
        Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    have := Finset.card_pos.mpr hfix
    omega
  · rintro ⟨k, hk⟩ ⟨m, hm⟩
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact absurd (by omega : e = 0) (NeZero.ne e)
      · exact h0
    have hmem (c : ZMod e) (hc : c + c = n) :
        c ∈ Finset.univ.filter (fun c : ZMod e => c + c = n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have h1 : ((m : ℕ) : ZMod e) + (m : ZMod e) = n := by
      rw [← Nat.cast_add, ← hm]
    have h2 : ((m : ZMod e) + (k : ZMod e)) + ((m : ZMod e) + (k : ZMod e)) = n := by
      rw [show ((m : ZMod e) + k) + ((m : ZMod e) + k) = (m + m : ℕ) + (k + k : ℕ) by
        push_cast; ring, ← hk, ← hm, ZMod.natCast_self, add_zero]
    have hne : (m : ZMod e) ≠ (m : ZMod e) + (k : ZMod e) := by
      intro heq
      have hk0' : (k : ZMod e) = 0 := by
        have := congrArg (· - (m : ZMod e)) heq
        simpa using this.symm
      rw [ZMod.natCast_eq_zero_iff] at hk0'
      have := Nat.le_of_dvd hk0 hk0'
      omega
    have hcard : 1 < (Finset.univ.filter (fun c : ZMod e => c + c = n)).card :=
      Finset.one_lt_card.mpr ⟨_, hmem _ h1, _, hmem _ h2, hne⟩
    omega

end Erdos361.Shared
