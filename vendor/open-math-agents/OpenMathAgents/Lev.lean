/-
Excerpt of `proofs/Erdos360.erdos_360.R1.H4.R1.H3.lean` from Left to Solve's
open-math-agents at 08673a086d873c7356819d670227d6bc3c7516d8, credited there to
the GitHub account green-notes.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under the Apache 2.0 license as described in ../LICENSE and ../NOTICE.

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import OpenMathAgents.LevGrowth
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Long intervals in sumsets of different sets -/

@[expose] public section

namespace OpenMathAgents

section Lev2010

open Finset Classical
open scoped Pointwise

/-- Permuting the summands does not change the sumset. -/
lemma sumFinset_perm {k : ℕ} (A : Fin k → Finset ℕ) (σ : Equiv.Perm (Fin k)) :
    sumFinset (fun i ↦ A (σ i)) = sumFinset A := by
  ext x
  rw [mem_sumFinset_iff, mem_sumFinset_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun j ↦ f (σ.symm j), fun j ↦ ?_, ?_⟩
    · simpa using hf (σ.symm j)
    · rw [← Equiv.sum_comp σ.symm f]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun i ↦ g (σ i), fun i ↦ hg (σ i), Equiv.sum_comp σ g⟩

private lemma exists_perm_monotone : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ σ : Equiv.Perm (Fin k), Monotone (fun i ↦ f (σ i))
  | 0, f => ⟨Equiv.refl _, fun a ↦ Fin.elim0 a⟩
  | k + 1, f => by
      obtain ⟨m, _, hm_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1))) f Finset.univ_nonempty
      let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap m (Fin.last k)
      have hτ_last : ∀ i : Fin (k + 1), f (τ i) ≤ f (τ (Fin.last k)) := by
        intro i
        rw [Equiv.swap_apply_right]
        exact hm_max (τ i) (mem_univ _)
      let f' : Fin k → ℕ := fun i ↦ f (τ i.castSucc)
      obtain ⟨σ', hσ'⟩ := exists_perm_monotone k f'
      let σ0 : Equiv.Perm (Fin (k + 1)) :=
        { toFun := Fin.lastCases (Fin.last k) (fun i ↦ (σ' i).castSucc)
          invFun := Fin.lastCases (Fin.last k) (fun i ↦ (σ'.symm i).castSucc)
          left_inv := fun i ↦ by
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp
          right_inv := fun i ↦ by
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp }
      refine ⟨τ * σ0, fun a b hab ↦ ?_⟩
      dsimp only [Equiv.Perm.coe_mul, Function.comp_apply]
      rcases eq_or_lt_of_le (Fin.le_last b) with rfl | hb_lt
      · have hσ0_last : σ0 (Fin.last k) = Fin.last k := by
          dsimp only [σ0, Equiv.coe_fn_mk]
          exact Fin.lastCases_last
        rw [hσ0_last]
        exact hτ_last _
      · let jb : Fin k := ⟨b.val, hb_lt⟩
        let ja : Fin k := ⟨a.val, lt_of_le_of_lt hab hb_lt⟩
        have ha_eq : a = ja.castSucc := Fin.ext rfl
        have hb_eq : b = jb.castSucc := Fin.ext rfl
        have hjab : ja ≤ jb := hab
        rw [ha_eq, hb_eq]
        simp only [σ0, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
        exact hσ' hjab

/-- Some permutation sorts `f` into non-increasing order. With `sumFinset_perm`, it orders the
summands as `lev_thm4` requires. -/
lemma exists_perm_antitone (k : ℕ) (f : Fin k → ℕ) :
    ∃ σ : Equiv.Perm (Fin k), Antitone (fun i ↦ f (σ i)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_monotone k f
  let rev : Equiv.Perm (Fin k) :=
    { toFun := Fin.rev
      invFun := Fin.rev
      left_inv := Fin.rev_rev
      right_inv := Fin.rev_rev }
  refine ⟨σ * rev, fun a b hab ↦ ?_⟩
  exact hσ (Fin.rev_le_rev.mpr hab)

/-- The largest element of a sumset of nonempty sets of naturals is the sum of their largest
elements. -/
lemma sumFinset_max {k : ℕ} (A : Fin k → Finset ℕ) (hA : ∀ i, (A i).Nonempty) :
    (sumFinset A).max' (sumFinset_nonempty A hA) = ∑ i : Fin k, (A i).max' (hA i) := by
  induction k with
  | zero =>
    have heq : sumFinset A = {0} := rfl
    simp [heq]
  | succ k ih =>
    let Aprev : Fin k → Finset ℕ := fun i ↦ A i.castSucc
    have hprev : ∀ i, (Aprev i).Nonempty := fun i ↦ hA i.castSucc
    have ih' := ih Aprev hprev
    have hS : sumFinset A = sumFinset Aprev + A (Fin.last k) := rfl
    let m1 := (sumFinset Aprev).max' (sumFinset_nonempty Aprev hprev)
    let m2 := (A (Fin.last k)).max' (hA (Fin.last k))
    have hm_mem : m1 + m2 ∈ sumFinset A := by
      rw [hS]
      exact mem_add.mpr ⟨m1, max'_mem _ _, m2, max'_mem _ _, rfl⟩
    have hm_le : ∀ x ∈ sumFinset A, x ≤ m1 + m2 := by
      intro x hx
      rw [hS] at hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
      exact Nat.add_le_add (le_max' _ _ hu) (le_max' _ _ hv)
    have hmax : (sumFinset A).max' (sumFinset_nonempty A hA) = m1 + m2 :=
      le_antisymm (max'_le _ _ _ hm_le) (le_max' _ _ hm_mem)
    rw [hmax, Fin.sum_univ_castSucc]
    dsimp [m1, m2] at ih' ⊢
    rw [ih']

/-- **Lev's Lemma 1** (arXiv:0806.4580). If `S₁ ⊆ [0, L₁]`, `S₂ ⊆ [0, L₂]` and
`max L₁ L₂ + 2 ≤ |S₁| + |S₂|`, then `[L₁ + L₂ + 2 - |S₁| - |S₂|, |S₁| + |S₂| - 2] ⊆ S₁ + S₂`. -/
lemma lev_lemma1 {L₁ L₂ : ℕ} {S₁ S₂ : Finset ℕ}
    (hS1 : S₁ ⊆ Finset.Icc 0 L₁) (hS2 : S₂ ⊆ Finset.Icc 0 L₂)
    (hmax : max L₁ L₂ + 2 ≤ S₁.card + S₂.card) :
    ∀ g ∈ Finset.Icc (L₁ + L₂ + 2 - (S₁.card + S₂.card)) (S₁.card + S₂.card - 2),
      g ∈ S₁ + S₂ := by
  intro g hg
  rw [mem_Icc] at hg
  have hS1_le : S₁.card ≤ L₁ + 1 := by simpa [Nat.card_Icc] using card_le_card hS1
  have hS2_le : S₂.card ≤ L₂ + 1 := by simpa [Nat.card_Icc] using card_le_card hS2
  let I := Finset.Icc (g - L₂) (min g L₁)
  have hI_card : I.card = min g L₁ + 1 - (g - L₂) := by
    rw [Nat.card_Icc]
  let B1 := I.filter (· ∉ S₁)
  let B2 := I.filter (fun a ↦ g - a ∉ S₂)
  have hB1_sub : B1 ⊆ Finset.Icc 0 L₁ \ S₁ := by
    intro a ha
    rw [mem_filter, mem_Icc] at ha
    rw [mem_sdiff, mem_Icc]
    exact ⟨⟨Nat.zero_le a, le_trans ha.1.2 (min_le_right g L₁)⟩, ha.2⟩
  have hB1_le : B1.card ≤ L₁ + 1 - S₁.card := by
    have hle := card_le_card hB1_sub
    rwa [card_sdiff_of_subset hS1, Nat.card_Icc] at hle
  have hB2_im : B2.image (fun a ↦ g - a) ⊆ Finset.Icc 0 L₂ \ S₂ := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rw [mem_filter, mem_Icc] at ha
    rw [mem_sdiff, mem_Icc]
    refine ⟨⟨Nat.zero_le _, ?_⟩, ha.2⟩
    omega
  have hB2_inj : Set.InjOn (fun a ↦ g - a) B2 := by
    intro a₁ ha₁ a₂ ha₂ h12
    rw [mem_coe, mem_filter, mem_Icc] at ha₁ ha₂
    dsimp only at h12
    have ha1_le : a₁ ≤ g := le_trans ha₁.1.2 (min_le_left g L₁)
    have ha2_le : a₂ ≤ g := le_trans ha₂.1.2 (min_le_left g L₁)
    omega
  have hB2_le : B2.card ≤ L₂ + 1 - S₂.card := by
    rw [← card_image_of_injOn hB2_inj]
    have hle := card_le_card hB2_im
    rwa [card_sdiff_of_subset hS2, Nat.card_Icc] at hle
  have hlt : (B1 ∪ B2).card < I.card := by
    have h1 := card_union_le B1 B2
    omega
  have hsub : B1 ∪ B2 ⊆ I := union_subset (filter_subset _ _) (filter_subset _ _)
  have hpos : 0 < (I \ (B1 ∪ B2)).card := by
    rw [card_sdiff_of_subset hsub]
    omega
  obtain ⟨a, ha⟩ := card_pos.mp hpos
  rw [mem_sdiff, mem_union, not_or, mem_filter, mem_filter, mem_Icc] at ha
  have ha1 : a ∈ S₁ := by
    by_contra h
    exact ha.2.1 ⟨ha.1, h⟩
  have ha2 : g - a ∈ S₂ := by
    by_contra h
    exact ha.2.2 ⟨ha.1, h⟩
  have ha_le : a ≤ g := le_trans ha.1.2 (min_le_left g L₁)
  exact mem_add.mpr ⟨a, ha1, g - a, ha2, Nat.add_sub_of_le ha_le⟩

private noncomputable def rbTerm (D x j : ℕ) : ℤ :=
  2 * min (x : ℤ) (((j : ℤ) + 1) * (D : ℤ)) - (x : ℤ)

private lemma sum_fin_succ_int (m : ℕ) :
    (∑ j : Fin m, ((j.val : ℤ) + 1)) * 2 = (m : ℤ) * ((m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast
    rw [add_mul, ih]
    ring

private lemma red_blue_ineq : ∀ n : ℕ, 1 ≤ n →
    (∀ (D X : ℕ) (x : Fin n → ℕ), Monotone x → 1 ≤ D → (∀ j, D ≤ x j) → (∀ j, x j ≤ X) →
      X ≤ n * D → (n : ℤ) * D ≤ ∑ j : Fin n, rbTerm D (x j) j.val) ∧
    (∀ (D X : ℕ) (x : Fin n → ℕ), Monotone x → 1 ≤ D → (∀ j, D ≤ x j) → (∀ j, x j ≤ X) →
      X ≤ (n + 1) * D → ((n : ℤ) + 1) * D - X ≤ ∑ j : Fin n, rbTerm D (x j) j.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | k
    · omega
    rcases k with _ | k'
    · constructor
      · intro D X x _ hD hlow hupp hX
        have hx0 : x 0 = D := le_antisymm (le_trans (hupp 0) (by simpa using hX)) (hlow 0)
        simp [rbTerm, hx0]
        linarith
      · intro D X x _ hD hlow hupp hX
        have hlow0 : (D : ℤ) ≤ x 0 := Nat.cast_le.mpr (hlow 0)
        have hupp0 : (x 0 : ℤ) ≤ X := Nat.cast_le.mpr (hupp 0)
        rw [show ∑ j : Fin (0 + 1), rbTerm D (x j) j.val = rbTerm D (x 0) 0 from Fin.sum_univ_one _]
        dsimp only [rbTerm]
        have h0d : (((0 : ℕ) : ℤ) + 1) * ↑D = ↑D := by ring
        rw [h0d, min_eq_right hlow0]
        push_cast
        linarith
    · let k := k' + 1
      have hk : 1 ≤ k := by omega
      have ih_k := ih k (by omega) hk
      have hP_succ : ∀ (D X : ℕ) (x : Fin (k + 1) → ℕ), Monotone x → 1 ≤ D →
          (∀ j, D ≤ x j) → (∀ j, x j ≤ X) → X ≤ (k + 1) * D →
          ((k + 1 : ℕ) : ℤ) * D ≤ ∑ j : Fin (k + 1), rbTerm D (x j) j.val := by
        intro D X x hmono hD hlow hupp hX
        rw [Fin.sum_univ_castSucc]
        let x' : Fin k → ℕ := fun i ↦ x i.castSucc
        have hmono' : Monotone x' := fun _ _ hab ↦ hmono hab
        have hlow' : ∀ i, D ≤ x' i := fun i ↦ hlow i.castSucc
        have hlast_le : x (Fin.last k) ≤ (k + 1) * D := le_trans (hupp (Fin.last k)) hX
        have hlast_min : min (x (Fin.last k) : ℤ) (((k : ℤ) + 1) * D) = x (Fin.last k) := by
          apply min_eq_left
          exact_mod_cast hlast_le
        have hterm : rbTerm D (x (Fin.last k)) (Fin.last k).val = (x (Fin.last k) : ℤ) := by
          simp only [rbTerm, Fin.val_last]
          rw [hlast_min]
          ring
        rw [hterm]
        by_cases hle_k : x (Fin.last k) ≤ k * D
        · have hupp' : ∀ i : Fin k, x' i ≤ k * D := fun i ↦
            le_trans (hmono (Fin.le_last i.castSucc)) hle_k
          have hpre := ih_k.1 D (k * D) x' hmono' hD hlow' hupp' le_rfl
          have hlow_last : (D : ℤ) ≤ x (Fin.last k) := Nat.cast_le.mpr (hlow (Fin.last k))
          change ((k : ℤ) + 1) * ↑D ≤ (∑ i : Fin k, rbTerm D (x' i) i.val) + ↑(x (Fin.last k))
          linarith
        · have hupp' : ∀ i : Fin k, x' i ≤ x (Fin.last k) := fun i ↦ hmono (Fin.le_last i.castSucc)
          have hpre := ih_k.2 D (x (Fin.last k)) x' hmono' hD hlow' hupp' hlast_le
          change ((k : ℤ) + 1) * ↑D ≤ (∑ i : Fin k, rbTerm D (x' i) i.val) + ↑(x (Fin.last k))
          linarith
      refine ⟨hP_succ, fun D X x hmono hD hlow hupp hX ↦ ?_⟩
      have hgoal_rw : (((k' + 1 + 1 : ℕ) : ℤ) + 1) * ↑D - ↑X = ((k : ℤ) + 2) * ↑D - ↑X := by
        dsimp [k]; ring
      rw [hgoal_rw]
      let blue := (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ x j ≤ (j.val + 1) * D)
      by_cases hblue : blue.Nonempty
      · let s := blue.max' hblue
        have hs_mem : s ∈ blue := max'_mem blue hblue
        have hs_le : x s ≤ (s.val + 1) * D := (mem_filter.mp hs_mem).2
        by_cases hs_last : s = Fin.last k
        · rw [hs_last] at hs_le
          have hle_all : ∀ j : Fin (k + 1), x j ≤ (k + 1) * D := fun j ↦
            le_trans (hmono (Fin.le_last j)) (by simpa using hs_le)
          have hP := hP_succ D ((k + 1) * D) x hmono hD hlow hle_all le_rfl
          have hDX : (D : ℤ) ≤ X := Nat.cast_le.mpr (le_trans (hlow 0) (hupp 0))
          have hP' : ((k : ℤ) + 1) * ↑D ≤ ∑ j, rbTerm D (x j) ↑j := by
            push_cast at hP; exact hP
          linarith
        · have hs_lt : s.val < k := lt_of_le_of_ne (Fin.is_le s) (fun heq ↦ hs_last (Fin.ext heq))
          let s1 := s.val + 1
          have hs1_pos : 1 ≤ s1 := by omega
          have hs1_le : s1 ≤ k := by omega
          have hsplit : ∑ j : Fin (k + 1), rbTerm D (x j) j.val =
              (∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ j.val < s1),
                rbTerm D (x j) j.val) +
              (∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ ¬ j.val < s1),
                rbTerm D (x j) j.val) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          rw [hsplit]
          let x_pre : Fin s1 → ℕ := fun i ↦ x ⟨i.val, by omega⟩
          have hpre_eq : ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ j.val < s1),
              rbTerm D (x j) j.val = ∑ i : Fin s1, rbTerm D (x_pre i) i.val := by
            refine (Finset.sum_bij (fun (i : Fin s1) _ ↦ (⟨i.val, by omega⟩ : Fin (k + 1)))
              ?_ ?_ ?_ ?_).symm
            · intro i _; rw [mem_filter]; exact ⟨mem_univ _, i.isLt⟩
            · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
            · intro j hj
              rw [mem_filter] at hj
              exact ⟨⟨j.val, hj.2⟩, mem_univ _, Fin.ext rfl⟩
            · intro i _; rfl
          have hpre_bound : (s1 : ℤ) * D ≤ ∑ i : Fin s1, rbTerm D (x_pre i) i.val := by
            refine (ih s1 (by omega) hs1_pos).1 D (s1 * D) x_pre
              (fun _ _ hab ↦ hmono hab) hD (fun i ↦ hlow _) ?_ le_rfl
            intro i
            have hi_le : (⟨i.val, by omega⟩ : Fin (k + 1)) ≤ s := by
              change i.val ≤ s.val; omega
            exact le_trans (hmono hi_le) hs_le
          let rest := (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ ¬ j.val < s1)
          have hrest_lb : ∀ j ∈ rest, 2 * ((j.val : ℤ) + 1) * D - X ≤ rbTerm D (x j) j.val := by
            intro j hj
            rw [mem_filter] at hj
            have hjs : s < j := by change s.val < j.val; omega
            have hj_nmem : j ∉ blue := fun hmem ↦ (not_le_of_gt hjs) (le_max' blue j hmem)
            rw [mem_filter] at hj_nmem
            have hgt : (j.val + 1) * D < x j := by
              by_contra hle
              exact hj_nmem ⟨mem_univ _, not_lt.mp hle⟩
            have hmin : min (x j : ℤ) (((j.val : ℤ) + 1) * D) = ((j.val : ℤ) + 1) * D := by
              apply min_eq_right
              exact_mod_cast hgt.le
            have hx_le : (x j : ℤ) ≤ X := Nat.cast_le.mpr (hupp j)
            simp only [rbTerm]
            rw [hmin]
            linarith
          have hrest_sum : ∑ j ∈ rest, (2 * ((j.val : ℤ) + 1) * D - X) ≤
              ∑ j ∈ rest, rbTerm D (x j) j.val := Finset.sum_le_sum hrest_lb
          have hrest_card : rest.card = k + 1 - s1 := by
            have h1 : ((Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ j.val < s1)).card +
                rest.card = (Finset.univ : Finset (Fin (k + 1))).card :=
              Finset.card_filter_add_card_filter_not (fun j : Fin (k + 1) ↦ j.val < s1)
            have hpre_c :
                ((Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ j.val < s1)).card = s1 := by
              calc ((Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ j.val < s1)).card
                  = (Finset.univ : Finset (Fin s1)).card := by
                    refine (Finset.card_bij (fun (i : Fin s1) _ ↦ (⟨i.val, by omega⟩ : Fin (k + 1)))
                      ?_ ?_ ?_).symm
                    · intro i _; rw [mem_filter]; exact ⟨mem_univ _, i.isLt⟩
                    · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
                    · intro j hj; rw [mem_filter] at hj
                      exact ⟨⟨j.val, hj.2⟩, mem_univ _, Fin.ext rfl⟩
                _ = s1 := by simp
            change ((Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ j.val < s1)).card +
              rest.card = (Finset.univ : Finset (Fin (k + 1))).card at h1
            rw [hpre_c, Finset.card_univ, Fintype.card_fin] at h1
            omega
          have hsum_j : ∑ j ∈ rest, ((j.val : ℤ) + 1) * 2 =
              ((k : ℤ) + 1) * ((k : ℤ) + 2) - (s1 : ℤ) * ((s1 : ℤ) + 1) := by
            have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (k + 1)))
              (fun j ↦ j.val < s1) (fun j ↦ ((j.val : ℤ) + 1) * 2)
            have htot_rhs : ∑ j : Fin (k + 1), ((j.val : ℤ) + 1) * 2 =
                ((k : ℤ) + 1) * ((k : ℤ) + 2) := by
              rw [← Finset.sum_mul, sum_fin_succ_int (k + 1)]
              push_cast
              ring
            have hpre_j : ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ j.val < s1),
                ((j.val : ℤ) + 1) * 2 = (s1 : ℤ) * ((s1 : ℤ) + 1) := by
              have hbij : ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun j ↦ j.val < s1),
                  ((j.val : ℤ) + 1) * 2 = ∑ i : Fin s1, ((i.val : ℤ) + 1) * 2 := by
                refine (Finset.sum_bij (fun (i : Fin s1) _ ↦ (⟨i.val, by omega⟩ : Fin (k + 1)))
                  ?_ ?_ ?_ ?_).symm
                · intro i _; rw [mem_filter]; exact ⟨mem_univ _, i.isLt⟩
                · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
                · intro j hj; rw [mem_filter] at hj; exact ⟨⟨j.val, hj.2⟩, mem_univ _, Fin.ext rfl⟩
                · intro i _; rfl
              rw [hbij, ← Finset.sum_mul, sum_fin_succ_int s1]
            change _ + ∑ j ∈ rest, ((j.val : ℤ) + 1) * 2 = _ at htot
            rw [hpre_j, htot_rhs] at htot
            linarith
          have hrest_eval : ∑ j ∈ rest, (2 * ((j.val : ℤ) + 1) * D - X) =
              (((k : ℤ) + 1) * ((k : ℤ) + 2) - (s1 : ℤ) * ((s1 : ℤ) + 1)) * D -
                ((k + 1 - s1 : ℕ) : ℤ) * X := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hrest_card]
            have hmul : ∑ j ∈ rest, 2 * ((j.val : ℤ) + 1) * D =
                (∑ j ∈ rest, ((j.val : ℤ) + 1) * 2) * D := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            rw [hmul, hsum_j]
          have hX_le : (X : ℤ) ≤ ((k : ℤ) + 2) * D := by exact_mod_cast hX
          have hD_pos : (1 : ℤ) ≤ D := by exact_mod_cast hD
          have hk_pos : (1 : ℤ) ≤ k := by exact_mod_cast hk
          have hs1_ge : (1 : ℤ) ≤ s1 := by exact_mod_cast hs1_pos
          have hs1_le_z : (s1 : ℤ) ≤ k := by exact_mod_cast hs1_le
          have hr_eq : ((k + 1 - s1 : ℕ) : ℤ) = (k : ℤ) + 1 - s1 := by omega
          rw [hpre_eq]
          rw [hrest_eval, hr_eq] at hrest_sum
          change ((k : ℤ) + 2) * ↑D - ↑X ≤
            (∑ i : Fin s1, rbTerm D (x_pre i) i.val) + ∑ j ∈ rest, rbTerm D (x j) j.val
          have h_nonneg1 : (0 : ℤ) ≤ ((k : ℤ) - s1) * (((k : ℤ) + 2) * D - X) :=
            mul_nonneg (by linarith) (by linarith)
          have h_nonneg2 : (0 : ℤ) ≤ (s1 : ℤ) * ((k : ℤ) + 2 - s1) * D :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
          have hid : (s1 : ℤ) * D +
              (((k : ℤ) + 1) * ((k : ℤ) + 2) - (s1 : ℤ) * ((s1 : ℤ) + 1)) * D -
              ((k : ℤ) + 1 - s1) * X - (((k : ℤ) + 2) * D - X) =
              ((k : ℤ) - s1) * (((k : ℤ) + 2) * D - X) + (s1 : ℤ) * ((k : ℤ) + 2 - s1) * D := by
            ring
          linarith
      · have hall_gt : ∀ j : Fin (k + 1), (j.val + 1) * D < x j := by
          intro j
          by_contra hle
          exact hblue ⟨j, mem_filter.mpr ⟨mem_univ j, not_lt.mp hle⟩⟩
        have hlb : ∀ j : Fin (k + 1), 2 * ((j.val : ℤ) + 1) * D - X ≤ rbTerm D (x j) j.val := by
          intro j
          have hmin : min (x j : ℤ) (((j.val : ℤ) + 1) * D) = ((j.val : ℤ) + 1) * D := by
            apply min_eq_right
            exact_mod_cast (hall_gt j).le
          have hx_le : (x j : ℤ) ≤ X := Nat.cast_le.mpr (hupp j)
          simp only [rbTerm]
          rw [hmin]
          linarith
        have hsum_lb := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hlb j
        have hsum_eval : ∑ j : Fin (k + 1), (2 * ((j.val : ℤ) + 1) * D - X) =
            ((k : ℤ) + 1) * ((k : ℤ) + 2) * D - ((k : ℤ) + 1) * X := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hmul : ∑ j : Fin (k + 1), 2 * ((j.val : ℤ) + 1) * D =
              (∑ j : Fin (k + 1), ((j.val : ℤ) + 1) * 2) * D := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hmul, ← Finset.sum_mul, sum_fin_succ_int (k + 1)]
          push_cast
          ring
        rw [hsum_eval] at hsum_lb
        have hX_le : (X : ℤ) ≤ ((k : ℤ) + 2) * D := by exact_mod_cast hX
        have hD_pos : (1 : ℤ) ≤ D := by exact_mod_cast hD
        have hk_pos : (1 : ℤ) ≤ k := by exact_mod_cast hk
        nlinarith

/-- **Lev's Proposition 1** (arXiv:0806.4580). Let `A 0, …, A (k - 1)` be sets of at least
`m ≥ 3` naturals with `0 ∈ A i ⊆ [0, l]`, none inside an arithmetic progression with difference
above `1`, and let `S` be their sumset with largest element `ℓ(S)`. If `l - 1 ≤ (k + 1) (m - 2)`,
then `ℓ(S) + (k + 1) (m - 1) - l + 2 ≤ 2 |S|`. If moreover `l - 1 ≤ k (m - 2)`, then
`ℓ(S) + k (m - 1) + 2 ≤ 2 |S|`. -/
lemma lev_prop1 (k l m : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 3 ≤ m)
    (A : Fin k → Finset ℕ)
    (h0 : ∀ i, 0 ∈ A i)
    (hcard : ∀ i, m ≤ (A i).card)
    (hle : ∀ i, ∀ x ∈ A i, x ≤ l)
    (hcop : ∀ i, ∀ d : ℕ, 1 < d → ¬ ∀ x ∈ A i, d ∣ x)
    (hl_bound : l - 1 ≤ (k + 1) * (m - 2)) :
    let S := sumFinset A
    let lS := S.max' (sumFinset_nonempty A (fun i ↦ ⟨0, h0 i⟩))
    ((lS : ℤ) + (k + 1) * (m - 1) - l + 2 ≤ 2 * (S.card : ℤ)) ∧
    (l - 1 ≤ k * (m - 2) → (lS : ℤ) + k * (m - 1) + 2 ≤ 2 * (S.card : ℤ)) := by
  intro S lS
  let li0 : Fin k → ℕ := fun i ↦ (A i).max' ⟨0, h0 i⟩
  obtain ⟨σ, hσ⟩ := exists_perm_monotone k li0
  let B : Fin k → Finset ℕ := fun i ↦ A (σ i)
  have hB0 : ∀ i, 0 ∈ B i := fun i ↦ h0 (σ i)
  have hBcard : ∀ i, m ≤ (B i).card := fun i ↦ hcard (σ i)
  have hBle : ∀ i, ∀ x ∈ B i, x ≤ l := fun i x hx ↦ hle (σ i) x hx
  have hBcop : ∀ i, ∀ d : ℕ, 1 < d → ¬ ∀ x ∈ B i, d ∣ x := fun i ↦ hcop (σ i)
  have hBS : sumFinset B = S := sumFinset_perm A σ
  let li : Fin k → ℕ := fun i ↦ (B i).max' ⟨0, hB0 i⟩
  have hli_mono : Monotone li := hσ
  have hli_ge : ∀ i, m - 1 ≤ li i := fun i ↦ by
    have hsub : B i ⊆ Finset.Icc 0 (li i) := fun x hx ↦ mem_Icc.mpr ⟨Nat.zero_le _, le_max' _ _ hx⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hci := hBcard i
    omega
  have hli_le : ∀ i, li i ≤ l := fun i ↦ hBle i (li i) (max'_mem _ _)
  have hlS_eq : lS = ∑ i : Fin k, li i := by
    have hmax := sumFinset_max B (fun i ↦ ⟨0, hB0 i⟩)
    simp only [hBS] at hmax
    exact hmax
  have hpref : ∀ n : ℕ, 1 ≤ n → ∀ hn : n ≤ k,
      1 + ∑ j : Fin n, (min (li ⟨j.val, by omega⟩ - 1) ((j.val + 1) * (m - 2)) + 1) ≤
        (sumFinset (fun j : Fin n ↦ B ⟨j.val, by omega⟩)).card := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro hn1
      have hsum1 : sumFinset (fun j : Fin 1 ↦ B ⟨j.val, by omega⟩) = B ⟨0, by omega⟩ := by
        have heq : sumFinset (fun j : Fin 1 ↦ B ⟨j.val, by omega⟩) = {0} + B ⟨0, by omega⟩ := rfl
        rw [heq, singleton_add, zero_vadd]
      rw [hsum1, Fin.sum_univ_one]
      have hge0 := hli_ge ⟨0, by omega⟩
      have hcard0 := hBcard ⟨0, by omega⟩
      have h1 : (0 + 1) * (m - 2) = m - 2 := one_mul _
      have h2 : m - 2 ≤ li ⟨0, by omega⟩ - 1 := by omega
      simp only [Fin.val_zero]
      rw [h1, min_eq_right h2]
      omega
    | succ n hn ih =>
      intro hn1
      have ih' := ih (by omega)
      let Bi : Fin (n + 1) → Finset ℕ := fun j ↦ B ⟨j.val, by omega⟩
      let ln := li ⟨n, by omega⟩
      have hln_pos : 0 < ln := by have := hli_ge ⟨n, by omega⟩; omega
      have hBi_le : ∀ j, ∀ x ∈ Bi j, x ≤ ln := fun j x hx ↦
        le_trans (le_max' (Bi j) x hx) (hli_mono (by change j.val ≤ n; omega))
      have hthm := lev_thm5 n hn ln hln_pos Bi (fun j ↦ hB0 _) hBi_le
        (max'_mem (B ⟨n, by omega⟩) ⟨0, hB0 _⟩) (hBcop ⟨n, by omega⟩)
      dsimp only at hthm
      have hsum_er : (n + 1) * (m - 2) + 1 ≤ ∑ j : Fin (n + 1), ((Bi j).erase ln).card - n := by
        have h_each : ∀ j : Fin (n + 1), m - 1 ≤ ((Bi j).erase ln).card := fun j ↦ by
          have hle1 : (Bi j).card - 1 ≤ ((Bi j).erase ln).card := by
            by_cases hmem : ln ∈ Bi j
            · rw [card_erase_of_mem hmem]
            · rw [erase_eq_of_notMem hmem]; omega
          have hcj : m ≤ (Bi j).card := hBcard ⟨j.val, by omega⟩
          omega
        have hsum_ge := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h_each j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge
        have hm_sub : m - 1 = (m - 2) + 1 := by omega
        have : (n + 1) * (m - 2) + 1 + n = (n + 1) * (m - 1) := by rw [hm_sub]; ring
        omega
      have hmin_le : min (ln - 1) ((n + 1) * (m - 2)) + 1 ≤
          min ln (∑ j : Fin (n + 1), ((Bi j).erase ln).card - n) := by
        omega
      rw [Fin.sum_univ_castSucc]
      have heq1 : ∑ j : Fin n,
            (min (li ⟨j.castSucc.val, by omega⟩ - 1) ((j.castSucc.val + 1) * (m - 2)) + 1) =
          ∑ j : Fin n, (min (li ⟨j.val, by omega⟩ - 1) ((j.val + 1) * (m - 2)) + 1) := rfl
      have heq2 : (li ⟨(Fin.last n).val, by omega⟩ - 1) = ln - 1 := rfl
      have heq3 : ((Fin.last n).val + 1) * (m - 2) = (n + 1) * (m - 2) := rfl
      change 1 + ((∑ j : Fin n,
          (min (li ⟨j.castSucc.val, by omega⟩ - 1) ((j.castSucc.val + 1) * (m - 2)) + 1)) +
        (min (li ⟨(Fin.last n).val, by omega⟩ - 1) (((Fin.last n).val + 1) * (m - 2)) + 1)) ≤
        (sumFinset Bi).card
      rw [heq1, heq2, heq3]
      have hS_prev : sumFinset (fun j : Fin n ↦ Bi j.castSucc) =
          sumFinset (fun j : Fin n ↦ B ⟨j.val, by omega⟩) := rfl
      rw [hS_prev] at hthm
      omega
  have hS_lb := hpref k hk le_rfl
  have hS_eq : sumFinset (fun j : Fin k ↦ B ⟨j.val, by omega⟩) = S := by
    rw [← hBS]
  rw [hS_eq] at hS_lb
  let x : Fin k → ℕ := fun i ↦ li i - 1
  have hx_mono : Monotone x := fun _ _ hab ↦ Nat.sub_le_sub_right (hli_mono hab) 1
  have hm2 : 1 ≤ m - 2 := by omega
  have hx_low : ∀ i, m - 2 ≤ x i := fun i ↦ by have := hli_ge i; dsimp only [x]; omega
  have hx_upp : ∀ i, x i ≤ l - 1 := fun i ↦ by have := hli_le i; dsimp only [x]; omega
  have hS_int :
      (2 : ℤ) + (k : ℤ) + ∑ j : Fin k, rbTerm (m - 2) (x j) j.val ≤ 2 * (S.card : ℤ) - lS := by
    have h_nat : 2 + 2 * k + 2 * ∑ j : Fin k, min (x j) ((j.val + 1) * (m - 2)) ≤ 2 * S.card := by
      have h_eq : ∑ j : Fin k, (min (li ⟨j.val, j.isLt⟩ - 1) ((j.val + 1) * (m - 2)) + 1) =
          (∑ j : Fin k, min (x j) ((j.val + 1) * (m - 2))) + k := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      rw [h_eq] at hS_lb
      omega
    have h1' : (2 : ℤ) + 2 * (k : ℤ) +
        2 * ∑ j : Fin k, min (x j : ℤ) (((j.val : ℤ) + 1) * ((m - 2 : ℕ) : ℤ)) ≤
        2 * (S.card : ℤ) := by
      have hz := Int.ofNat_le.mpr h_nat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_min, Nat.cast_ofNat,
        Nat.cast_one] at hz
      exact hz
    have hlS_int : (lS : ℤ) = (k : ℤ) + ∑ j : Fin k, (x j : ℤ) := by
      rw [hlS_eq]
      push_cast
      have hsum_1 : ∑ j : Fin k, (li j : ℤ) = ∑ j : Fin k, ((x j : ℤ) + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpos := hli_ge j
        dsimp only [x]
        omega
      rw [hsum_1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      ring
    rw [hlS_int]
    have hsum_rb : ∑ j : Fin k, rbTerm (m - 2) (x j) j.val =
        2 * ∑ j : Fin k, min (x j : ℤ) (((j.val : ℤ) + 1) * ((m - 2 : ℕ) : ℤ)) -
          ∑ j : Fin k, (x j : ℤ) := by
      simp only [rbTerm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_rb]
    linarith
  have hrb := red_blue_ineq k hk
  constructor
  · have hQ := hrb.2 (m - 2) (l - 1) x hx_mono hm2 hx_low hx_upp hl_bound
    have hm1 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    have hl1 : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
    rw [hm1, hl1] at hQ
    linarith
  · intro hl_bound2
    have hP := hrb.1 (m - 2) (l - 1) x hx_mono hm2 hx_low hx_upp hl_bound2
    have hm1 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    rw [hm1] at hP
    linarith

/-- Adding a set `X` with `0, lX ∈ X` to a set containing `[a, b]`, where
`lX ≤ b - a + 1`, gives a set containing `[a, b + lX]`. -/
lemma extend_interval {B X : Finset ℕ} {a b lX : ℕ}
    (hab : a ≤ b) (hB : Finset.Icc a b ⊆ B)
    (h0 : 0 ∈ X) (hl : lX ∈ X) (hl_le : lX ≤ b - a + 1) :
    Finset.Icc a (b + lX) ⊆ B + X := by
  intro t ht
  rw [mem_Icc] at ht
  by_cases htb : t ≤ b
  · exact mem_add.mpr ⟨t, hB (mem_Icc.mpr ⟨ht.1, htb⟩), 0, h0, add_zero t⟩
  · have h_lo : a ≤ t - lX := by omega
    have h_hi : t - lX ≤ b := by omega
    exact mem_add.mpr ⟨t - lX, hB (mem_Icc.mpr ⟨h_lo, h_hi⟩), lX, hl, Nat.sub_add_cancel (by omega)⟩

private lemma even_odd_sumFinset : ∀ (κ : ℕ) (C : Fin (2 * κ + 1) → Finset ℕ),
    sumFinset C =
      sumFinset (fun i : Fin (κ + 1) ↦ C ⟨2 * i.val, by omega⟩) +
      sumFinset (fun i : Fin κ ↦ C ⟨2 * i.val + 1, by omega⟩)
  | 0, C => by
      have hL : sumFinset C = C 0 := by
        have h1 : sumFinset C = ({0} : Finset ℕ) + C 0 := rfl
        rw [h1, singleton_add, zero_vadd]
      have hR1 : sumFinset (fun i : Fin 1 ↦ C ⟨2 * i.val, by omega⟩) = C 0 := by
        have h1 : sumFinset (fun i : Fin 1 ↦ C ⟨2 * i.val, by omega⟩) =
            ({0} : Finset ℕ) + C ⟨0, by omega⟩ := rfl
        rw [h1, singleton_add, zero_vadd]; rfl
      have hR2 : sumFinset (fun i : Fin 0 ↦ C ⟨2 * i.val + 1, by omega⟩) = {0} := rfl
      rw [hL, hR1, hR2, add_comm (C 0) {0}, singleton_add, zero_vadd]
  | κ + 1, C => by
      let C0 : Fin (2 * κ + 1) → Finset ℕ := fun i ↦ C ⟨i.val, by omega⟩
      have hL1 : sumFinset C =
          sumFinset (fun i : Fin (2 * κ + 2) ↦ C ⟨i.val, by omega⟩) + C ⟨2 * κ + 2, by omega⟩ := rfl
      have hL2 : sumFinset (fun i : Fin (2 * κ + 2) ↦ C ⟨i.val, by omega⟩) =
          sumFinset C0 + C ⟨2 * κ + 1, by omega⟩ := rfl
      have hR1 : sumFinset (fun i : Fin (κ + 2) ↦ C ⟨2 * i.val, by omega⟩) =
          sumFinset (fun i : Fin (κ + 1) ↦ C0 ⟨2 * i.val, by omega⟩) +
            C ⟨2 * κ + 2, by omega⟩ := rfl
      have hR2 : sumFinset (fun i : Fin (κ + 1) ↦ C ⟨2 * i.val + 1, by omega⟩) =
          sumFinset (fun i : Fin κ ↦ C0 ⟨2 * i.val + 1, by omega⟩) + C ⟨2 * κ + 1, by omega⟩ := rfl
      rw [hL1, hL2, even_odd_sumFinset κ C0, hR1, hR2]
      let S1 := sumFinset (fun i : Fin (κ + 1) ↦ C0 ⟨2 * i.val, by omega⟩)
      let S2 := sumFinset (fun i : Fin κ ↦ C0 ⟨2 * i.val + 1, by omega⟩)
      let X := C ⟨2 * κ + 1, by omega⟩
      let Y := C ⟨2 * κ + 2, by omega⟩
      change ((S1 + S2) + X) + Y = (S1 + Y) + (S2 + X)
      rw [add_assoc (S1 + S2) X Y, add_comm X Y, ← add_assoc (S1 + S2) Y X,
        add_assoc S1 S2 Y, add_comm S2 Y, ← add_assoc S1 Y S2,
        add_assoc (S1 + Y) S2 X]

private lemma sumFinset_split_last {k : ℕ} (hk : 1 ≤ k) (A : Fin k → Finset ℕ) :
    sumFinset A = sumFinset (fun i : Fin (k - 1) ↦ A ⟨i.val, by omega⟩) + A ⟨k - 1, by omega⟩ := by
  cases k with
  | zero => omega
  | succ k' => rfl

/-- **Lev's Theorem 4** (arXiv:0806.4580). Let `C 0, …, C (2 κ)` be sets of at least `m ≥ 3`
naturals with `0 ∈ C i ⊆ [0, lmax]`, none inside an arithmetic progression with difference above
`1`, ordered so that their largest elements do not increase. If `m - 1 ≤ lmax` and
`lmax - 1 ≤ (κ + 1) (m - 2)`, then their sumset contains an interval `[a, b]` with
`b - a ≥ 2 (κ + 1) (m - 1) - lmax` and `b - a + 1 ≥ lmax`. -/
lemma lev_thm4 (κ lmax m : ℕ) (hm : 3 ≤ m)
    (C : Fin (2 * κ + 1) → Finset ℕ)
    (h0 : ∀ i, 0 ∈ C i)
    (hcard : ∀ i, m ≤ (C i).card)
    (hle : ∀ i, ∀ x ∈ C i, x ≤ lmax)
    (hcop : ∀ i, ∀ d : ℕ, 1 < d → ¬ ∀ x ∈ C i, d ∣ x)
    (hanti : ∀ i j : Fin (2 * κ + 1), i ≤ j →
      (C j).max' ⟨0, h0 j⟩ ≤ (C i).max' ⟨0, h0 i⟩)
    (hlmax_ge : m - 1 ≤ lmax)
    (hκ_upp : lmax - 1 ≤ (κ + 1) * (m - 2)) :
    ∃ a b : ℕ, a ≤ b ∧ Finset.Icc a b ⊆ sumFinset C ∧
      2 * (κ + 1) * (m - 1) + a ≤ b + lmax ∧ lmax ≤ b - a + 1 := by
  by_cases hκ0 : κ = 0
  · have hlmax_eq : lmax = m - 1 := by
      rw [hκ0, zero_add, one_mul] at hκ_upp
      omega
    have hC0_eq : C ⟨0, by omega⟩ = Finset.Icc 0 (m - 1) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hlmax_eq ▸ hle _ x hx⟩
      · rw [Nat.card_Icc]
        have hc0 := hcard ⟨0, by omega⟩
        omega
    have hT_eq : sumFinset C = Finset.Icc 0 (m - 1) := by
      rw [← hC0_eq]
      ext x
      rw [mem_sumFinset_iff]
      constructor
      · rintro ⟨f, hf, rfl⟩
        have heq_f : ∑ i : Fin (2 * κ + 1), f i = f ⟨0, by omega⟩ := by
          have : ∀ i : Fin (2 * κ + 1), i = ⟨0, by omega⟩ := fun i ↦ Fin.ext (by omega)
          calc ∑ i : Fin (2 * κ + 1), f i = ∑ _i : Fin (2 * κ + 1), f ⟨0, by omega⟩ :=
                Finset.sum_congr rfl fun i _ ↦ by rw [this i]
            _ = f ⟨0, by omega⟩ := by simp [hκ0]
        rw [heq_f]
        exact hf _
      · intro hx
        refine ⟨fun _ ↦ x, fun i ↦ ?_, ?_⟩
        · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [hi]; exact hx
        · simp [hκ0]
    refine ⟨0, m - 1, Nat.zero_le _, hT_eq ▸ Subset.rfl, ?_, ?_⟩
    · rw [hκ0]; omega
    · omega
  · have hκ1 : 1 ≤ κ := by omega
    let G1 : Fin (κ + 1) → Finset ℕ := fun i ↦ C ⟨2 * i.val, by omega⟩
    let G2 : Fin κ → Finset ℕ := fun i ↦ C ⟨2 * i.val + 1, by omega⟩
    let S1 := sumFinset G1
    let S2 := sumFinset G2
    have hsum_eq : sumFinset C = S1 + S2 := even_odd_sumFinset κ C
    have hG1_0 : ∀ i, 0 ∈ G1 i := fun i ↦ h0 _
    have hG2_0 : ∀ i, 0 ∈ G2 i := fun i ↦ h0 _
    let L1 := S1.max' (sumFinset_nonempty G1 (fun i ↦ ⟨0, hG1_0 i⟩))
    let L2 := S2.max' (sumFinset_nonempty G2 (fun i ↦ ⟨0, hG2_0 i⟩))
    have hS1_sub : S1 ⊆ Finset.Icc 0 L1 := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_max' _ _ hx⟩
    have hS2_sub : S2 ⊆ Finset.Icc 0 L2 := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_max' _ _ hx⟩
    have hL1_sum : L1 = ∑ i : Fin (κ + 1), (G1 i).max' ⟨0, hG1_0 i⟩ := sumFinset_max G1 _
    have hL2_sum : L2 = ∑ i : Fin κ, (G2 i).max' ⟨0, hG2_0 i⟩ := sumFinset_max G2 _
    have hL2_le_L1 : L2 ≤ L1 := by
      rw [hL1_sum, hL2_sum, Fin.sum_univ_castSucc]
      have hstep : ∑ i : Fin κ, (G2 i).max' ⟨0, hG2_0 i⟩ ≤
          ∑ i : Fin κ, (G1 i.castSucc).max' ⟨0, hG1_0 i.castSucc⟩ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact hanti ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
          (by change 2 * i.val ≤ 2 * i.val + 1; omega)
      omega
    have hL1_le_L2 : L1 ≤ L2 + lmax := by
      rw [hL1_sum, hL2_sum, Fin.sum_univ_succ]
      have hstep : ∑ i : Fin κ, (G1 i.succ).max' ⟨0, hG1_0 i.succ⟩ ≤
          ∑ i : Fin κ, (G2 i).max' ⟨0, hG2_0 i⟩ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact hanti ⟨2 * i.val + 1, by omega⟩ ⟨2 * (i.val + 1), by omega⟩
          (by change 2 * i.val + 1 ≤ 2 * (i.val + 1); omega)
      have h0_le : (G1 0).max' ⟨0, hG1_0 0⟩ ≤ lmax := hle _ _ (Finset.max'_mem _ _)
      omega
    have hlmax_pos : 1 ≤ lmax := by omega
    have hp1 := (lev_prop1 (κ + 1) lmax m (by omega) hlmax_pos hm G1 hG1_0
      (fun i ↦ hcard _) (fun i x hx ↦ hle _ x hx) (fun i ↦ hcop _)
      (le_trans hκ_upp (Nat.mul_le_mul_right (m - 2) (by omega)))).2 hκ_upp
    have hp2 := (lev_prop1 κ lmax m hκ1 hlmax_pos hm G2 hG2_0
      (fun i ↦ hcard _) (fun i x hx ↦ hle _ x hx) (fun i ↦ hcop _) hκ_upp).1
    have hp1' : (L1 : ℤ) + ((κ : ℤ) + 1) * ((m : ℤ) - 1) + 2 ≤ 2 * (S1.card : ℤ) := by
      change (L1 : ℤ) + ((κ + 1 : ℕ) : ℤ) * ((m : ℤ) - 1) + 2 ≤ 2 * (S1.card : ℤ) at hp1
      push_cast at hp1
      exact hp1
    have hp2' : (L2 : ℤ) + ((κ : ℤ) + 1) * ((m : ℤ) - 1) - (lmax : ℤ) + 2 ≤ 2 * (S2.card : ℤ) := hp2
    have hS1_le : S1.card ≤ L1 + 1 := by
      simpa [Nat.card_Icc] using Finset.card_le_card hS1_sub
    have hS2_le : S2.card ≤ L2 + 1 := by
      simpa [Nat.card_Icc] using Finset.card_le_card hS2_sub
    have hm1_nat : lmax + 1 ≤ (κ + 1) * (m - 1) := by
      have hm_sub : m - 1 = (m - 2) + 1 := by omega
      have hmul : (κ + 1) * (m - 1) = (κ + 1) * (m - 2) + (κ + 1) := by
        rw [hm_sub]; ring
      omega
    have hm1_z : (lmax : ℤ) + 1 ≤ ((κ : ℤ) + 1) * ((m : ℤ) - 1) := by
      have hz := Int.ofNat_le.mpr hm1_nat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ m)] at hz
      exact hz
    have hL1L2_z : (L1 : ℤ) ≤ (L2 : ℤ) + (lmax : ℤ) := by exact_mod_cast hL1_le_L2
    have hmax_cond : max L1 L2 + 2 ≤ S1.card + S2.card := by
      have h1 : (L1 : ℤ) + 2 ≤ (S1.card : ℤ) + (S2.card : ℤ) := by linarith
      omega
    let a0_int := L1 + L2 + 2 - (S1.card + S2.card)
    let b0_int := S1.card + S2.card - 2
    have hIcc_int : Finset.Icc a0_int b0_int ⊆ sumFinset C := by
      rw [hsum_eq]
      exact fun g hg ↦ lev_lemma1 hS1_sub hS2_sub hmax_cond g hg
    have ha0_eq : (a0_int : ℤ) = (L1 : ℤ) + L2 + 2 - (S1.card + S2.card) := by omega
    have hb0_eq : (b0_int : ℤ) = (S1.card : ℤ) + S2.card - 2 := by omega
    have hineq_z :
        2 * ((κ : ℤ) + 1) * ((m : ℤ) - 1) + (a0_int : ℤ) ≤ (b0_int : ℤ) + (lmax : ℤ) := by
      linarith
    have hlen_z : (lmax : ℤ) ≤ (b0_int : ℤ) - (a0_int : ℤ) + 1 := by linarith
    refine ⟨a0_int, b0_int, by omega, hIcc_int, ?_, ?_⟩
    · have hnat : ((2 * (κ + 1) * (m - 1) + a0_int : ℕ) : ℤ) ≤ ((b0_int + lmax : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          Nat.cast_sub (by omega : 1 ≤ m)]
        exact hineq_z
      exact Int.ofNat_le.mp hnat
    · omega

/-- Adding the sets `A k0, …, A (n - 1)` one at a time to the sumset of `A 0, …, A (k0 - 1)`
lengthens an interval in it by at least `m - 1` per set, as long as the interval stays at least
`lmax` long. -/
lemma extend_chain {k : ℕ} (k0 c0 m lmax : ℕ) (hm : 3 ≤ m)
    (A : Fin k → Finset ℕ) (hA0 : ∀ j, 0 ∈ A j) (hAcard : ∀ j, m ≤ (A j).card)
    (hAle : ∀ j, ∀ x ∈ A j, x ≤ lmax) (hk0 : k0 ≤ k)
    (a0 b0 : ℕ) (hab0 : a0 ≤ b0)
    (hsub0 : Finset.Icc a0 b0 ⊆ sumFinset (fun i : Fin k0 ↦ A ⟨i.val, by omega⟩))
    (hineq0 : c0 * (m - 1) + a0 ≤ b0 + lmax) (hlen0 : lmax ≤ b0 - a0 + 1) :
    ∀ n : ℕ, k0 ≤ n → ∀ hn : n ≤ k,
      ∃ a b : ℕ, a ≤ b ∧ Finset.Icc a b ⊆ sumFinset (fun i : Fin n ↦ A ⟨i.val, by omega⟩) ∧
        (c0 + (n - k0)) * (m - 1) + a ≤ b + lmax ∧ lmax ≤ b - a + 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    refine ⟨a0, b0, hab0, hsub0, ?_, hlen0⟩
    simpa using hineq0
  | succ n hn ih =>
    intro hn1
    obtain ⟨a, b, hab, hsub, hineq, hlen⟩ := ih (by omega)
    let X := A ⟨n, by omega⟩
    have hX0 : 0 ∈ X := hA0 ⟨n, by omega⟩
    let lX := X.max' ⟨0, hX0⟩
    have hlX_ge : m - 1 ≤ lX := by
      have hsubX : X ⊆ Finset.Icc 0 lX := fun x hx ↦
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_max' _ _ hx⟩
      have hc := Finset.card_le_card hsubX
      rw [Nat.card_Icc] at hc
      have hXc : m ≤ X.card := hAcard ⟨n, by omega⟩
      omega
    have hlX_le : lX ≤ lmax := hAle ⟨n, by omega⟩ lX (Finset.max'_mem _ _)
    have hext_sub := extend_interval hab hsub hX0 (Finset.max'_mem _ _) (le_trans hlX_le hlen)
    have hS_eq : sumFinset (fun i : Fin (n + 1) ↦ A ⟨i.val, by omega⟩) =
        sumFinset (fun i : Fin n ↦ A ⟨i.val, by omega⟩) + X := rfl
    refine ⟨a, b + lX, by omega, hS_eq ▸ hext_sub, ?_, by omega⟩
    have hmul : (c0 + (n + 1 - k0)) * (m - 1) = (c0 + (n - k0)) * (m - 1) + (m - 1) := by
      rw [show c0 + (n + 1 - k0) = (c0 + (n - k0)) + 1 by omega, Nat.add_mul, one_mul]
    nlinarith

/-- **Lev's Corollary 1** (arXiv:0806.4580). Let `S 0, …, S (ℓ - 1)` be sets of at least `m ≥ 3`
naturals, each inside an interval `[a, a + q]` and none inside an arithmetic progression with
difference above `1`. If `q - 1 ≤ (κ + 1) (m - 2)` and `ℓ ≥ 2 κ + 2`, then the sumset of the `S i`
contains an interval `[a, b]` with `b - a ≥ ℓ (m - 1)`. The least such `κ` is
`⌈(q - 1) / (m - 2)⌉ - 1`, which gives Lev's threshold `ℓ ≥ 2 ⌈(q - 1) / (m - 2)⌉`. -/
theorem lev_cor1 (ℓ q m κ : ℕ) (hm : 3 ≤ m) (hq : q - 1 ≤ (κ + 1) * (m - 2))
    (hκ_ell : 2 * κ + 2 ≤ ℓ) (S : Fin ℓ → Finset ℕ)
    (hcard : ∀ i, m ≤ (S i).card)
    (hIcc : ∀ i, ∃ a : ℕ, S i ⊆ Finset.Icc a (a + q))
    (hcop : ∀ i, ∀ d : ℕ, 1 < d → ¬ (∀ x ∈ S i, ∀ y ∈ S i, x % d = y % d)) :
    ∃ a b : ℕ, a + ℓ * (m - 1) ≤ b ∧ Finset.Icc a b ⊆ sumFinset S := by
  have hne : ∀ i, (S i).Nonempty := fun i ↦ Finset.card_pos.mp (by have := hcard i; omega)
  let a0 : Fin ℓ → ℕ := fun i ↦ (S i).min' (hne i)
  let A0 : Fin ℓ → Finset ℕ := fun i ↦ (S i).image (· - a0 i)
  have hA0_0 : ∀ i, 0 ∈ A0 i := fun i ↦
    Finset.mem_image.mpr ⟨a0 i, Finset.min'_mem _ _, Nat.sub_self _⟩
  have hA0_card : ∀ i, m ≤ (A0 i).card := fun i ↦ by
    have hinj : Set.InjOn (· - a0 i) (S i) := fun x hx y hy hxy ↦ by
      have hx' : a0 i ≤ x := Finset.min'_le _ _ hx
      have hy' : a0 i ≤ y := Finset.min'_le _ _ hy
      dsimp only at hxy
      omega
    rw [Finset.card_image_of_injOn hinj]
    exact hcard i
  have hA0_le : ∀ i, ∀ x ∈ A0 i, x ≤ q := fun i x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc⟩ := hIcc i
    have hc1 := Finset.mem_Icc.mp (hc (Finset.min'_mem (S i) (hne i)))
    change c ≤ a0 i ∧ a0 i ≤ c + q at hc1
    have hc2 := Finset.mem_Icc.mp (hc hy)
    omega
  have hA0_cop : ∀ i, ∀ d : ℕ, 1 < d → ¬ ∀ x ∈ A0 i, d ∣ x := by
    intro i d hd hall
    apply hcop i d hd
    intro x hx y hy
    have hx_le : a0 i ≤ x := Finset.min'_le _ _ hx
    have hy_le : a0 i ≤ y := Finset.min'_le _ _ hy
    have hdx : d ∣ x - a0 i := hall _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hdy : d ∣ y - a0 i := hall _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    have hxm : x % d = a0 i % d := by
      have : x = a0 i + (x - a0 i) := by omega
      rw [this, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdx, add_zero, Nat.mod_mod]
    have hym : y % d = a0 i % d := by
      have : y = a0 i + (y - a0 i) := by omega
      rw [this, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdy, add_zero, Nat.mod_mod]
    exact hxm.trans hym.symm
  let l0 : Fin ℓ → ℕ := fun i ↦ (A0 i).max' ⟨0, hA0_0 i⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin ℓ)) l0
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let lmax := l0 imax
  have hlmax_ge : m - 1 ≤ lmax := by
    have hsub : A0 imax ⊆ Finset.Icc 0 lmax := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_max' _ _ hx⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have := hA0_card imax
    omega
  have hlmax_le : lmax ≤ q := hA0_le imax lmax (Finset.max'_mem _ _)
  have hκ_upp : lmax - 1 ≤ (κ + 1) * (m - 2) := by omega
  let lastIdx : Fin ℓ := ⟨ℓ - 1, by omega⟩
  let τ : Equiv.Perm (Fin ℓ) := Equiv.swap imax lastIdx
  let A1 : Fin ℓ → Finset ℕ := fun i ↦ A0 (τ i)
  let A_rest : Fin (ℓ - 1) → Finset ℕ := fun i ↦ A1 ⟨i.val, by omega⟩
  let l_rest : Fin (ℓ - 1) → ℕ := fun i ↦ (A_rest i).max' ⟨0, hA0_0 (τ ⟨i.val, by omega⟩)⟩
  obtain ⟨σr, hσr⟩ := exists_perm_antitone (ℓ - 1) l_rest
  let A : Fin ℓ → Finset ℕ := fun j ↦
    if hj : j.val < ℓ - 1 then A_rest (σr ⟨j.val, hj⟩) else A1 lastIdx
  let σ : Equiv.Perm (Fin ℓ) :=
    { toFun := fun j ↦ if hj : j.val < ℓ - 1 then ⟨(σr ⟨j.val, hj⟩).val, by omega⟩ else lastIdx
      invFun := fun j ↦
        if hj : j.val < ℓ - 1 then ⟨(σr.symm ⟨j.val, hj⟩).val, by omega⟩ else lastIdx
      left_inv := fun j ↦ by
        by_cases hj : j.val < ℓ - 1
        · simp [hj, (σr ⟨j.val, hj⟩).isLt]
        · simp [hj, lastIdx, Fin.ext_iff]; omega
      right_inv := fun j ↦ by
        by_cases hj : j.val < ℓ - 1
        · simp [hj, (σr.symm ⟨j.val, hj⟩).isLt]
        · simp [hj, lastIdx, Fin.ext_iff]; omega }
  have hA_perm_idx : ∀ j : Fin ℓ, A j = A0 (τ (σ j)) := fun j ↦ by
    by_cases hj : j.val < ℓ - 1 <;> simp [A, σ, A1, A_rest, hj]
  have hA_perm : sumFinset A = sumFinset A0 := by
    rw [show A = fun j ↦ A0 ((τ * σ) j) from funext hA_perm_idx]
    exact sumFinset_perm A0 (τ * σ)
  have hA_0 : ∀ j, 0 ∈ A j := fun j ↦ hA_perm_idx j ▸ hA0_0 _
  have hA_card : ∀ j, m ≤ (A j).card := fun j ↦ hA_perm_idx j ▸ hA0_card _
  have hA_le : ∀ j, ∀ x ∈ A j, x ≤ lmax := fun j x hx ↦ by
    rw [hA_perm_idx j] at hx
    exact le_trans (Finset.le_max' (A0 (τ (σ j))) x hx) (himax (τ (σ j)) (Finset.mem_univ _))
  have hA_cop : ∀ j, ∀ d : ℕ, 1 < d → ¬ ∀ x ∈ A j, d ∣ x := fun j ↦ hA_perm_idx j ▸ hA0_cop _
  have hA_last : (A lastIdx).max' ⟨0, hA_0 lastIdx⟩ = lmax := by
    have heq : A lastIdx = A0 imax := by
      dsimp only [A, A1]
      rw [dite_eq_right (by simp [lastIdx])]
      simp [τ]
    simp_rw [heq]
    rfl
  have hA_anti : ∀ i j : Fin (ℓ - 1), i ≤ j →
      (A ⟨j.val, by omega⟩).max' ⟨0, hA_0 _⟩ ≤ (A ⟨i.val, by omega⟩).max' ⟨0, hA_0 _⟩ := by
    intro i j hij
    have hi_lt : (⟨i.val, by omega⟩ : Fin ℓ).val < ℓ - 1 := i.isLt
    have hj_lt : (⟨j.val, by omega⟩ : Fin ℓ).val < ℓ - 1 := j.isLt
    have hi_eq : A ⟨i.val, by omega⟩ = A_rest (σr i) := by dsimp only [A]; rw [dite_eq_left hi_lt]
    have hj_eq : A ⟨j.val, by omega⟩ = A_rest (σr j) := by dsimp only [A]; rw [dite_eq_left hj_lt]
    have hm := hσr hij
    dsimp only [l_rest] at hm
    simp_rw [hj_eq, hi_eq]
    exact hm
  have hT0 : ∃ a0_int b0_int : ℕ, a0_int ≤ b0_int ∧
      Finset.Icc a0_int b0_int ⊆ sumFinset (fun i : Fin (2 * κ + 1) ↦ A ⟨i.val, by omega⟩) ∧
      2 * (κ + 1) * (m - 1) + a0_int ≤ b0_int + lmax ∧ lmax ≤ b0_int - a0_int + 1 := by
    refine lev_thm4 κ lmax m hm (fun i : Fin (2 * κ + 1) ↦ A ⟨i.val, by omega⟩)
      (fun i ↦ hA_0 _) (fun i ↦ hA_card _) (fun i x hx ↦ hA_le _ x hx) (fun i ↦ hA_cop _)
      (fun i j hij ↦ hA_anti ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by exact hij)) hlmax_ge hκ_upp
  obtain ⟨a0_i, b0_i, hab0, hsub0, hineq0, hlen0⟩ := hT0
  obtain ⟨a, b, hab, hsub_pre, hineq_pre, hlen_pre⟩ :=
    extend_chain (2 * κ + 1) (2 * (κ + 1)) m lmax hm A hA_0 hA_card hA_le (by omega)
      a0_i b0_i hab0 hsub0 hineq0 hlen0 (ℓ - 1) (by omega) (by omega)
  have hS_last : sumFinset A = sumFinset (fun i : Fin (ℓ - 1) ↦ A ⟨i.val, by omega⟩) + A lastIdx :=
    sumFinset_split_last (by omega) A
  have hext_last := extend_interval hab hsub_pre (hA_0 lastIdx)
    (hA_last ▸ Finset.max'_mem (A lastIdx) ⟨0, hA_0 lastIdx⟩) hlen_pre
  have hIcc_A0 : Finset.Icc a (b + lmax) ⊆ sumFinset A0 := by
    rw [← hA_perm, hS_last]
    exact hext_last
  have hlen_final : a + ℓ * (m - 1) ≤ b + lmax := by
    have hcoeff : 2 * (κ + 1) + (ℓ - 1 - (2 * κ + 1)) = ℓ := by omega
    rw [hcoeff] at hineq_pre
    linarith
  let shift := ∑ i : Fin ℓ, a0 i
  refine ⟨a + shift, b + lmax + shift, by omega, fun t ht ↦ ?_⟩
  rw [Finset.mem_Icc] at ht
  have ht_sub : t - shift ∈ Finset.Icc a (b + lmax) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨g, hg_mem, hg_sum⟩ := (mem_sumFinset_iff A0 (t - shift)).mp (hIcc_A0 ht_sub)
  refine (mem_sumFinset_iff S t).mpr ⟨fun i ↦ g i + a0 i, fun i ↦ ?_, ?_⟩
  · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (hg_mem i)
    have hy_le : a0 i ≤ y := Finset.min'_le _ _ hy
    have hy_eq2 : g i + a0 i = y := by omega
    change g i + a0 i ∈ S i
    rw [hy_eq2]
    exact hy
  · rw [Finset.sum_add_distrib, hg_sum]
    change (t - shift) + shift = t
    omega

end Lev2010

end OpenMathAgents
