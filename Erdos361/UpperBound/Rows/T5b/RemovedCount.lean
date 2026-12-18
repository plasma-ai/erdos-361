module

public import Erdos361.Certificates.T5bSevenfold.Removed
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The projected Kneser count of a reduced word

Let `Q ∋ 0` have `j ≥ 2` labels modulo `e`, with aperiodic sevenfold sums omitting a target,
and let `Q' = Q - {θ}`. The reduced word `W = (h - k) Q + k Q'`, `k = ⌊h/2⌋`, `2 ≤ h ≤ 7`, has
a stabilizer of some index `d ∣ e`, `d ≥ 2`, and Kneser in the quotient bounds `|W|` by
`(e/d) ((h - k)(J - 1) + k(J' - 1) + 1)` with `J ≥ ⌈j/(e/d)⌉` and `J' ≥ ⌈(j - 1)/(e/d)⌉` the
cosets met by `Q` and `Q'`. When the sevenfold sums meet every coset, `4Q + 3Q'` keeps the
period of `W` and omits the target, so `Q` meets one more coset than `Q'`; at a prime
quotient, Cauchy–Davenport then rules out the quotient when `4(J - 1) + 3(J' - 1) + 1 ≥ d`. So
`|W| ≥ deletedCount e j h` (`deleted_card`).
-/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.T5b

open Shared Certificates Certificates.T5bSevenfold

private theorem sumFinset_constant {G : Type} [AddCommMonoid G] [DecidableEq G] (Q : Finset G)
    (k : ℕ) : sumFinset (fun _ : Fin k => Q) = k • Q := by
  induction k with
  | zero => rfl
  | succ k hk =>
    change sumFinset (fun _ : Fin k => Q) + Q = (k + 1) • Q
    rw [hk, add_nsmul, one_nsmul]

private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

private theorem sumFinset_append {G : Type} [AddCommMonoid G] [DecidableEq G]
    {j k : ℕ} (A : Fin j → Finset G) (B : Fin k → Finset G) :
    sumFinset (Fin.append A B) = sumFinset A + sumFinset B := by
  simp only [sumFinset_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem image_nsmul {e d : ℕ} (ψ : ZMod e →+ ZMod d) (X : Finset (ZMod e)) (n : ℕ) :
    (n • X).image ψ = n • X.image ψ := by
  rw [← sumFinset_constant, ← sumFinset_constant, OpenMathAgents.image_sumFinset]

private theorem card_cast_preimage {x e : ℕ} [NeZero x] [NeZero e] (he : e ∣ x)
    {W : Finset (ZMod x)} {V : Finset (ZMod e)}
    (hpre : ∀ r : ZMod x, r ∈ W ↔ (r.cast : ZMod e) ∈ V) :
    W.card * e = V.card * x := by
  classical
  let ψ := (ZMod.castHom he (ZMod e)).toAddMonoidHom
  have hψ : Function.Surjective ψ := ZMod.castHom_surjective he
  have hcast (r : ZMod x) : ψ r = r.cast := by simp [ψ]
  have hfiber (j : ZMod e) (hj : j ∈ V) :
      (W.filter fun r => ψ r = j).card = Nat.card ψ.ker := by
    have hset : ((W.filter fun r => ψ r = j : Finset (ZMod x)) : Set (ZMod x)) =
        ψ ⁻¹' {j} := by
      ext r
      simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨And.right, fun h => ⟨(hpre r).mpr (by simpa only [← hcast, h] using hj), h⟩⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((Set.equivOfEq hset).trans (AddMonoidHom.fiberEquivKerOfSurjective hψ j))
  have hmaps : (W : Set (ZMod x)).MapsTo ψ V := by
    intro r hr
    rw [Finset.mem_coe, hcast]
    exact (hpre r).mp hr
  have hsum : W.card = V.card * Nat.card ψ.ker := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      nsmul_eq_mul]
    rfl
  have hindex' : Nat.card ψ.ker * Fintype.card (ZMod e) = Fintype.card (ZMod x) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← ψ.ker.card_mul_index,
      AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective ψ hψ, AddSubgroup.card_top]
  have hindex : Nat.card ψ.ker * e = x := by simpa only [ZMod.card] using hindex'
  rw [hsum, Nat.mul_assoc, hindex]

/-- Trial division certifies a prime. -/
theorem prime_of_primeB {d : ℕ} (h : primeB d = true) : d.Prime := by
  simp only [primeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1] at h
  refine Nat.prime_def_lt'.mpr ⟨h.1, fun m hm hmd hdvd => ?_⟩
  have hm' := h.2 m ⟨hm, by omega⟩
  rw [Nat.mod_eq_zero_of_dvd hdvd] at hm'
  exact absurd hm' (by decide)

private theorem foldr_min_le {g : ℕ → ℕ} {d : ℕ} :
    ∀ {l : List ℕ}, d ∈ l → ∀ m, l.foldr (fun d m => Nat.min (g d) m) m ≤ g d
  | _ :: l, hd, m => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (foldr_min_le hd m)

/-- **The projected Kneser count.** For `2 ≤ h ≤ 7`, the reduced word
`(h - ⌊h/2⌋) Q + ⌊h/2⌋ (Q - {θ})` has at least `deletedCount e |Q| h` residues. -/
theorem deleted_card {e : ℕ} [NeZero e] {Q : Finset (ZMod e)} {θ b : ZMod e} (hθ : θ ∈ Q)
    (hQ₀ : 0 ∈ Q) (hj : 2 ≤ Q.card) (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (haper : Aperiodic (sumFinset (fun _ : Fin 7 => Q))) {h : ℕ} (hh : 2 ≤ h) (hh' : h ≤ 7) :
    deletedCount e Q.card h ≤
      (sumFinset (fun _ : Fin (h - h / 2) => Q) +
        sumFinset (fun _ : Fin (h / 2) => Q.erase θ)).card := by
  classical
  set k := h / 2 with hk
  set j := Q.card with hjdef
  set Q' := Q.erase θ with hQ'
  have hk₁ : 1 ≤ k := by omega
  have hk₃ : k ≤ 3 := by omega
  have hk₄ : h - k ≤ 4 := by omega
  have hQ'card : Q'.card = j - 1 := Finset.card_erase_of_mem hθ
  have hQ'ne : Q'.Nonempty := by
    rw [← Finset.card_pos, hQ'card]
    omega
  have hQ'Q : Q' ⊆ Q := Finset.erase_subset θ Q
  have hQne : Q.Nonempty := ⟨0, hQ₀⟩
  let A : Fin ((h - k) + k) → Finset (ZMod e) := Fin.append (fun _ : Fin (h - k) => Q)
    (fun _ : Fin k => Q')
  let W := (h - k) • Q + k • Q'
  have hAW : sumFinset A = W := by
    rw [sumFinset_append, sumFinset_constant, sumFinset_constant]
  have hseven : sumFinset (fun _ : Fin 7 => Q) = 7 • Q := sumFinset_constant Q 7
  rw [hseven] at hmiss haper
  have hsub (m n : ℕ) (hmn : m ≤ n) : m • Q ⊆ n • Q := Finset.nsmul_subset_nsmul le_rfl hQ₀ hmn
  have hmono (n : ℕ) : n • Q' ⊆ n • Q := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      exact Finset.add_subset_add ih hQ'Q
  -- The rest of the word `4Q + 3Q'` after `W`.
  let R := (4 - (h - k)) • Q + (3 - k) • Q'
  have hWR : W + R = 4 • Q + 3 • Q' := by
    have h₁ : 4 • Q = (h - k) • Q + (4 - (h - k)) • Q := by rw [← add_nsmul]; congr 1; omega
    have h₂ : 3 • Q' = k • Q' + (3 - k) • Q' := by rw [← add_nsmul]; congr 1; omega
    rw [h₁, h₂]
    show ((h - k) • Q + k • Q') + ((4 - (h - k)) • Q + (3 - k) • Q') = _
    abel
  have hfour : 4 • Q + 3 • Q' ⊆ 7 • Q := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    rw [show 7 = 4 + 3 from rfl, add_nsmul]
    exact Finset.mem_add.mpr ⟨y, hy, z, hmono 3 hz, rfl⟩
  have hAne : ∀ i, (A i).Nonempty := by
    intro i
    refine Fin.addCases (motive := fun i => (A i).Nonempty) (fun i => ?_) (fun i => ?_) i
    · simp only [A, Fin.append_left]
      exact ⟨0, hQ₀⟩
    · simp only [A, Fin.append_right]
      exact hQ'ne
  obtain ⟨d, hde, hd, hpre, -, hpartial, -, hsize⟩ :=
    kneserZModQuotient e ((h - k) + k) A (by omega) hAne
  have : NeZero d := ⟨hd.ne'⟩
  let ψ := (ZMod.castHom hde (ZMod d)).toAddMonoidHom
  have hψ (x : ZMod e) : ψ x = (x.cast : ZMod d) := by simp [ψ]
  have himg : (fun i => (A i).image (ZMod.cast : ZMod e → ZMod d)) =
      Fin.append (fun _ : Fin (h - k) => Q.image ψ) (fun _ : Fin k => Q'.image ψ) := by
    funext i
    refine Fin.addCases (motive := fun i => (A i).image (ZMod.cast : ZMod e → ZMod d) =
      Fin.append (fun _ : Fin (h - k) => Q.image ψ) (fun _ : Fin k => Q'.image ψ) i)
      (fun i => ?_) (fun i => ?_) i
    · simp only [A, Fin.append_left]
      exact Finset.image_congr fun x _ => (hψ x).symm
    · simp only [A, Fin.append_right]
      exact Finset.image_congr fun x _ => (hψ x).symm
  have hWimg : W.image ψ = (h - k) • Q.image ψ + k • Q'.image ψ := by
    rw [Finset.image_add, image_nsmul, image_nsmul]
  -- The preimage property of the stabilizer quotient.
  have hsumimg : sumFinset (fun i => (A i).image (ZMod.cast : ZMod e → ZMod d)) = W.image ψ := by
    rw [himg, sumFinset_append, sumFinset_constant, sumFinset_constant, hWimg]
  have hpre' (x : ZMod e) : x ∈ W ↔ ψ x ∈ W.image ψ := by
    rw [hψ, ← hsumimg, ← hAW]
    exact hpre x
  -- A cover of the target by `4Q + 3Q'` in the quotient puts the target in `7Q`.
  have hcover (hb : ψ b ∈ 4 • Q.image ψ + 3 • Q'.image ψ) : b ∈ 7 • Q := by
    have himage : 4 • Q.image ψ + 3 • Q'.image ψ = W.image ψ + R.image ψ := by
      rw [← image_nsmul, ← image_nsmul, ← Finset.image_add, ← Finset.image_add, hWR]
    rw [himage] at hb
    obtain ⟨w, hw, v, hv, hwv⟩ := Finset.mem_add.mp hb
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    have hbr : b - r ∈ W := (hpre' _).mpr (by rw [map_sub, ← hwv, add_sub_cancel_right]; exact hw)
    apply hfour
    rw [← hWR]
    exact Finset.mem_add.mpr ⟨b - r, hbr, r, hr, sub_add_cancel b r⟩
  -- The sizes in the quotient.
  have hcardW : W.card * d = (W.image ψ).card * e :=
    card_cast_preimage hde fun x => by rw [← hψ]; exact hpre' x
  let f := e / d
  have hef : e = f * d := (Nat.div_mul_cancel hde).symm
  have hf : 0 < f := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne e)) hde) hd
  have hmulf (c : ℕ) : c * e = c * f * d := by rw [mul_assoc, ← hef]
  have hWcard : W.card = f * (W.image ψ).card := by
    have : W.card * d = (f * (W.image ψ).card) * d := by
      rw [hcardW, hmulf]
      ring
    exact Nat.eq_of_mul_eq_mul_right hd this
  have hsizeQ : j ≤ (Q.image ψ).card * f := by
    have h₀ := hsize ⟨0, by omega⟩
    have hA0 : A ⟨0, by omega⟩ = Q := by
      simp only [A]
      exact Fin.append_left (fun _ : Fin (h - k) => Q) (fun _ : Fin k => Q') ⟨0, by omega⟩
    rw [hA0, Finset.image_congr fun x _ => (hψ x).symm, hmulf] at h₀
    have : j * d ≤ ((Q.image ψ).card * f) * d := h₀
    exact Nat.le_of_mul_le_mul_right this hd
  have hsizeQ' : j - 1 ≤ (Q'.image ψ).card * f := by
    have h₀ := hsize (Fin.natAdd (h - k) ⟨0, by omega⟩)
    have hA0 : A (Fin.natAdd (h - k) ⟨0, by omega⟩) = Q' := by
      simp only [A]
      exact Fin.append_right (fun _ : Fin (h - k) => Q) (fun _ : Fin k => Q') ⟨0, by omega⟩
    rw [hA0, Finset.image_congr fun x _ => (hψ x).symm, hQ'card, hmulf] at h₀
    have : (j - 1) * d ≤ ((Q'.image ψ).card * f) * d := h₀
    exact Nat.le_of_mul_le_mul_right this hd
  -- The quotient is proper.
  have hd₂ : 2 ≤ d := by
    by_contra! hlt
    obtain rfl : d = 1 := by omega
    apply hmiss
    apply hsub (h - k + k) 7 (by omega)
    have hWne : W.Nonempty := hQne.nsmul.add hQ'ne.nsmul
    obtain ⟨w, hw⟩ := hWne
    have hbW : b ∈ W := (hpre' b).mpr (by
      rw [Subsingleton.elim (ψ b) (ψ w)]
      exact Finset.mem_image_of_mem ψ hw)
    have : W ⊆ (h - k + k) • Q := by
      rw [add_nsmul]
      exact Finset.add_subset_add_left (hmono k)
    exact this hbW
  -- The Kneser bound in the quotient.
  have hkneser : (h - k) * (Q.image ψ).card + k * (Q'.image ψ).card ≤
      (W.image ψ).card + (h - k + k - 1) := by
    have h₀ := (hpartial ((h - k) + k) le_rfl (by omega)).2
    simp only [Fin.castLE_refl] at h₀
    have hsum : ∑ i : Fin (h - k + k), ((A i).image (ZMod.cast : ZMod e → ZMod d)).card =
        (h - k) * (Q.image ψ).card + k * (Q'.image ψ).card := by
      rw [show (fun i => ((A i).image (ZMod.cast : ZMod e → ZMod d)).card) =
        fun i => (Fin.append (fun _ : Fin (h - k) => Q.image ψ)
          (fun _ : Fin k => Q'.image ψ) i).card from funext fun i => by rw [← himg],
        Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
    rw [hsum, hsumimg] at h₀
    exact h₀
  -- The cosets met by `Q` and `Q'`.
  have hS : deletedShort e j d ≤ (Q'.image ψ).card := by
    unfold deletedShort
    apply (Nat.div_le_iff_le_mul_add_pred hf).mpr
    rw [show e / d = f from rfl, mul_comm f]
    have := hsizeQ'
    omega
  have hS₁ : 1 ≤ deletedShort e j d := by
    unfold deletedShort
    exact (Nat.le_div_iff_mul_le hf).mpr (by rw [show e / d = f from rfl]; omega)
  have hF₀ : (j + e / d - 1) / (e / d) ≤ (Q.image ψ).card := by
    apply (Nat.div_le_iff_le_mul_add_pred hf).mpr
    rw [show e / d = f from rfl, mul_comm f]
    have := hsizeQ
    omega
  have hQ'img : Q'.image ψ ⊆ Q.image ψ := Finset.image_subset_image hQ'Q
  -- When the sevenfold sums meet every coset, `Q` meets one more coset than `Q'`.
  have hwide (hw : deletedWide e j d = true) : (Q'.image ψ).card + 1 ≤ (Q.image ψ).card := by
    simp only [deletedWide, Bool.and_eq_true, Nat.blt_eq] at hw
    by_contra! hle
    have heq : Q'.image ψ = Q.image ψ :=
      Finset.eq_of_subset_of_card_le hQ'img (by omega)
    apply hmiss
    apply hcover
    rw [heq, ← add_nsmul, ← image_nsmul]
    -- The image of `7Q` is the whole quotient.
    have hfull : (7 • Q).image ψ = Finset.univ := by
      by_contra! hne
      obtain ⟨c, hc⟩ : ∃ c, c ∉ (7 • Q).image ψ := by
        by_contra! hall
        exact hne (Finset.eq_univ_of_forall hall)
      have hlt : ((7 • Q).image ψ).card < d := by
        simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hc
      let V := (7 • Q).image ψ
      let P := Finset.univ.filter fun x : ZMod e => ψ x ∈ V
      have hP : P.card * d = V.card * e :=
        card_cast_preimage hde fun x => by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hψ]
      have hsevenP : 7 • Q ⊆ P := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_image_of_mem ψ hx⟩
      have hseven7 : 7 * j ≤ (7 • Q).card + 6 := by
        have h₀ := sum_card_le_of_aperiodic (k := 7) (by decide) (fun _ => Q)
          (fun _ => ⟨0, hQ₀⟩) (by rwa [sumFinset_constant])
        simpa [Finset.sum_const, mul_comm, sumFinset_constant] using h₀
      have hPcard := Finset.card_le_card hsevenP
      have : (7 • Q).card * d ≤ (d - 1) * f * d := by
        calc (7 • Q).card * d ≤ P.card * d := Nat.mul_le_mul_right d hPcard
          _ = V.card * e := hP
          _ ≤ (d - 1) * e := Nat.mul_le_mul_right e (Nat.le_sub_one_of_lt hlt)
          _ = (d - 1) * f * d := by rw [hef]; ring
      have h7 : (7 • Q).card ≤ (d - 1) * f := Nat.le_of_mul_le_mul_right this hd
      have hdf : (d - 1) * f + f = e := by
        rw [hef, Nat.sub_one_mul, mul_comm d f]
        have : f ≤ f * d := Nat.le_mul_of_pos_right f hd
        omega
      have hw2 : e < 7 * (j - 1) + 1 + f := hw.2
      omega
    rw [hfull]
    exact Finset.mem_univ _
  -- The listed full count is at most the cosets met by `Q`.
  have hF : deletedFull e j d ≤ (Q.image ψ).card := by
    unfold deletedFull
    cases hw : deletedWide e j d
    · exact hF₀
    · exact Nat.max_le.mpr ⟨hF₀, (Nat.add_le_add_right hS 1).trans (hwide hw)⟩
  have hF₁ : 1 ≤ deletedFull e j d := by
    have : 1 ≤ (j + e / d - 1) / (e / d) :=
      (Nat.le_div_iff_mul_le hf).mpr (by rw [show e / d = f from rfl]; omega)
    unfold deletedFull
    cases deletedWide e j d
    · exact this
    · exact this.trans (Nat.le_max_left _ _)
  -- The skipped prime quotients do not occur.
  have hskip : deletedSkip e j d = false := by
    by_contra! hs
    simp only [Bool.not_eq_false, deletedSkip, Bool.and_eq_true, Nat.ble_eq] at hs
    obtain ⟨⟨hw, hdle⟩, hprime⟩ := hs
    have : Fact d.Prime := ⟨prime_of_primeB hprime⟩
    have hwide' := hwide hw
    let B : Fin 7 → Finset (ZMod d) := ![Q.image ψ, Q.image ψ, Q.image ψ, Q.image ψ,
      Q'.image ψ, Q'.image ψ, Q'.image ψ]
    have hB : sumFinset B = 4 • Q.image ψ + 3 • Q'.image ψ := by
      rw [sumFinset_eq_sum]
      simp only [B, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      simp only [succ_nsmul, zero_nsmul, zero_add]
      abel
    have hcd := cauchyDavenportMulti d 7 B (by norm_num) (fun i => by
      fin_cases i <;> simp [B, hQ'ne, hQne])
    have hsumB : ∑ i, (B i).card = 4 * (Q.image ψ).card + 3 * (Q'.image ψ).card := by
      simp only [B, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      ring
    rw [hsumB, hB] at hcd
    have hfill : d ≤ (4 • Q.image ψ + 3 • Q'.image ψ).card := by
      refine le_trans ?_ hcd
      apply le_min le_rfl
      omega
    have hle : (4 • Q.image ψ + 3 • Q'.image ψ).card ≤ d :=
      (Finset.card_le_univ _).trans_eq (ZMod.card d)
    have huniv : 4 • Q.image ψ + 3 • Q'.image ψ = Finset.univ :=
      Finset.eq_univ_of_card _ ((le_antisymm hle hfill).trans (ZMod.card d).symm)
    exact hmiss (hcover (huniv ▸ Finset.mem_univ _))
  -- The count.
  have hmemd : d ∈ (List.range (e + 1)).filter fun d =>
      Nat.ble 2 d && Nat.beq (e % d) 0 && !deletedSkip e j d := by
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true',
      hskip, and_true]
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne e)) hde), hd₂,
      Nat.beq_eq_true_eq _ _ ▸ Nat.mod_eq_zero_of_dvd hde⟩
  have hbound : deletedBound e j h d ≤ W.card := by
    unfold deletedBound
    rw [hWcard, show e / d = f from rfl, ← hk]
    apply Nat.mul_le_mul_left
    have h₁ := Nat.mul_le_mul_left (h - k) (Nat.sub_le_sub_right hF 1)
    have h₂ := Nat.mul_le_mul_left k (Nat.sub_le_sub_right hS 1)
    have hQc : 1 ≤ (Q.image ψ).card := hF₁.trans hF
    have hQ'c : 1 ≤ (Q'.image ψ).card := hS₁.trans hS
    rw [Nat.mul_sub_one, Nat.mul_sub_one] at h₁ h₂
    have : h - k + k = h := by omega
    rw [this] at hkneser
    rw [Nat.mul_sub_one, Nat.mul_sub_one]
    have hhk : h - k ≤ (h - k) * (Q.image ψ).card := Nat.le_mul_of_pos_right _ hQc
    have hkk : k ≤ k * (Q'.image ψ).card := Nat.le_mul_of_pos_right _ hQ'c
    have hhk' : h - k ≤ (h - k) * deletedFull e j d := Nat.le_mul_of_pos_right _ hF₁
    have hkk' : k ≤ k * deletedShort e j d := Nat.le_mul_of_pos_right _ hS₁
    omega
  rw [sumFinset_constant, sumFinset_constant]
  exact (foldr_min_le hmemd e).trans hbound

end Erdos361.T5b
