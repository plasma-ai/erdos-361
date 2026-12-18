/-
Excerpt of `proofs/Erdos360.erdos_360.R1.H4.R1.H3.lean` from Left to Solve's
open-math-agents at 08673a086d873c7356819d670227d6bc3c7516d8, credited there to
the GitHub account green-notes.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under the Apache 2.0 license as described in ../LICENSE and ../NOTICE.

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import OpenMathAgents.Kneser
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! # Lev's growth theorem for different summands -/

@[expose] public section

namespace OpenMathAgents

section LevThm5

open Finset Classical
open scoped Pointwise

/-- The Cauchy–Davenport bound for `k ≥ 1` nonempty sets of naturals:
`∑ i, |A i| ≤ |A 0 + ⋯ + A (k - 1)| + (k - 1)`. -/
lemma nat_cauchy_davenport_multi (k : ℕ) (hk : 1 ≤ k) (A : Fin k → Finset ℕ)
    (hA : ∀ i, (A i).Nonempty) :
    ∑ i : Fin k, (A i).card ≤ (sumFinset A).card + (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have heq : sumFinset A = {0} + A 0 := rfl
    have h0 : ({0} : Finset ℕ) + A 0 = A 0 := by rw [singleton_add, zero_vadd]
    rw [heq, h0]
    simp
  | succ k hk ih =>
    have ih' := ih (fun i ↦ A i.castSucc) (fun i ↦ hA i.castSucc)
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd
      (sumFinset_nonempty (fun i ↦ A i.castSucc) (fun i ↦ hA i.castSucc)) (hA (Fin.last k))
    have hS : sumFinset A = sumFinset (fun i ↦ A i.castSucc) + A (Fin.last k) := rfl
    rw [← hS] at hcd
    rw [Fin.sum_univ_castSucc]
    have hne : 1 ≤ (sumFinset A).card := card_pos.mpr (sumFinset_nonempty A hA)
    omega

private lemma zmod_subgroup_char (n : ℕ) [NeZero n] (H : AddSubgroup (ZMod n)) :
    let q := (subFin H).card
    let d := n / q
    0 < q ∧ q ∣ n ∧ 0 < d ∧ d * q = n ∧ (∀ x : ℕ, (x : ZMod n) ∈ H ↔ d ∣ x) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have htop : (subFin (⊤ : AddSubgroup (ZMod n))).card = n := by
    have heq : subFin (⊤ : AddSubgroup (ZMod n)) = (Finset.univ : Finset (ZMod n)) := by
      ext x; simp
    rw [heq, Finset.card_univ, ZMod.card n]
  have hq_pos : 0 < (subFin H).card := card_pos.mpr (subFin_nonempty H)
  have hq_dvd : (subFin H).card ∣ n := by
    simpa [htop] using card_subFin_dvd_of_le (le_top : H ≤ ⊤)
  have hd_pos : 0 < n / (subFin H).card := Nat.div_pos (Nat.le_of_dvd hn hq_dvd) hq_pos
  have hmul : (n / (subFin H).card) * (subFin H).card = n := Nat.div_mul_cancel hq_dvd
  let P : ℕ → Prop := fun k ↦ 0 < k ∧ (k : ZMod n) ∈ H
  have hex : ∃ k, P k := ⟨n, hn, by simp⟩
  let d' := Nat.find hex
  have hd' : P d' := Nat.find_spec hex
  have hd'_iff : ∀ x : ℕ, (x : ZMod n) ∈ H ↔ d' ∣ x := by
    intro x
    constructor
    · intro hx
      by_contra hnd
      have hr_pos : 0 < x % d' := Nat.pos_of_ne_zero fun h0 ↦ hnd (Nat.dvd_of_mod_eq_zero h0)
      have hr_lt : x % d' < d' := Nat.mod_lt x hd'.1
      have hcast : ((x % d' : ℕ) : ZMod n) = (x : ZMod n) - (x / d') • (d' : ZMod n) := by
        have hdiv : d' * (x / d') + x % d' = x := Nat.div_add_mod x d'
        have hc : ((d' * (x / d') + x % d' : ℕ) : ZMod n) = (x : ZMod n) := congrArg Nat.cast hdiv
        push_cast at hc
        rw [mul_comm, ← nsmul_eq_mul] at hc
        exact eq_sub_of_add_eq' hc
      have hmem : P (x % d') := ⟨hr_pos, hcast ▸ H.sub_mem hx (H.nsmul_mem hd'.2 (x / d'))⟩
      exact Nat.find_min hex hr_lt hmem
    · rintro ⟨c, rfl⟩
      push_cast
      rw [mul_comm, ← nsmul_eq_mul]
      exact H.nsmul_mem hd'.2 c
  have hd'_dvd : d' ∣ n := (hd'_iff n).mp (by simp)
  have hcard_eq : (subFin H).card = n / d' := by
    have hbij : (subFin H).card = (Finset.univ : Finset (Fin (n / d'))).card := by
      refine (Finset.card_bij (fun (j : Fin (n / d')) _ ↦ ((j.val * d' : ℕ) : ZMod n))
        ?_ ?_ ?_).symm
      · intro j _
        rw [mem_subFin]
        exact (hd'_iff _).mpr ⟨j.val, mul_comm _ _⟩
      · intro a _ b _ hab
        have hmul' : n / d' * d' = n := Nat.div_mul_cancel hd'_dvd
        have ha_lt : a.val * d' < n := by have := a.isLt; nlinarith
        have hb_lt : b.val * d' < n := by have := b.isLt; nlinarith
        have hv := congrArg ZMod.val hab
        rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd'.1 hv)
      · intro z hz
        rw [mem_subFin] at hz
        have hdz : d' ∣ z.val := (hd'_iff z.val).mp (by simpa [ZMod.natCast_zmod_val] using hz)
        have hm_lt : z.val / d' < n / d' := by
          have hmul' : n / d' * d' = n := Nat.div_mul_cancel hd'_dvd
          have hz_lt : z.val < n := ZMod.val_lt z
          have hdiv' : z.val / d' * d' = z.val := Nat.div_mul_cancel hdz
          nlinarith
        refine ⟨⟨z.val / d', hm_lt⟩, mem_univ _, ?_⟩
        dsimp
        rw [Nat.div_mul_cancel hdz, ZMod.natCast_zmod_val]
    simpa using hbij
  have hmul' : d' * (subFin H).card = n := by
    rw [hcard_eq]
    exact Nat.mul_div_cancel' hd'_dvd
  have hd_eq : d' = n / (subFin H).card :=
    Nat.eq_of_mul_eq_mul_right hq_pos (hmul'.trans hmul.symm)
  refine ⟨hq_pos, hq_dvd, hd_pos, hmul, fun x ↦ hd_eq ▸ hd'_iff x⟩

private lemma zmod_val_cast_nat {l d : ℕ} (hd_dvd : d ∣ l) (x : ℕ) :
    (((x : ZMod l).val : ℕ) : ZMod d) = (x : ZMod d) := by
  rw [ZMod.val_natCast]
  have h1 : (l * (x / l) + x % l : ℕ) = x := Nat.div_add_mod x l
  have h2 := congrArg (Nat.cast : ℕ → ZMod d) h1
  push_cast at h2
  have hl0 : (l : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff l d).mpr hd_dvd
  rw [hl0, zero_mul, zero_add] at h2
  exact h2

private lemma zmod_val_eq_iff_sub_mem {l d : ℕ} (hl : 0 < l) (_hd_dvd : d ∣ l)
    {H : AddSubgroup (ZMod l)} (hH : ∀ x : ℕ, (x : ZMod l) ∈ H ↔ d ∣ x)
    (z₁ z₂ : ZMod l) :
    ((z₁.val : ℕ) : ZMod d) = ((z₂.val : ℕ) : ZMod d) ↔ z₁ - z₂ ∈ H := by
  have : NeZero l := ⟨Nat.ne_of_gt hl⟩
  have hswap : ∀ a b : ZMod l, a.val ≤ b.val →
      ((((a.val : ℕ) : ZMod d) = ((b.val : ℕ) : ZMod d)) ↔ b - a ∈ H) := by
    intro a b hab
    have hsub_l : ((b.val - a.val : ℕ) : ZMod l) = b - a := by
      rw [Nat.cast_sub hab, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hsub_d :
        ((b.val - a.val : ℕ) : ZMod d) = ((b.val : ℕ) : ZMod d) - ((a.val : ℕ) : ZMod d) :=
      Nat.cast_sub hab
    rw [← hsub_l, hH (b.val - a.val), ← ZMod.natCast_eq_zero_iff, hsub_d, sub_eq_zero]
    exact eq_comm
  rcases le_total z₁.val z₂.val with h | h
  · rw [hswap z₁ z₂ h]
    constructor
    · intro hm; simpa using H.neg_mem hm
    · intro hm; simpa using H.neg_mem hm
  · exact eq_comm.trans (hswap z₂ z₁ h)

private lemma zmod_card_image_erase {l : ℕ} (hl : 0 < l) {A : Finset ℕ}
    (h0 : 0 ∈ A) (hle : ∀ x ∈ A, x ≤ l) :
    (A.image (Nat.cast : ℕ → ZMod l)).card = (A.erase l).card := by
  have heq : A.image (Nat.cast : ℕ → ZMod l) = (A.erase l).image (Nat.cast : ℕ → ZMod l) := by
    ext z
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxl : x = l
      · subst hxl
        exact ⟨0, ⟨hl.ne, h0⟩, by simp⟩
      · exact ⟨x, ⟨hxl, hx⟩, rfl⟩
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod l) (A.erase l) := by
    intro x hx y hy hxy
    rw [mem_coe, mem_erase] at hx hy
    have hx_lt : x < l := lt_of_le_of_ne (hle x hx.2) hx.1
    have hy_lt : y < l := lt_of_le_of_ne (hle y hy.2) hy.1
    have hv := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hv
  rw [heq, card_image_of_injOn hinj]

private lemma fiber_card_add_one_le {l : ℕ} (hl : 0 < l) (B Alast : Finset ℕ)
    (h0 : 0 ∈ Alast) (hl_mem : l ∈ Alast)
    (z : ZMod l) (hz : z ∈ (B + Alast).image (Nat.cast : ℕ → ZMod l)) :
    (B.filter (fun x : ℕ ↦ (x : ZMod l) = z)).card + 1 ≤
      ((B + Alast).filter (fun x : ℕ ↦ (x : ZMod l) = z)).card := by
  let Bz := B.filter (fun x : ℕ ↦ (x : ZMod l) = z)
  let Sz := (B + Alast).filter (fun x : ℕ ↦ (x : ZMod l) = z)
  have hsub : Bz ⊆ Sz := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_add.mpr ⟨x, hx.1, 0, h0, add_zero x⟩, hx.2⟩
  by_cases hBz : Bz.Nonempty
  · let bm := Bz.max' hBz
    have hbm_mem : bm ∈ Bz := max'_mem Bz hBz
    have hbm_B : bm ∈ B := (mem_filter.mp hbm_mem).1
    have hbm_z : (bm : ZMod l) = z := (mem_filter.mp hbm_mem).2
    have hbm_Sz : bm + l ∈ Sz := by
      rw [mem_filter]
      refine ⟨mem_add.mpr ⟨bm, hbm_B, l, hl_mem, rfl⟩, ?_⟩
      simp [hbm_z]
    have hbm_nmem : bm + l ∉ Bz := by
      intro hmem
      have hle := le_max' Bz (bm + l) hmem
      omega
    have hins : insert (bm + l) Bz ⊆ Sz := insert_subset_iff.mpr ⟨hbm_Sz, hsub⟩
    have hle := card_le_card hins
    rw [card_insert_of_notMem hbm_nmem] at hle
    exact hle
  · rw [not_nonempty_iff_eq_empty] at hBz
    have hBz0 : Bz.card = 0 := by rw [hBz, card_empty]
    obtain ⟨s, hs, hsz⟩ := mem_image.mp hz
    have hpos : 0 < Sz.card := card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, hsz⟩⟩
    change Bz.card + 1 ≤ Sz.card
    omega

private lemma card_image_quot_eq_card_image {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : α → γ) (hfg : ∀ a b, f a = f b ↔ g a = g b) (U : Finset α) :
    (U.image f).card = (U.image g).card := by
  induction U using Finset.induction with
  | empty => simp
  | @insert a s _ ih =>
    rw [image_insert, image_insert]
    have heq : f a ∈ s.image f ↔ g a ∈ s.image g := by
      simp only [mem_image]
      constructor
      · rintro ⟨b, hb, hab⟩; exact ⟨b, hb, (hfg b a).mp hab⟩
      · rintro ⟨b, hb, hab⟩; exact ⟨b, hb, (hfg b a).mpr hab⟩
    by_cases hf : f a ∈ s.image f
    · rw [insert_eq_of_mem hf, insert_eq_of_mem (heq.mp hf), ih]
    · rw [card_insert_of_notMem hf, card_insert_of_notMem (mt heq.mpr hf), ih]

/-- **Lev's growth theorem** for different summands (Lev, *Consecutive integers in
high-multiplicity sumsets*, arXiv:0806.4580, Theorem 5; Lev 1997, Theorem 1), for sets normalized
to `0 ∈ A i ⊆ [0, l]`. If the last set contains `l` and its elements have no common divisor
above `1`, then with `B` the sum of the first `k'` sets and `S` the sum of all `k' + 1`,
`|B| + min l (∑ i, |A i \ {l}| - k') ≤ |S|`. -/
lemma lev_thm5 (k' : ℕ) (hk' : 1 ≤ k') (l : ℕ) (hl : 0 < l)
    (A : Fin (k' + 1) → Finset ℕ)
    (h0 : ∀ i, 0 ∈ A i)
    (hle : ∀ i, ∀ x ∈ A i, x ≤ l)
    (hl_mem : l ∈ A (Fin.last k'))
    (hcop : ∀ d : ℕ, 1 < d → ¬ ∀ x ∈ A (Fin.last k'), d ∣ x) :
    let B := sumFinset (fun i : Fin k' ↦ A i.castSucc)
    let S := sumFinset A
    B.card + min l (∑ i : Fin (k' + 1), ((A i).erase l).card - k') ≤ S.card := by
  intro B S
  have : NeZero l := ⟨Nat.ne_of_gt hl⟩
  let φl : ℕ →+ ZMod l := Nat.castAddMonoidHom (ZMod l)
  let C : Fin (k' + 1) → Finset (ZMod l) := fun i ↦ (A i).image φl
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ ⟨0, mem_image.mpr ⟨0, h0 i, by simp⟩⟩
  have hC_card : ∀ i, (C i).card = ((A i).erase l).card :=
    fun i ↦ zmod_card_image_erase hl (h0 i) (hle i)
  have hS_eq : S = B + A (Fin.last k') := rfl
  have hCS : sumFinset C = S.image φl := (image_sumFinset φl A).symm
  have hfib_sum : B.card + (S.image φl).card ≤ S.card := by
    have hB_sub : B ⊆ S := by
      intro b hb
      rw [hS_eq]
      exact mem_add.mpr ⟨b, hb, 0, h0 (Fin.last k'), add_zero b⟩
    have hB_im : B.image φl ⊆ S.image φl := image_subset_image hB_sub
    rw [Finset.card_eq_sum_card_fiberwise (f := ⇑φl) (t := S.image φl)
      (fun x hx ↦ hB_im (mem_image_of_mem φl hx))]
    rw [Finset.card_eq_sum_card_fiberwise (f := ⇑φl) (t := S.image φl)
      (fun x hx ↦ mem_image_of_mem φl hx)]
    have hadd_sum :
        (∑ z ∈ S.image φl, (B.filter (fun x ↦ φl x = z)).card) + (S.image φl).card =
          ∑ z ∈ S.image φl, ((B.filter (fun x ↦ φl x = z)).card + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hadd_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    exact fiber_card_add_one_le hl B (A (Fin.last k')) (h0 (Fin.last k')) hl_mem z hz
  let H := addStab (sumFinset C)
  obtain ⟨hq_pos, hq_dvd, hd_pos, hmul, hH_iff⟩ := zmod_subgroup_char l H
  let q := (subFin H).card
  let d := l / q
  change 0 < q at hq_pos
  change q ∣ l at hq_dvd
  change 0 < d at hd_pos
  change d * q = l at hmul
  change ∀ x : ℕ, (x : ZMod l) ∈ H ↔ d ∣ x at hH_iff
  by_cases hd1 : d = 1
  · have hq_eq : q = l := by rw [hd1, one_mul] at hmul; exact hmul
    obtain ⟨z0, hz0⟩ := sumFinset_nonempty C hC_ne
    have hcos_sub : z0 +ᵥ subFin H ⊆ sumFinset C := by
      intro y hy
      obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hy
      rw [mem_subFin] at hh
      have hst : h +ᵥ sumFinset C = sumFinset C := hh
      rw [← hst, mem_vadd_finset]
      exact ⟨z0, hz0, add_comm h z0⟩
    have hlen : l ≤ (sumFinset C).card := by
      have h1 := card_le_card hcos_sub
      rw [card_vadd_finset] at h1
      change q ≤ (sumFinset C).card at h1
      omega
    rw [hCS] at hlen
    have : min l (∑ i : Fin (k' + 1), ((A i).erase l).card - k') ≤ l := min_le_left _ _
    omega
  · by_cases hq1 : q = 1
    · have hH_eq : subFin H = {(0 : ZMod l)} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨zero_mem_subFin H, fun x hx ↦ ?_⟩
        obtain ⟨a, ha⟩ := card_eq_one.mp hq1
        have hx0 := mem_singleton.mp (ha ▸ hx)
        have h00 := mem_singleton.mp (ha ▸ zero_mem_subFin H)
        exact hx0.trans h00.symm
      have hk_multi := kneser_multi (k' + 1) (by omega) C hC_ne
      change ∑ i : Fin (k' + 1), (C i + subFin H).card ≤
        (sumFinset C).card + (k' + 1 - 1) * q at hk_multi
      have hadd0 : ∀ i, C i + subFin H = C i := fun i ↦ by
        rw [hH_eq]
        ext z; simp [mem_add]
      simp only [hadd0, hq1, mul_one, Nat.add_sub_cancel] at hk_multi
      have hsum_eq : ∑ i : Fin (k' + 1), (C i).card = ∑ i : Fin (k' + 1), ((A i).erase l).card :=
        Finset.sum_congr rfl fun i _ ↦ hC_card i
      rw [hsum_eq, hCS] at hk_multi
      have : min l (∑ i : Fin (k' + 1), ((A i).erase l).card - k') ≤
          ∑ i : Fin (k' + 1), ((A i).erase l).card - k' := min_le_right _ _
      omega
    · have hd_gt1 : 1 < d := by omega
      have hq_gt1 : 1 < q := by omega
      have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
      let φd : ℕ →+ ZMod d := Nat.castAddMonoidHom (ZMod d)
      let πld : ZMod l → ZMod d := fun z ↦ (z.val : ZMod d)
      have hd_dvd : d ∣ l := ⟨q, mul_comm q d ▸ hmul.symm⟩
      have hπ_comp : ∀ x : ℕ, πld (φl x) = φd x := fun x ↦ zmod_val_cast_nat hd_dvd x
      have hπ_iff : ∀ z₁ z₂ : ZMod l,
          QuotientAddGroup.mk' H z₁ = QuotientAddGroup.mk' H z₂ ↔ πld z₁ = πld z₂ := by
        intro z₁ z₂
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]
        exact (zmod_val_eq_iff_sub_mem hl hd_dvd hH_iff z₁ z₂).symm
      let R := S.image φd
      let R_B := B.image φd
      have hR_im : R = (sumFinset C).image πld := by
        rw [hCS, image_image]
        ext r
        simp [R, Function.comp_apply, hπ_comp]
      have hCS_card : (sumFinset C).card = R.card * q := by
        rw [card_of_le_addStab (le_refl H), hR_im]
        congr 1
        exact card_image_quot_eq_card_image (QuotientAddGroup.mk' H) πld hπ_iff (sumFinset C)
      have hR_ne_univ : R ≠ Finset.univ := by
        intro huniv
        have hRc : R.card = d := by rw [huniv, card_univ, ZMod.card d]
        have hCSc : (sumFinset C).card = l := by rw [hCS_card, hRc, hmul]
        have hCS_univ : sumFinset C = Finset.univ :=
          Finset.eq_univ_of_card (sumFinset C) (by rw [hCSc, ZMod.card l])
        have hH_top : H = ⊤ := by
          ext z
          simp only [AddSubgroup.mem_top, iff_true]
          rw [mem_addStab_iff, hCS_univ]
          ext w; simp
        have hql : q = l := by
          have := congrArg (fun K ↦ (subFin K).card) hH_top
          rw [show (subFin (⊤ : AddSubgroup (ZMod l))).card = l from by
            have : subFin (⊤ : AddSubgroup (ZMod l)) = Finset.univ := by ext x; simp
            rw [this, card_univ, ZMod.card l]] at this
          exact this
        rw [hql] at hmul
        have : d = 1 := by nlinarith
        exact hd1 this
      have hRB_sub : R_B ⊆ R := by
        intro r hr
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
        refine mem_image.mpr ⟨b + 0, ?_, by simp⟩
        rw [hS_eq]
        exact mem_add.mpr ⟨b, hb, 0, h0 (Fin.last k'), rfl⟩
      have hRB_ne : R_B ≠ R := by
        intro hRB_eq
        let HR := addStab R_B
        have hlast_stab : ∀ x ∈ A (Fin.last k'), φd x ∈ HR := by
          intro x hx
          rw [mem_addStab_iff]
          refine eq_of_subset_of_card_le (fun y hy ↦ ?_) (card_vadd_finset _ _).ge
          obtain ⟨r, hr, rfl⟩ := mem_vadd_finset.mp hy
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
          rw [hRB_eq]
          refine mem_image.mpr ⟨b + x, ?_, ?_⟩
          · rw [hS_eq]; exact mem_add.mpr ⟨b, hb, x, hx, rfl⟩
          · simp [φd, vadd_eq_add, add_comm]
        obtain ⟨hq'_pos, hq'_dvd, hd'_pos, hmul', hHR_iff⟩ := zmod_subgroup_char d HR
        have hd'_gt1 : 1 < d / (subFin HR).card := by
          by_contra hd'_le
          have hd'_eq1 : d / (subFin HR).card = 1 := by omega
          rw [hd'_eq1, one_mul] at hmul'
          have hHR_top : HR = ⊤ := by
            ext z
            simp only [AddSubgroup.mem_top, iff_true]
            have hz_sub : (subFin HR).card = d := hmul'
            have huniv : subFin HR = Finset.univ :=
              Finset.eq_univ_of_card (subFin HR) (by rw [hz_sub, ZMod.card d])
            have hz_mem : z ∈ subFin HR := huniv ▸ mem_univ z
            exact (mem_subFin HR z).mp hz_mem
          have hRB_univ : R_B = Finset.univ := by
            refine eq_univ_iff_forall.mpr fun z ↦ ?_
            have hz_stab : z ∈ HR := hHR_top ▸ AddSubgroup.mem_top z
            have h0_RB : (0 : ZMod d) ∈ R_B := mem_image.mpr ⟨(0 : ℕ), ?_, by simp⟩
            swap
            · exact (mem_sumFinset_iff (fun i ↦ A i.castSucc) (0 : ℕ)).mpr
                ⟨fun _ ↦ 0, fun i ↦ h0 i.castSucc, by simp⟩
            have hst : z +ᵥ R_B = R_B := hz_stab
            rw [← hst, mem_vadd_finset]
            exact ⟨0, h0_RB, add_zero z⟩
          exact hR_ne_univ (hRB_eq ▸ hRB_univ)
        apply hcop (d / (subFin HR).card) hd'_gt1
        intro x hx
        exact (hHR_iff x).mp (hlast_stab x hx)
      have hRB_ssub : R_B ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨hRB_sub, hRB_ne⟩
      obtain ⟨r0, hr0_R, hr0_RB⟩ := Finset.exists_of_ssubset hRB_ssub
      obtain ⟨s0, hs0_S, hs0_eq⟩ := mem_image.mp hr0_R
      obtain ⟨f, hf_mem, hf_sum⟩ := (mem_sumFinset_iff A s0).mp hs0_S
      let A_sub : Fin (k' + 1) → Finset ℕ := fun i ↦ (A i).filter (fun x ↦ φd x = φd (f i))
      have hAsub_ne : ∀ i, (A_sub i).Nonempty :=
        fun i ↦ ⟨f i, mem_filter.mpr ⟨hf_mem i, rfl⟩⟩
      have hAsub_sub : sumFinset A_sub ⊆ S.filter (fun s ↦ φd s = r0) := by
        intro s hs
        obtain ⟨g, hg_mem, rfl⟩ := (mem_sumFinset_iff A_sub s).mp hs
        rw [mem_filter]
        refine ⟨(mem_sumFinset_iff A _).mpr ⟨g, fun i ↦ (mem_filter.mp (hg_mem i)).1, rfl⟩, ?_⟩
        rw [map_sum]
        have hcongr : ∑ i : Fin (k' + 1), φd (g i) = ∑ i : Fin (k' + 1), φd (f i) :=
          Finset.sum_congr rfl fun i _ ↦ (mem_filter.mp (hg_mem i)).2
        rw [hcongr, ← map_sum, hf_sum, hs0_eq]
      have hcd := nat_cauchy_davenport_multi (k' + 1) (by omega) A_sub hAsub_ne
      simp only [Nat.add_sub_cancel] at hcd
      have hr0_ineq : ∑ i : Fin (k' + 1), (A_sub i).card ≤
          (S.filter (fun s ↦ φd s = r0)).card + k' :=
        le_trans hcd (Nat.add_le_add_right (card_le_card hAsub_sub) k')
      have hr0_B : (B.filter (fun b ↦ φd b = r0)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro b hb hbd
        apply hr0_RB
        exact mem_image.mpr ⟨b, hb, hbd⟩
      have hfib_diff : ∀ r ∈ R.erase r0,
          (B.filter (fun b ↦ φd b = r)).card + q ≤ (S.filter (fun s ↦ φd s = r)).card := by
        intro r hr
        have hr_R : r ∈ R := (mem_erase.mp hr).2
        let Zr := (sumFinset C).filter (fun z ↦ πld z = r)
        have hZr_card : Zr.card = q := by
          obtain ⟨z0, hz0_CS, hz0_eq⟩ := mem_image.mp (hR_im ▸ hr_R)
          have hZr_eq : Zr = z0 +ᵥ subFin H := by
            ext z
            simp only [Zr, mem_filter, mem_vadd_finset, mem_subFin]
            constructor
            · rintro ⟨_, hzr⟩
              have hd_mem : z - z0 ∈ H :=
                (zmod_val_eq_iff_sub_mem hl hd_dvd hH_iff z z0).mp (hzr.trans hz0_eq.symm)
              exact ⟨z - z0, hd_mem, by simp⟩
            · rintro ⟨h, hh, rfl⟩
              refine ⟨?_, ?_⟩
              · have hst : h +ᵥ sumFinset C = sumFinset C := hh
                rw [← hst, mem_vadd_finset]
                exact ⟨z0, hz0_CS, add_comm h z0⟩
              · have hm : (z0 +ᵥ h) - z0 ∈ H := by simpa [vadd_eq_add] using hh
                exact ((zmod_val_eq_iff_sub_mem hl hd_dvd hH_iff (z0 +ᵥ h) z0).mpr hm).trans hz0_eq
          rw [hZr_eq, card_vadd_finset]
        have hS_r : (S.filter (fun s ↦ φd s = r)).card =
            ∑ z ∈ Zr, (S.filter (fun s ↦ φl s = z)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := fun s ↦ φl s) (t := Zr) ?_]
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            congr 1; ext s
            simp only [mem_filter]
            have hzr := (mem_filter.mp hz).2
            constructor
            · rintro ⟨⟨_, _⟩, hsz⟩; exact ⟨‹_›, hsz⟩
            · rintro ⟨hsS, hsz⟩
              refine ⟨⟨hsS, ?_⟩, hsz⟩
              rw [← hπ_comp, hsz, hzr]
          · intro s hs
            simp only [Zr, mem_coe, mem_filter] at hs ⊢
            refine ⟨hCS ▸ mem_image_of_mem φl hs.1, ?_⟩
            rw [hπ_comp]; exact hs.2
        have hB_r : (B.filter (fun b ↦ φd b = r)).card =
            ∑ z ∈ Zr, (B.filter (fun b ↦ φl b = z)).card := by
          have hB_maps : ∀ b ∈ B.filter (fun b ↦ φd b = r), φl b ∈ Zr := by
            intro b hb
            simp only [Zr, mem_filter] at hb ⊢
            have hbS : b ∈ S := by
              rw [hS_eq]; exact mem_add.mpr ⟨b, hb.1, 0, h0 (Fin.last k'), add_zero b⟩
            refine ⟨hCS ▸ mem_image_of_mem φl hbS, ?_⟩
            rw [hπ_comp]; exact hb.2
          rw [Finset.card_eq_sum_card_fiberwise (f := fun b ↦ φl b) (t := Zr) hB_maps]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          congr 1; ext b
          simp only [mem_filter]
          have hzr := (mem_filter.mp hz).2
          constructor
          · rintro ⟨⟨_, _⟩, hbz⟩; exact ⟨‹_›, hbz⟩
          · rintro ⟨hbB, hbz⟩
            refine ⟨⟨hbB, ?_⟩, hbz⟩
            rw [← hπ_comp, hbz, hzr]
        rw [hB_r, hS_r, ← hZr_card]
        have hsum_add : (∑ z ∈ Zr, (B.filter (fun b ↦ φl b = z)).card) + Zr.card =
            ∑ z ∈ Zr, ((B.filter (fun b ↦ φl b = z)).card + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hsum_add]
        refine Finset.sum_le_sum fun z hz ↦ ?_
        have hz_im : z ∈ S.image φl := hCS ▸ (mem_filter.mp hz).1
        exact fiber_card_add_one_le hl B (A (Fin.last k')) (h0 (Fin.last k')) hl_mem z hz_im
      have hS_decomp : S.card = ∑ r ∈ R, (S.filter (fun s ↦ φd s = r)).card :=
        Finset.card_eq_sum_card_fiberwise (f := ⇑φd) (t := R) (fun _ hx ↦ mem_image_of_mem φd hx)
      have hB_decomp : B.card = ∑ r ∈ R, (B.filter (fun b ↦ φd b = r)).card :=
        Finset.card_eq_sum_card_fiberwise (f := ⇑φd) (t := R)
          (fun _ hx ↦ hRB_sub (mem_image_of_mem φd hx))
      have hSB_sum :
          B.card + (R.card - 1) * q + ∑ i : Fin (k' + 1), (A_sub i).card ≤ S.card + k' := by
        rw [← Finset.add_sum_erase R _ hr0_R] at hS_decomp
        rw [← Finset.add_sum_erase R _ hr0_R, hr0_B, zero_add] at hB_decomp
        rw [hS_decomp, hB_decomp]
        have hrest : (∑ r ∈ R.erase r0, (B.filter (fun b ↦ φd b = r)).card) + (R.card - 1) * q ≤
            ∑ r ∈ R.erase r0, (S.filter (fun s ↦ φd s = r)).card := by
          have hcard_erase : (R.erase r0).card = R.card - 1 := card_erase_of_mem hr0_R
          have hsum_q : (∑ r ∈ R.erase r0, (B.filter (fun b ↦ φd b = r)).card) + (R.card - 1) * q =
              ∑ r ∈ R.erase r0, ((B.filter (fun b ↦ φd b = r)).card + q) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard_erase]
          rw [hsum_q]
          exact Finset.sum_le_sum hfib_diff
        omega
      have hCi_bound : ∀ i : Fin (k' + 1),
          (C i).card + q ≤ (A_sub i).card + (C i + subFin H).card := by
        intro i
        let wi := φd (f i)
        let Wi := (C i).image πld
        have hwi_mem : wi ∈ Wi :=
          mem_image.mpr ⟨φl (f i), mem_image_of_mem φl (hf_mem i), hπ_comp (f i)⟩
        have hWi_pos : 1 ≤ Wi.card := card_pos.mpr ⟨wi, hwi_mem⟩
        have hCiH_card : (C i + subFin H).card = Wi.card * q := by
          rw [card_add_subFin (C i) H]
          congr 1
          exact card_image_quot_eq_card_image (QuotientAddGroup.mk' H) πld hπ_iff (C i)
        have hCi_decomp : (C i).card = ∑ w ∈ Wi, ((C i).filter (fun z ↦ πld z = w)).card :=
          Finset.card_eq_sum_card_fiberwise (f := πld) (t := Wi)
            (fun _ hz ↦ mem_image_of_mem πld hz)
        have hfib_le_q : ∀ w ∈ Wi.erase wi, ((C i).filter (fun z ↦ πld z = w)).card ≤ q := by
          intro w hw
          obtain ⟨z0, hz0_Ci, hz0_eq⟩ := mem_image.mp (mem_erase.mp hw).2
          have hsub : (C i).filter (fun z ↦ πld z = w) ⊆ z0 +ᵥ subFin H := by
            intro z hz
            have hzw : πld z = w := (mem_filter.mp hz).2
            rw [mem_vadd_finset]
            simp only [mem_subFin]
            exact ⟨z - z0,
              (zmod_val_eq_iff_sub_mem hl hd_dvd hH_iff z z0).mp (hzw.trans hz0_eq.symm), by simp⟩
          simpa [card_vadd_finset] using card_le_card hsub
        have hfib_wi : ((C i).filter (fun z ↦ πld z = wi)).card ≤ (A_sub i).card := by
          have hsub : (C i).filter (fun z ↦ πld z = wi) ⊆ (A_sub i).image φl := by
            intro z hz
            rw [mem_filter] at hz
            obtain ⟨x, hxA, rfl⟩ := mem_image.mp hz.1
            refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hxA, ?_⟩, rfl⟩
            rw [← hπ_comp]; exact hz.2
          exact le_trans (card_le_card hsub) card_image_le
        rw [← Finset.add_sum_erase Wi _ hwi_mem] at hCi_decomp
        have hrest_le :
            ∑ w ∈ Wi.erase wi, ((C i).filter (fun z ↦ πld z = w)).card ≤ (Wi.card - 1) * q := by
          calc ∑ w ∈ Wi.erase wi, ((C i).filter (fun z ↦ πld z = w)).card
              ≤ ∑ _w ∈ Wi.erase wi, q := Finset.sum_le_sum hfib_le_q
            _ = (Wi.erase wi).card * q := by rw [Finset.sum_const, smul_eq_mul]
            _ = (Wi.card - 1) * q := by rw [card_erase_of_mem hwi_mem]
        rw [hCiH_card]
        have hmul_sub : (Wi.card - 1) * q + q = Wi.card * q := by
          cases hW : Wi.card with
          | zero => omega
          | succ n => simp [Nat.succ_mul]
        omega
      have hCi_sum : ∑ i : Fin (k' + 1), (C i).card + (k' + 1) * q ≤
          ∑ i : Fin (k' + 1), (A_sub i).card + ∑ i : Fin (k' + 1), (C i + subFin H).card := by
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hCi_bound i
        simpa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] using hsum
      have hk_multi := kneser_multi (k' + 1) (by omega) C hC_ne
      change ∑ i : Fin (k' + 1), (C i + subFin H).card ≤
        (sumFinset C).card + (k' + 1 - 1) * q at hk_multi
      rw [hCS_card, Nat.add_sub_cancel] at hk_multi
      have hR_pos : 1 ≤ R.card := by
        have hS0 : 0 ∈ S := (mem_sumFinset_iff A 0).mpr ⟨fun _ ↦ 0, fun i ↦ h0 i, by simp⟩
        exact card_pos.mpr ⟨φd 0, mem_image_of_mem φd hS0⟩
      have hR_mul : (R.card - 1) * q + q = R.card * q := by
        cases hRc : R.card with
        | zero => omega
        | succ n => simp [Nat.succ_mul]
      have hC_vs_Asub : ∑ i : Fin (k' + 1), (C i).card ≤
          ∑ i : Fin (k' + 1), (A_sub i).card + (R.card - 1) * q := by
        nlinarith
      have hsum_eq : ∑ i : Fin (k' + 1), (C i).card = ∑ i : Fin (k' + 1), ((A i).erase l).card :=
        Finset.sum_congr rfl fun i _ ↦ hC_card i
      have hBC : B.card + ∑ i : Fin (k' + 1), (C i).card ≤ S.card + k' := by linarith
      rw [hsum_eq] at hBC
      have : min l (∑ i : Fin (k' + 1), ((A i).erase l).card - k') ≤
          ∑ i : Fin (k' + 1), ((A i).erase l).card - k' := min_le_right _ _
      omega

end LevThm5

end OpenMathAgents
