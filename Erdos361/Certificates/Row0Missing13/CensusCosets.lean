module

public import Erdos361.Certificates.Row0Missing13.CensusMasks
import Erdos361.Certificates.Kernel
import Erdos361.UpperBound.Shared.KneserQuotient
import Lean.Elab.Tactic.Omega

/-! # Soundness of pruning a prefix by its eligible full cosets -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row0Missing13.CensusKernel

open OpenMathAgents

/-- Extending by a list of labels represents the union with their residues. -/
private theorem fold_extend {e : ℕ} [NeZero e] {sums : Sums} {P : Finset (ZMod e)}
    (hrep : Represents sums P) (xs : List ℕ) (hx : ∀ x ∈ xs, x < e) :
    Represents (xs.foldl (extend e) sums)
      (P ∪ xs.toFinset.image (fun x : ℕ => (x : ZMod e))) := by
  induction xs generalizing P sums with
  | nil => simpa using hrep
  | cons x xs ih =>
    have hp := ih (hrep.extend (hx x List.mem_cons_self))
      (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    simpa [List.toFinset_cons, Finset.union_insert, Finset.insert_union] using hp

/-- A coset inside the support passes the eligibility test. -/
private theorem eligibleCoset_of_subset {e b : ℕ} [NeZero e] {d r pool maximum : ℕ}
    {sums : Sums} {P A : Finset (ZMod e)} (hrep : Represents sums P)
    (hPA : P ⊆ A) (hAP : A ⊆ decode e pool) (hb : b < e) (hA : A.card ≤ maximum)
    (hmiss : (b : ZMod e) ∉ power 4 A)
    (hcoset : ∀ x : ℕ, x < e → x % d = r → (x : ZMod e) ∈ A) :
    eligibleCoset e b sums pool maximum d r = true := by
  let xs := (List.range e).filter fun x => Nat.beq (x % d) r
  have hxs (x : ℕ) (hx : x ∈ xs) : x < e ∧ x % d = r := by
    simpa [xs, List.mem_filter, Nat.beq_eq] using hx
  have hxA : xs.toFinset.image (fun x : ℕ => (x : ZMod e)) ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hcoset x (hxs x (List.mem_toFinset.mp hx)).1 (hxs x (List.mem_toFinset.mp hx)).2
  have hsubset := Finset.union_subset hPA hxA
  have hu : xs.all pool.testBit = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨hxe, hxr⟩ := hxs x hx
    exact (natCast_mem_decode hxe).mp (hAP (hcoset x hxe hxr))
  have hrank : rank e (Nat.lor sums.one (maskOf xs)) ≤ maximum := by
    rw [← card_decode, decode_or, hrep.one, decode_maskOf xs (fun x hx => (hxs x hx).1)]
    exact (Finset.card_le_card hsubset).trans hA
  have hfold := fold_extend hrep xs (fun x hx => (hxs x hx).1)
  have hm : !((xs.foldl (extend e) sums).four.testBit b) = true := by
    simp only [Bool.not_eq_true']
    cases heq : (xs.foldl (extend e) sums).four.testBit b with
    | false => rfl
    | true =>
      have hmem := (natCast_mem_decode hb).mpr heq
      rw [hfold.four] at hmem
      exact (hmiss (power_mono hsubset _ hmem)).elim
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hu, Nat.ble_eq.mpr hrank⟩, hm⟩

/-- If the coset test passes, every occupied rectangle is within the given rank cap. -/
theorem cosetsOK_sound {e b pool maximum bound : ℕ} [NeZero e] {sums : Sums}
    {P A : Finset (ZMod e)} (hrep : Represents sums P) (hPA : P ⊆ A)
    (hAP : A ⊆ decode e pool) (hb : b < e) (hA : A.card ≤ maximum)
    (hmiss : (b : ZMod e) ∉ power 4 A) (hok : cosetsOK e b sums pool maximum bound = true)
    (X Y : Finset (ZMod e)) (hX : X ⊆ A) (hY : Y ⊆ A) (hXY : X + Y ⊆ A) :
    X.card + Y.card ≤ bound := by
  classical
  obtain ⟨hmax, hcases⟩ := Bool.and_eq_true_iff.mp hok
  have hmax' : maximum + 1 ≤ bound := Nat.ble_eq.mp hmax
  by_contra! hfail
  have hX₀ : X.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, zero_add] at hfail
    exact (hfail.not_ge ((Finset.card_le_card hY).trans (hA.trans (by omega))))
  have hY₀ : Y.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, add_zero] at hfail
    exact (hfail.not_ge ((Finset.card_le_card hX).trans (hA.trans (by omega))))
  let T := X + Y
  let H := addStab T
  let h := Nat.card H
  have hsubcard : (subFin H).card = h := by
    simp [h, subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpos : 0 < h := Nat.card_pos
  have hk := kneser_two X Y hX₀ hY₀
  change (X + subFin H).card + (Y + subFin H).card ≤ T.card + (subFin H).card at hk
  have hinflate (C : Finset (ZMod e)) : C.card ≤ (C + subFin H).card := by
    apply Finset.card_le_card
    intro x hx
    simpa using Finset.add_mem_add hx (zero_mem_subFin H)
  rw [hsubcard] at hk
  have hsum : X.card + Y.card ≤ T.card + h :=
    (Nat.add_le_add (hinflate X) (hinflate Y)).trans hk
  have htmax := (Finset.card_le_card hXY).trans hA
  have hTcard : T.card = (X + Y).card := rfl
  have hh₂ : 2 ≤ h := by omega
  let F := T.image (QuotientAddGroup.mk' H)
  have hF : 0 < F.card := ((hX₀.add hY₀).image _).card_pos
  have hT : T.card = F.card * h := by
    rw [card_of_le_addStab (H := H) (le_refl H), hsubcard]
  have hhmax : h ≤ maximum := by
    have hh := Nat.mul_le_mul_right h (show 1 ≤ F.card by omega)
    rw [one_mul, ← hT] at hh
    exact hh.trans htmax
  let d := H.index
  have hmod : h * d = e := by rw [show h * d = Nat.card H * H.index by rfl, H.card_mul_index,
    Nat.card_zmod]
  have hd : 0 < d := by
    by_contra! h
    have he := NeZero.pos e
    rw [Nat.le_zero.mp h, mul_zero] at hmod
    omega
  have hdvd : d ∣ e := ⟨h, by rw [Nat.mul_comm, hmod]⟩
  have hd_eq : e / h = d := by rw [← hmod, Nat.mul_div_cancel_left _ hpos]
  have hhdvd : h ∣ e := ⟨d, hmod.symm⟩
  have hhmem : h ∈ List.range' 2 (maximum - 1) := List.mem_range'_1.mpr
    ⟨hh₂, by omega⟩
  have hbF : bound / h ≤ F.card := by
    have hlt : bound < (F.card + 1) * h := by
      rw [Nat.add_mul, one_mul, ← hT]
      exact hfail.trans_le hsum
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr hlt)
  have hneed : max 1 (bound / h) ≤ F.card := max_le (by omega) hbF
  have hneeded : h * max 1 (bound / h) ≤ maximum := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right h hneed).trans (hT ▸ htmax)
  let ψ := (ZMod.castHom hdvd (ZMod d)).toAddMonoidHom
  let η := QuotientAddGroup.lift H ψ (Shared.ker_castHom_index H hdvd).ge
  have hker : ψ.ker = H := Shared.ker_castHom_index H hdvd
  have hη : Function.Injective η := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    change η (x : ZMod e ⧸ H) = η (y : ZMod e ⧸ H) at hxy
    simp only [η, QuotientAddGroup.lift_mk] at hxy
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [← hker, AddMonoidHom.mem_ker, map_sub, hxy, sub_self]
  have himage : F.image η = T.image ψ := by
    change (T.image (QuotientAddGroup.mk' H)).image η = _
    rw [Finset.image_image]
    congr 1
  have hcount : (T.image ψ).card = F.card := by
    rw [← himage, Finset.card_image_of_injective _ hη]
  let _ : NeZero d := ⟨hd.ne'⟩
  let L := (List.range d).filter (eligibleCoset e b sums pool maximum d)
  have hlabel (v : ZMod d) (hv : v ∈ T.image ψ) : v.val ∈ L := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (ZMod.val_lt _),
      eligibleCoset_of_subset hrep hPA hAP hb hA hmiss ?_⟩
    intro x _ hxr
    have hxt : ψ (x : ZMod e) = ψ t := by
      apply ZMod.val_injective d
      simpa [ψ, ZMod.castHom_apply, ZMod.cast_natCast hdvd, ZMod.val_natCast] using hxr
    have hxH : (x : ZMod e) - t ∈ H := by
      rw [← hker, AddMonoidHom.mem_ker, map_sub, hxt, sub_self]
    have hxT : (x : ZMod e) ∈ T := by
      have htr := (mem_addStab_iff T _).mp hxH
      rw [← htr]
      exact Finset.mem_vadd_finset.mpr ⟨t, ht, by simp [vadd_eq_add]⟩
    exact hXY hxT
  have hcardL : F.card ≤ L.length := by
    calc
      F.card = ((T.image ψ).image ZMod.val).card := by
        rw [Finset.card_image_of_injective _ (ZMod.val_injective d), hcount]
      _ ≤ L.toFinset.card := Finset.card_le_card fun r hr => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
        exact List.mem_toFinset.mpr (hlabel v hv)
      _ ≤ L.length := List.toFinset_card_le L
  have hcase := List.all_eq_true.mp hcases h hhmem
  simp only [nat_div, nat_mod, Nat.mul_eq, hd_eq, Nat.blt_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hcase
  rcases hcase with (h | h) | h
  · simp [Nat.mod_eq_zero_of_dvd hhdvd] at h
  · exact h.not_ge hneeded
  · exact h.not_ge (hneed.trans hcardL)

end Erdos361.Certificates.Row0Missing13.CensusKernel
