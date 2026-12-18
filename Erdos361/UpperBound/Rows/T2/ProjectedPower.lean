module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window

/-! # Quotients of omitted powers of a projected prefix -/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (addStab sumFinset mem_sumFinset_iff)

namespace Erdos361.T2

/-- The actual quotient support and rank rows of a projected prefix whose power omits the target. -/
structure PowerQuotient (S : AddSubmonoid ℕ) (n x T h e : ℕ) (C : Finset (ZMod e)) : Prop where
  order_pos : 0 < e
  order_dvd : e ∣ x
  omits_order : ¬ e ∣ n
  projection : ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)) = C
  zero : 0 ∈ C
  omits : (n : ZMod e) ∉ h • C
  rank : h * C.card + 2 ≤ e + h
  partial_rank : ∀ k ≤ h, 1 ≤ k → k * C.card ≤ (k • C).card + (k - 1)
  capacity : (rowResidues S x T).card * e ≤ C.card * x

/-- A constant family of slots has sumset equal to its corresponding power. -/
theorem constant_sumFinset {G : Type} [AddCommMonoid G] [DecidableEq G]
    (C : Finset G) (h : ℕ) : sumFinset (fun _ : Fin h => C) = h • C := by
  induction h with
  | zero => rfl
  | succ h ih => rw [sumFinset, ih, succ_nsmul]

/-- Apply omission and Kneser at a specified index of the actual stabilizer. -/
theorem powerQuotient_at_index {S : AddSubmonoid ℕ} {n x T h e : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hh : 0 < h) (hbudget : h * T + 1 ≤ n + x)
    (hindex : (addStab (h • rowResidues S x T)).index = e) :
    PowerQuotient S n x T h e ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)) := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let R := rowResidues S x T
  let K := addStab (h • R)
  change K.index = e at hindex
  subst e
  let e := K.index
  have hex : e ∣ x := by simpa [e] using K.index_dvd_card
  have he : 0 < e := Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  let _ : NeZero e := ⟨he.ne'⟩
  have hR₀ : (0 : ZMod x) ∈ R := zero_mem_rowResidues S x T
  have hmiss : (n : ZMod x) ∉ sumFinset (fun _ : Fin h => R) :=
    Shared.wordOmission S n x h (fun _ => T) hn hxS hx (by simpa [nsmul_eq_mul] using hbudget)
  let ψ := (ZMod.castHom hex (ZMod e)).toAddMonoidHom
  have hker : ψ.ker = addStab (sumFinset (fun _ : Fin h => R)) := by
    rw [constant_sumFinset]
    exact Shared.ker_castHom_index K hex
  have hmain := Shared.kneser_of_ker_eq ψ (ZMod.castHom_surjective hex) hh
    (fun _ : Fin h => R) (fun _ => ⟨0, hR₀⟩) hker
  have hcast : (ψ : ZMod x → ZMod e) = ZMod.cast := by
    funext z
    simp [ψ, ZMod.castHom_apply]
  rw [hcast] at hmain
  obtain ⟨hpre, -, hpartial, hfull, hcard⟩ := hmain
  let C := R.image (ZMod.cast : ZMod x → ZMod e)
  have hC₀ : (0 : ZMod e) ∈ C := Finset.mem_image.mpr ⟨0, hR₀, by simp⟩
  have hCmiss : (n : ZMod e) ∉ sumFinset (fun _ : Fin h => C) := by
    rw [← ZMod.cast_natCast hex n]
    exact mt (hpre (n : ZMod x)).mpr hmiss
  have hndvd : ¬ e ∣ n := by
    intro hed
    apply hCmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr hed]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hC₀, by simp⟩
  refine ⟨he, hex, hndvd, rfl, hC₀, ?_, ?_, ?_, ?_⟩
  · rwa [← constant_sumFinset C h]
  · simpa [C, nsmul_eq_mul, ZMod.card] using (hfull (n : ZMod x) hmiss).2
  · intro k hk hk₀
    simpa [C, nsmul_eq_mul, constant_sumFinset] using (hpartial k hk hk₀).2
  · simpa only [ZMod.card] using hcard ⟨0, hh⟩

/-- A budgeted projected power omitting the target has a stabilizer quotient. -/
theorem exists_powerQuotient {S : AddSubmonoid ℕ} {n x T h : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hh : 0 < h) (hbudget : h * T + 1 ≤ n + x) :
    ∃ (e : ℕ) (C : Finset (ZMod e)), PowerQuotient S n x T h e C :=
  ⟨_, _, powerQuotient_at_index hxS hx hn hh hbudget rfl⟩

/-- An even power at an even target gains the fixed-point correction in its rank bound. -/
theorem PowerQuotient.even_rank {S : AddSubmonoid ℕ} {n x T h e : ℕ} {C : Finset (ZMod e)}
    (Q : PowerQuotient S n x T h e C) (hh : 0 < h) (hn : Even n) (hev : Even h) :
    (Odd e → h * C.card + 3 ≤ e + h) ∧ (Even e → h * C.card + 4 ≤ e + h) := by
  let _ : NeZero e := ⟨Q.order_pos.ne'⟩
  obtain ⟨m, rfl⟩ := hev
  have hm : 1 ≤ m := by omega
  have hpartial := Q.partial_rank m (by omega) hm
  have hhalf := Shared.halfWordZMod e n (m • C) (by rw [← add_nsmul]; exact Q.omits)
  constructor
  · intro hodd
    have hpair := hhalf.1 hodd
    rw [add_mul]
    omega
  · intro heven
    have hpair := hhalf.2 heven hn
    rw [add_mul]
    omega

end Erdos361.T2
