module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Planar models from residue Freiman functions -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

/-- A rational function on a support preserves the support's pair-sum relations. -/
def FreimanFunctionOn {G : Type} [Add G] (C : Finset G) (f : G → ℚ) : Prop :=
  ∀ ⦃w x y z⦄, w ∈ C → x ∈ C → y ∈ C → z ∈ C → w + x = y + z → f w + f x = f y + f z

/-- Pulling back a residue Freiman function gives a Freiman function on the original prefix. -/
theorem freimanFunctionOn_lift {B : Finset ℕ} {e : ℕ} {f : ZMod e → ℚ}
    (hf : FreimanFunctionOn (B.image (fun z : ℕ => (z : ZMod e))) f) :
    FreimanFunctionOn B (fun z : ℕ => f (z : ZMod e)) := by
  intro w x y z hw hx hy hz heq
  apply hf (Finset.mem_image_of_mem _ hw) (Finset.mem_image_of_mem _ hx)
    (Finset.mem_image_of_mem _ hy) (Finset.mem_image_of_mem _ hz)
  simpa only [Nat.cast_add] using congrArg (fun t : ℕ => (t : ZMod e)) heq

/-- The graph of a lifted Freiman function is an injective model of the prefix, preserving
and reflecting equality of pair sums. -/
theorem level_set_model {B : Finset ℕ} {e : ℕ} {f : ZMod e → ℚ}
    (hf : FreimanFunctionOn (B.image (fun z : ℕ => (z : ZMod e))) f) :
    let F : ℕ → ℕ × ℚ := fun z => (z, f (z : ZMod e))
    Function.Injective F ∧ ∀ ⦃w x y z⦄, w ∈ B → x ∈ B → y ∈ B → z ∈ B →
      (F w + F x = F y + F z ↔ w + x = y + z) := by
  dsimp only
  refine ⟨fun _ _ h => congrArg Prod.fst h, ?_⟩
  intro w x y z hw hx hy hz
  exact ⟨fun h => congrArg Prod.fst h,
    fun h => Prod.ext h (freimanFunctionOn_lift hf hw hx hy hz h)⟩

/-- If the minimum chain returns to residue zero at `g * x`, its first step is horizontal
in the lifted model. -/
theorem minimum_height_eq_zero {B : Finset ℕ} {e g x : ℕ} {f : ZMod e → ℚ}
    (hf : FreimanFunctionOn (B.image (fun z : ℕ => (z : ZMod e))) f)
    (hg : 0 < g) (hdiv : e ∣ g * x) (hchain : ∀ j ≤ g, j * x ∈ B) :
    f (x : ZMod e) = f 0 := by
  let w : ℕ → ℚ := fun z => f (z : ZMod e)
  have hw : FreimanFunctionOn B w := freimanFunctionOn_lift hf
  have hzero : 0 ∈ B := by simpa using hchain 0 (Nat.zero_le _)
  have hx : x ∈ B := by simpa using hchain 1 hg
  have hline (j : ℕ) : j ≤ g → w (j * x) = w 0 + j * (w x - w 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hstep := hw (hchain (j + 1) hj) hzero (hchain j (by omega)) hx
        (show (j + 1) * x + 0 = j * x + x by rw [Nat.add_mul, Nat.one_mul, Nat.add_zero])
      rw [ih (by omega)] at hstep
      push_cast
      linarith
  have hreturn : w (g * x) = w 0 := by
    dsimp [w]
    rw [(ZMod.natCast_eq_zero_iff (g * x) e).mpr hdiv, Nat.cast_zero]
  have hlineg := hline g le_rfl
  rw [hreturn] at hlineg
  have hprod : (g : ℚ) * (w x - w 0) = 0 := by linarith
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hd := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hgq)
  simpa [w] using hd

/-- A nonconstant residue function has at least two occupied levels on the lifted prefix. -/
theorem level_count_ge_two {B : Finset ℕ} {e : ℕ} {f : ZMod e → ℚ} (hzero : 0 ∈ B)
    (hne : ∃ r ∈ B.image (fun z : ℕ => (z : ZMod e)), f r ≠ f 0) :
    2 ≤ (B.image (fun z : ℕ => f (z : ZMod e))).card := by
  obtain ⟨r, hr, hrne⟩ := hne
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
  apply Finset.one_lt_card.mpr
  refine ⟨f (x : ZMod e), Finset.mem_image_of_mem _ hx, f 0, ?_, hrne⟩
  simpa using Finset.mem_image_of_mem (fun z : ℕ => f (z : ZMod e)) hzero

/-- The number of occupied levels is at most the residue group order. -/
theorem level_count_le_order {B : Finset ℕ} {e : ℕ} [NeZero e] (f : ZMod e → ℚ) :
    (B.image (fun z : ℕ => f (z : ZMod e))).card ≤ e := by
  calc (B.image (fun z : ℕ => f (z : ZMod e))).card
      = ((B.image (fun z : ℕ => (z : ZMod e))).image f).card := by
        simp only [Finset.image_image, Function.comp_def]
    _ ≤ (B.image (fun z : ℕ => (z : ZMod e))).card := Finset.card_image_le
    _ ≤ Fintype.card (ZMod e) := Finset.card_le_univ _
    _ = e := ZMod.card e

/-- Sums of two levels can meet only when the two sums of their heights coincide. -/
theorem level_pair_sums_separated {ι : Type} {B : Finset ℕ} {f : ℕ → ℚ} {F : ι → Finset ℕ}
    {H : ι → ℚ} (hf : FreimanFunctionOn B f) (hF : ∀ i, ∀ x ∈ F i, x ∈ B ∧ f x = H i)
    (i j k l : ι) (h : ((F i + F j) ∩ (F k + F l)).Nonempty) : H i + H j = H k + H l := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu, v, hv, hsum₁⟩ := Finset.mem_add.mp (Finset.mem_inter.mp ht).1
  obtain ⟨w, hw, z, hz, hsum₂⟩ := Finset.mem_add.mp (Finset.mem_inter.mp ht).2
  obtain ⟨huB, huH⟩ := hF i u hu
  obtain ⟨hvB, hvH⟩ := hF j v hv
  obtain ⟨hwB, hwH⟩ := hF k w hw
  obtain ⟨hzB, hzH⟩ := hF l z hz
  simpa only [huH, hvH, hwH, hzH] using hf huB hvB hwB hzB (hsum₁.trans hsum₂.symm)

end Erdos361.Row0
