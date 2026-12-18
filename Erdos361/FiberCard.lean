module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

public section

namespace Erdos361

/-- An affine fiber has the size of the kernel exactly when the homogeneous system
with one extra scalar has the maximum possible number of solutions. -/
theorem card_affine_fiber_via_homogenization {n : ℕ} [NeZero n] {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod n) V] [Module (ZMod n) W]
    [Finite V] (f : V →ₗ[ZMod n] W) (w : W) :
    Nat.card {x : V // f x = w} =
      if Nat.card {p : V × ZMod n // f p.1 = p.2 • w} =
          n * Nat.card {x : V // f x = 0} then Nat.card {x : V // f x = 0} else 0 := by
  classical
  let K := Nat.card {x : V // f x = 0}
  have hfiber (x : V) : Nat.card {y : V // f y = f x} = K :=
    Nat.card_congr (f.toAddMonoidHom.fiberEquivKer x)
  have hempty (z : W) (hz : ¬ ∃ x, f x = z) : Nat.card {x : V // f x = z} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun x => hz ⟨x.1, x.2⟩⟩)
  let fibers (t : ZMod n) := {x : V // f x = t • w}
  let split : {p : V × ZMod n // f p.1 = p.2 • w} ≃ Σ t, fibers t :=
    { toFun := fun p => ⟨p.1.2, p.1.1, p.2⟩
      invFun := fun ⟨t, x⟩ => ⟨(x.1, t), x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htotal := (Nat.card_congr split).trans (Nat.card_sigma (β := fibers))
  have hconst : ∑ _t : ZMod n, K = n * K := by simp [ZMod.card]
  by_cases hw : ∃ x, f x = w
  · obtain ⟨x, hx⟩ := hw
    have ht (t : ZMod n) : Nat.card (fibers t) = K := by
      change Nat.card {y : V // f y = t • w} = K
      simpa [map_smul, hx] using hfiber (t • x)
    rw [htotal, Finset.sum_congr rfl (fun t _ => ht t), hconst, ite_eq_left rfl, ← hx]
    exact hfiber x
  · have hzero := hempty w hw
    have hle (t : ZMod n) : Nat.card (fibers t) ≤ K := by
      by_cases ht : ∃ x, f x = t • w
      · obtain ⟨x, hx⟩ := ht
        simpa [fibers, ← hx] using (hfiber x).le
      · change Nat.card {x : V // f x = t • w} ≤ K
        rw [hempty _ ht]
        exact Nat.zero_le _
    have hone : Nat.card (fibers 1) = 0 := by simpa [fibers] using hzero
    have hK : 0 < K := Nat.card_pos_iff.mpr ⟨⟨⟨0, map_zero f⟩⟩, inferInstance⟩
    have hlt : ∑ t, Nat.card (fibers t) < ∑ _t : ZMod n, K :=
      Finset.sum_lt_sum (fun t _ => hle t) ⟨1, Finset.mem_univ _, hone ▸ hK⟩
    rw [htotal, ite_eq_right (hlt.trans_eq hconst).ne]
    exact hzero

end Erdos361
