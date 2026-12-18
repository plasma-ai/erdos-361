module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reflection of early sums into the zero class -/

@[expose] public section

open scoped BigOperators Pointwise

namespace Erdos361

open OpenMathAgents (sumFinset)

/-- If the early summands lie in a label whose `h`-fold sum is the target label, the
complements of their sums are missing zero-class sites. The lower endpoint `L` can
exclude the initial gap when both the zero-class members and the complements lie above it. -/
theorem row13_early_reflection {S : AddSubmonoid ℕ} {n E B e h m L : ℕ} {r : ZMod e}
    (hn : n ∉ S) (hh : 0 < h) (hr : h • r = (n : ZMod e)) (hupper : h * B + L ≤ n)
    (hmin : ∀ z ∈ labelMembers S B e r, m ≤ z)
    (hL : ∀ z ∈ labelMembers S E e 0, L ≤ z) :
    (e : ℤ) * ((labelMembers S E e 0).card + h * (labelMembers S B e r).card) ≤
      max 0 (((max E (n - h * m) : ℕ) : ℤ) - L + e) + e * h := by
  classical
  let V := labelMembers S B e r
  let Z := labelMembers S E e (0 : ZMod e)
  let W := sumFinset (fun _ : Fin h => V)
  let G := W.image (n - ·)
  have hword (w : ℕ) (hw : w ∈ W) :
      w ∈ S ∧ h * m ≤ w ∧ w ≤ h * B ∧ (w : ZMod e) = (n : ZMod e) := by
    obtain ⟨v, hv, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff _ w).mp hw
    have hv' (i : Fin h) := Shared.mem_labelMembers.mp (hv i)
    refine ⟨S.sum_mem (fun i _ => (hv' i).2.1), ?_, ?_, ?_⟩
    · have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin h)))
        (fun i _ => hmin (v i) (hv i))
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hsum
    · have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin h)))
        (fun i _ => (hv' i).1.2)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hsum
    · rw [Nat.cast_sum, Finset.sum_congr rfl (fun i _ => (hv' i).2.2)]
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hr
  have hGcard : G.card = W.card := Finset.card_image_of_injOn (fun w hw w' hw' h => by
    have hwB := (hword w hw).2.2.1
    have hwB' := (hword w' hw').2.2.1
    change n - w = n - w' at h
    omega)
  have hG (z : ℕ) (hz : z ∈ G) :
      z ∉ S ∧ L ≤ z ∧ z ≤ n - h * m ∧ (z : ZMod e) = 0 := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hwS, hwmin, hwmax, hwcast⟩ := hword w hw
    have hwn : w ≤ n := by omega
    refine ⟨fun hzS => hn ?_, by omega, by omega, by rw [Nat.cast_sub hwn, hwcast, sub_self]⟩
    simpa [Nat.sub_add_cancel hwn] using S.add_mem hzS hwS
  have hdisj : Disjoint Z G := Finset.disjoint_left.mpr
    (fun z hz hzG => (hG z hzG).1 (Shared.mem_labelMembers.mp hz).2.1)
  have hloc (z : ℕ) (hz : z ∈ Z ∪ G) : L ≤ z ∧ z ≤ max E (n - h * m) ∧ (z : ZMod e) = 0 := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact ⟨hL z hz, (Shared.mem_labelMembers.mp hz).1.2.trans (le_max_left _ _),
        (Shared.mem_labelMembers.mp hz).2.2⟩
    · exact ⟨(hG z hz).2.1, (hG z hz).2.2.1.trans (le_max_right _ _), (hG z hz).2.2.2⟩
  have hCount := Shared.mul_card_le_of_modEq (F := Z ∪ G) (A := (L : ℤ))
    (B := ((max E (n - h * m) : ℕ) : ℤ)) (e := e)
    (fun z hz => ⟨by exact_mod_cast (hloc z hz).1, by exact_mod_cast (hloc z hz).2.1⟩)
    (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
      ((hloc z hz).2.2.trans (hloc z' hz').2.2.symm))
  rw [Finset.card_union_of_disjoint hdisj, hGcard] at hCount
  have hV : h * V.card ≤ W.card + h := by
    rcases V.eq_empty_or_nonempty with hz | hV
    · simp [hz]
    · have hh' : 1 ≤ h := hh
      have hgrow := Shared.sumsetGrowth h (fun _ => V) hh' (fun _ => hV)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hgrow
      change h * V.card ≤ W.card + (h - 1) at hgrow
      omega
  have hV' : (h : ℤ) * V.card ≤ W.card + h := by exact_mod_cast hV
  have he : (0 : ℤ) ≤ e := by positivity
  change (e : ℤ) * ((Z.card : ℤ) + h * V.card) ≤ _
  rw [Nat.cast_add] at hCount
  nlinarith [mul_le_mul_of_nonneg_left hV' he]

end Erdos361
