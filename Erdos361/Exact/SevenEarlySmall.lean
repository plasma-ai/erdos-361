module

public import Erdos361.Exact.SevenEarlySat
import Erdos361.UpperBound.General.OrderNine
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Rows.Row16.FloorPrimeWidth
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Small saturated orders below eight twenty-sevenths

The threefold sum of the larger support excludes order nine. At
order seven it leaves two labels. The tail bound at height `3/5`
already suffices to control the width of the nonzero label.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem seven_shape {A B : Finset (ZMod 7)} {b : ZMod 7}
    (h0 : 0 ∈ A) (hsub : A ⊆ B) (hrank : A.card + B.card = 4)
    (hthree : b ∉ B + B + B) (hmiss : b ∉ (A + B) + (A + B)) :
    ∃ r : ZMod 7, r ≠ 0 ∧ A = B ∧ B = {0, r} ∧ (b = 5 • r ∨ b = 6 • r) := by
  have h0B := hsub h0
  have hB : B.Nonempty := ⟨0, h0B⟩
  have hBB : (B + B).Nonempty := ⟨0 + 0, Finset.add_mem_add h0B h0B⟩
  have h₁ := ZMod.cauchy_davenport (by decide : Nat.Prime 7) hB hB
  have h₂ := ZMod.cauchy_davenport (by decide : Nat.Prime 7) hBB hB
  have h₃ : (B + B + B).card < 7 := by
    simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hthree
  have hab := Finset.card_le_card hsub
  have heq : A = B := Finset.eq_of_subset_of_card_le hsub (by omega)
  have herase : (B.erase 0).card = 1 := by
    have := Finset.card_erase_add_one h0B
    omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp herase
  have hrB : r ∈ B.erase 0 := by simp [hr]
  obtain ⟨hr0, hrB'⟩ := Finset.mem_erase.mp hrB
  have hpair : B = {0, r} := by rw [← Finset.insert_erase h0B, hr]
  refine ⟨r, hr0, heq, hpair, ?_⟩
  rw [heq] at hmiss
  have hz : (0 : ZMod 7) ∈ B + B := by simpa using Finset.add_mem_add h0B h0B
  have hx : r ∈ B + B := by simpa using Finset.add_mem_add h0B hrB'
  have hy := Finset.add_mem_add hrB' hrB'
  have hne {x y : ZMod 7} (hx : x ∈ B + B) (hy : y ∈ B + B) : b ≠ x + y :=
    fun h => hmiss (h ▸ Finset.add_mem_add hx hy)
  have cases7 : ∀ x t : ZMod 7, x ≠ 0 → t ≠ 0 + 0 → t ≠ 0 + x → t ≠ x + x →
      t ≠ (x + x) + x → t ≠ (x + x) + (x + x) → t = 5 • x ∨ t = 6 • x := by
    decide +kernel
  exact cases7 r b hr0 (hne hz hz) (hne hz hx) (hne hx hx) (hne hy hx) (hne hy hy)

/-- At order seven the missing zero-label mass forces a strict deficit. -/
private theorem seven_early_seven (D : SevenEarlyData U S P a s)
    {A B : Finset (ZMod 7)} {b : ZMod 7} {ell : ℝ}
    (H : SevenEarlySat D 7 b A B ell) (hell : 2 / 5 ≤ ell) : False := by
  obtain ⟨r, hr0, heq, hpair, hcase⟩ :=
    seven_shape H.hA₀ H.hsub (by have := H.hsize; omega) H.hthree H.hmiss
  have hrB : r ∈ B := by simp [hpair]
  have hrr := Finset.add_mem_add (show r ∈ A by rwa [heq]) hrB
  have ht : LabelTail U S 7 (r + r) (3 / 5) := by
    intro ε hε
    filter_upwards [H.hT _ hrr ε hε] with n hn z hz h
    exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans h)
  have hl := D.hl
  have hs : 0 ≤ s := by linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs 7
  have hsum := sum_labelMass D.hP.toIsProfile hL
  have hzero (x : ZMod 7) (_ : x ∈ Finset.univ) (hx : x ∉ B) : μ x = 0 :=
    le_antisymm (le_of_not_gt fun h => hx (H.hB μ lam hL x h)) (labelMass_nonneg hL x)
  rw [← Finset.sum_subset (Finset.subset_univ B) hzero, hpair,
    Finset.sum_insert (by simpa using hr0.symm), Finset.sum_singleton, D.hm] at hsum
  norm_num at hsum
  have hm : s - 1 / 6 < μ r := by linarith [D.h7 μ lam hL]
  have hpos : 0 < μ r := by linarith
  rcases hcase with h | h
  · have hw := Row16.direct_label_width D.hP hs (by decide : 2 ≤ 5) hL hpos
      (H.hb.mono fun _ hn => hn.trans h)
    have he : b - 3 • r = r + r := by rw [h, sub_eq_iff_eq_add]; abel
    rw [← he] at ht
    have hcost := labelLeastRow D.hP hL H.hb hpos (by norm_num) ht
    norm_num at hw hcost
    rcases hw with hw | hw <;> linarith
  · have hw := Row16.direct_label_width D.hP hs (by decide : 2 ≤ 6) hL hpos
      (H.hb.mono fun _ hn => hn.trans h)
    have he : b - 4 • r = r + r := by rw [h, sub_eq_iff_eq_add]; abel
    rw [← he] at ht
    have hcost := labelLeastRow D.hP hL H.hb hpos (by norm_num) ht
    norm_num at hw hcost
    rcases hw with hw | hw <;> linarith

/-- At the two smallest saturated orders, the tail at height at most
`3/5` and the missing multiple of seven contradict equality. -/
theorem seven_early_small (D : SevenEarlyData U S P a s)
    {e : ℕ} {b : ZMod e} {A B : Finset (ZMod e)} {ell : ℝ}
    (H : SevenEarlySat D e b A B ell) (he : e = 7 ∨ e = 9) (hell : 2 / 5 ≤ ell) : False := by
  rcases he with rfl | rfl
  · exact seven_early_seven D H hell
  apply H.hthree
  apply orderNineTripleMem_of_card_add H.hA₀ H.hsub (by have := H.hsize; omega)
  obtain ⟨n, hn60, hn⟩ := (D.hd.and H.hb).exists
  have hval : b.val = n % 9 := by rw [← hn, ZMod.val_natCast]
  have h3 := Nat.dvd_iff_mod_eq_zero.mp ((by decide : 3 ∣ 60).trans hn60)
  have hbpos : b.val ≠ 0 := fun hz => H.hb₀ ((ZMod.val_eq_zero _).mp hz)
  have hcase : n % 9 = 3 ∨ n % 9 = 6 := by omega
  rw [← hn, ← ZMod.natCast_mod n 9]
  rcases hcase with h | h
  · exact Or.inl (congrArg (fun m : ℕ => (m : ZMod 9)) h)
  · exact Or.inr (congrArg (fun m : ℕ => (m : ZMod 9)) h)

end Erdos361.Reciprocal
