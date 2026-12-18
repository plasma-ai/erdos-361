module

public import Erdos361.Exact.IntervalLower
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Counting the mixed progression at an integer cutoff

This is the mixed case of §5 of
[Davis's proof](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9ce6420e28ffe3ad8ca42cd1f5d04a047f/results/erdos-361-critical/PROOF.md).
All nonmultiples occupy one residue class. A sum of k + 1 of them at
most n gives a missing multiple. If there are at least k + 1 more
nonmultiples than holes, discard the largest ones until exactly k + 1
more remain. Some k + 1 remaining terms must sum to more than n.
Their spacing gives the required upper bound.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Vary one term while keeping k summands fixed. More choices than holes
force a sum larger than the target. -/
private theorem exists_sum_gt_of_holes {E H : Finset ℕ} {k n : ℕ}
    (hcard : H.card + (k + 1) ≤ E.card)
    (hdef : ∀ B ⊆ E, B.card = k + 1 → (∑ b ∈ B, b) ≤ n → n - (∑ b ∈ B, b) ∈ H) :
    ∃ B ⊆ E, B.card = k + 1 ∧ n < ∑ b ∈ B, b := by
  obtain ⟨C, hC, hsize⟩ := Finset.exists_subset_card_eq (show k ≤ E.card by omega)
  by_contra! hbound
  have hstep (x : ℕ) (hx : x ∈ E \ C) :
      x + (∑ c ∈ C, c) ≤ n ∧ n - (x + ∑ c ∈ C, c) ∈ H := by
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
    have hsub := Finset.insert_subset hmem hC
    have hcount : (insert x C).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hsize]
    have hle := hbound (insert x C) hsub hcount
    have hhole := hdef (insert x C) hsub hcount hle
    rw [Finset.sum_insert hnot] at hle hhole
    exact ⟨hle, hhole⟩
  let f (x : ℕ) := n - (x + ∑ c ∈ C, c)
  have hmaps : Set.MapsTo f (E \ C : Finset ℕ) H := fun x hx => (hstep x hx).2
  have hinj : Set.InjOn f (E \ C : Finset ℕ) := by
    intro x hx y hy heq
    have hxle := (hstep x hx).1
    have hyle := (hstep y hy).1
    dsimp [f] at heq
    omega
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_sdiff_of_subset hC] at hle
  omega

private theorem residue_spacing {x y n d M N : ℕ} (hx : d ∣ x + n) (hy : d ∣ y + n)
    (hxy : x < y) (htop : y + M ≤ N) : x + (M + d) ≤ N := by
  have h := Nat.dvd_sub hy hx
  rw [Nat.add_sub_add_right] at h
  have := Nat.le_of_dvd (show 0 < y - x by omega) h
  omega

/-- A set in one residue class, with M sites above its largest term. -/
private theorem spaced_sum_upper {B : Finset ℕ} {M N n d : ℕ}
    (hmod : ∀ x ∈ B, d ∣ x + n) (htop : ∀ x ∈ B, x + M ≤ N) :
    2 * (∑ x ∈ B, x) + d * B.card * B.card + 2 * M * B.card ≤
      2 * N * B.card + d * B.card := by
  induction B using Finset.induction_on_max generalizing M with
  | empty => simp
  | insert a B hmax ih =>
    have ha : a ∉ B := fun h => (Nat.lt_irrefl a) (hmax a h)
    have hB (x : ℕ) (hx : x ∈ B) := hmod x (Finset.mem_insert_of_mem hx)
    have hstep (x : ℕ) (hx : x ∈ B) : x + (M + d) ≤ N :=
      residue_spacing (hB x hx) (hmod a (Finset.mem_insert_self a B)) (hmax x hx)
        (htop a (Finset.mem_insert_self a B))
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    linarith only [ih hB hstep, htop a (Finset.mem_insert_self a B)]

/-- Discarding one largest term lowers the upper endpoint by at least d. -/
private theorem mixed_spacing_bound {E H : Finset ℕ} {M N k n d : ℕ}
    (htop : ∀ x ∈ E, x + M ≤ N) (hmod : ∀ x ∈ E, d ∣ x + n)
    (hcard : H.card + (k + 1) ≤ E.card)
    (hdef : ∀ B ⊆ E, B.card = k + 1 → (∑ b ∈ B, b) ≤ n → n - (∑ b ∈ B, b) ∈ H) :
    2 * n + d * (k + 1) * k + 2 * d * (k + 1) * E.card + 2 * M * (k + 1) <
      2 * N * (k + 1) + 2 * d * (k + 1) * (H.card + (k + 1)) := by
  induction E using Finset.induction_on_max generalizing M with
  | empty => simp at hcard
  | insert a E hmax ih =>
    by_cases hsize : H.card + (k + 1) ≤ E.card
    · have ha : a ∉ E := fun h => (Nat.lt_irrefl a) (hmax a h)
      have hE (x : ℕ) (hx : x ∈ E) := hmod x (Finset.mem_insert_of_mem hx)
      have hstep (x : ℕ) (hx : x ∈ E) : x + (M + d) ≤ N :=
        residue_spacing (hE x hx) (hmod a (Finset.mem_insert_self a E)) (hmax x hx)
          (htop a (Finset.mem_insert_self a E))
      have hlt := ih hstep hE hsize (fun B hB => hdef B (hB.trans (Finset.subset_insert a E)))
      rw [Finset.card_insert_of_notMem ha]
      linarith only [hlt]
    · have heq : (insert a E).card = H.card + (k + 1) := by
        have := Finset.card_insert_le a E
        omega
      obtain ⟨B, hB, hcount, hsum⟩ := exists_sum_gt_of_holes hcard hdef
      have hbound := spaced_sum_upper (B := B) (fun x hx => hmod x (hB hx))
        (fun x hx => htop x (hB hx))
      rw [hcount] at hbound
      rw [heq]
      linarith only [hbound, hsum]

/-- The interval count dominates both the sparse exceptional case and
the spacing bound, including k = 3. -/
private theorem mixed_comparison {k N n a h e : ℕ} (hk : 3 ≤ k) (hn : n = k * N)
    (hN : (k + 1) * (k + 2) ≤ N) (hsize : a + h ≤ N / (k + 2) + e)
    (hbound : h + (k + 1) ≤ e →
      2 * n + (k + 2) * (k + 1) * k + 2 * (k + 2) * (k + 1) * e <
        2 * N * (k + 1) + 2 * (k + 2) * (k + 1) * (h + (k + 1))) :
    a ≤ N - intervalFloor k n + k - 2 := by
  subst n
  have hquot := Nat.mul_div_le N (k + 2)
  have hcount : 2 * (k + 1) * a + 4 * (k + 1) < 2 * N + 3 * k * (k + 1) := by
    by_cases he : h + (k + 1) ≤ e
    · apply Nat.lt_of_mul_lt_mul_left (a := k + 2)
      linarith only [hbound he, Nat.mul_le_mul_left (2 * (k + 2) * (k + 1)) hsize,
        Nat.mul_le_mul_left (2 * (k + 1)) hquot, Nat.mul_le_mul_left ((k + 1) * (k + 2)) hk]
    · have ha : a ≤ N / (k + 2) + k := by omega
      have hdiv : k + 1 ≤ N / (k + 2) := (Nat.le_div_iff_mul_le (Nat.succ_pos (k + 1))).mpr hN
      linarith only [Nat.mul_le_mul_left (2 * (k + 1)) ha, hquot, hdiv,
        Nat.mul_le_mul_left (k + 1) hk, hk]
  have hfloor : 2 * (k + 1) * intervalFloor k (k * N) + k * (k + 1) ≤ 2 * (k * N) + 1 := by
    have hkN : k * (k + 1) ≤ k * N :=
      Nat.mul_le_mul_left k ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hN)
    have hdiv := Nat.mul_div_le (k * N - k * (k + 1) / 2) (k + 1)
    unfold intervalFloor
    rw [Nat.mul_assoc 2]
    omega
  have htotal : a + intervalFloor k (k * N) + 2 ≤ N + k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * (k + 1) by omega)
    linarith only [hcount, hfloor]
  omega

/-- The missing multiples and the multiples inside A together occupy at
most N / d places. -/
private theorem mixed_accounting {A : Finset ℕ} {N d : ℕ} (hd : 0 < d)
    (hA : A ⊆ Finset.Icc 1 N) :
    A.card + (multiplesInInterval N d \ A).card ≤
      N / d + (A.filter (fun x => ¬ d ∣ x)).card := by
  have hsub : A.filter (fun x => d ∣ x) ⊆ A ∩ multiplesInInterval N d := by
    intro x hx
    obtain ⟨hxA, hdiv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hA hxA)
    refine Finset.mem_inter.mpr ⟨hxA, Finset.mem_image.mpr
      ⟨x / d, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hxN⟩,
        Nat.mul_div_cancel' hdiv⟩⟩
    exact Nat.div_pos (Nat.le_of_dvd hx1 hdiv) hd
  have hle := Finset.card_le_card hsub
  have hholes := Finset.card_sdiff_add_card_inter (multiplesInInterval N d) A
  rw [Finset.inter_comm, multiplesInInterval_card N hd] at hholes
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => d ∣ x)
  omega

/-- The mixed progression cannot beat the interval witness. The two hypotheses
on nonmultiples follow from completion by distinct multiples. -/
theorem mixed_count {k N n : ℕ} {A : Finset ℕ} (hk : 3 ≤ k) (hn : n = k * N)
    (hN : (k + 1) * (k + 2) ≤ N) (hA : A ⊆ Finset.Icc 1 N)
    (hmod : ∀ x ∈ A.filter (fun x => ¬ (k + 2) ∣ x), (k + 2) ∣ x + n)
    (hdef : ∀ B ⊆ A.filter (fun x => ¬ (k + 2) ∣ x), B.card = k + 1 →
      (∑ b ∈ B, b) ≤ n → n - (∑ b ∈ B, b) ∈ multiplesInInterval N (k + 2) \ A) :
    A.card ≤ N - intervalFloor k n + k - 2 := by
  apply mixed_comparison hk hn hN (mixed_accounting (Nat.succ_pos (k + 1)) hA)
  intro hcard
  have htop (x : ℕ) (hx : x ∈ A.filter (fun x => ¬ (k + 2) ∣ x)) : x + 0 ≤ N :=
    (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hx).1)).2
  simpa only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] using
    mixed_spacing_bound htop hmod hcard hdef

end Erdos361.Reciprocal
