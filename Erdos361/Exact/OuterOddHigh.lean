module

public import Erdos361.Exact.OuterOddHighEdge
import Erdos361.Exact.OuterOddHighShift
import Erdos361.Exact.OuterPairs
import Mathlib.Data.Finset.Max

/-!
# Complementary bound for the odd progression at the outer join

The largest even term pays for the odd sites near the cutoff by
forcing empty pairs below the lower boundary chains. The remaining
odd sites and every even term fit the original interval count, up
to the separate empty pairs forced at the lower boundary.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- When the final interval is long, the small number of evens
fits in its place. Otherwise a site below U is paid for by a hole
or an empty pair near or beyond twice U. -/
private theorem outer_odd_earlier {k n U D N T v e : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hke : 2 ∣ k) (hn : n = (k + 2) * U) (hu : U = (k + 1) * D)
    (hN : N + 1 = U + 2 * D) (ha : Avoids A n) (hT : 1000 * (k + 2) * T ≤ D)
    (ho : ∀ x ∈ A, x ≤ N → x % 2 = 1 → U ≤ x + T)
    (hve : v % 2 = 0) (hev : e ≤ v / 2) (hec : e ≤ D / 100) :
    ((A ∩ Icc 1 (N - v)).filter (fun x => x % 2 = 1)).card + e ≤ D +
      ((Ioc N (n / 2)).filter (fun x => 8 * U < 4 * x + D ∧ x ∉ A ∧ n - x ∉ A)).card := by
  let M := N - v
  let C := (A ∩ Icc 1 M).filter (fun x => x % 2 = 1)
  change C.card + e ≤ _
  by_cases hc : C.Nonempty
  · let t := C.min' hc
    obtain ⟨ht, hodd⟩ := mem_filter.mp (show t ∈ C from min'_mem C hc)
    obtain ⟨htA, htI⟩ := mem_inter.mp ht
    have htM := mem_Icc.mp htI
    have hMv : M + v = N := by unfold M at *; omega
    have hnear := ho t htA (by omega) hodd
    let B := (Icc t M).filter (fun x => x % 2 = 1)
    have hsub : C ⊆ B ∩ A := by
      intro y hy
      have hty : t ≤ y := min'_le C y hy
      obtain ⟨hy, hyodd⟩ := mem_filter.mp hy
      obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hty, (mem_Icc.mp hyI).2⟩, hyodd⟩, hyA⟩
    have hmaps : Set.MapsTo (fun x => x / 2) B (Ico (t / 2) ((M + 1) / 2)) := by
      intro x hx
      obtain ⟨hxI, hxodd⟩ := mem_filter.mp hx
      have := mem_Icc.mp hxI
      change x / 2 ∈ Ico (t / 2) ((M + 1) / 2)
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun x => x / 2) B := by
      intro x hx y hy h
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      change x / 2 = y / 2 at h
      omega
    have hsize := card_le_card_of_injOn _ hmaps hinj
    rw [Nat.card_Ico] at hsize
    have hcount := card_le_card hsub
    have hsplit := card_sdiff_add_card_inter B A
    rcases le_or_gt U t with htlo | htlo
    · omega
    rw [Nat.mul_assoc] at hT
    have hsmall : T ≤ (k + 2) * T := Nat.le_mul_of_pos_left T (by omega)
    rcases le_or_gt (U + D / 2) M with hM | hM
    · have hd := Nat.mul_le_mul_left (k + 2) (show U - t ≤ T by omega)
      have hU : 7 * D ≤ U := hu ▸ Nat.mul_le_mul_right D (by omega : 7 ≤ k + 1)
      have hpay : (U - t + 1) / 2 ≤ (B \ A).card +
          ((Ioc N (n / 2)).filter (fun x => 8 * U < 4 * x + D ∧ x ∉ A ∧ n - x ∉ A)).card :=
        outer_odd_high_edge (by omega : 8 ≤ k + 2) (by omega) hn hU hN hM htlo (by omega)
          ha htA hodd
      omega
    · omega
  · rw [not_nonempty_iff_eq_empty.mp hc, card_empty]
    omega

/-- At the reflected join the odd progression cannot exceed the
order-(k+1) interval count, for every even k at least six. -/
theorem outer_odd_high {k n U V D N T : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hke : 2 ∣ k) (hn : n = (k + 2) * U) (hu : U = (k + 1) * D)
    (hv : V = U + D) (hN : N + 1 = U + 2 * D)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n) (hT : 1000 * (k + 2) * T ≤ D)
    (hH : 10 * (k + 2) * ((k + 2) * (((Ioc U N).filter (fun x => x % 2 = 1) \ A).card +
      k + 2)) ≤ T)
    (ho : ∀ x ∈ A, x ≤ N → x % 2 = 1 → U ≤ x + T)
    (he : ∀ x ∈ A, x ≤ N → x % 2 = 0 → x ≤ 2 * D + T)
    (hec : ((A ∩ Icc 1 N).filter (fun x => x % 2 = 0)).card ≤ D / 100) :
    A.card ≤ n / 2 - N + (V - U) := by
  let C := A ∩ Icc 1 N
  let E := C.filter (fun x => x % 2 = 0)
  let v := (insert 0 E).max' (insert_nonempty _ _)
  have hvE : v = 0 ∨ v ∈ E := mem_insert.mp (max'_mem _ (insert_nonempty 0 E))
  have hE : ∀ x ∈ E, 1 ≤ x ∧ x ≤ v ∧ x % 2 = 0 := by
    intro x hx
    have hle : x ≤ v := le_max' _ x (mem_insert_of_mem hx)
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    exact ⟨(mem_Icc.mp (mem_inter.mp hx).2).1, hle, he⟩
  have hev : E.card ≤ v / 2 := by
    rw [← show (Ioc 0 (v / 2)).card = v / 2 by rw [Nat.card_Ioc, Nat.sub_zero]]
    apply card_le_card_of_injOn (fun x : ℕ => x / 2)
    · intro x hx
      have := hE x hx
      change x / 2 ∈ Ioc 0 (v / 2)
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    intro x hx y hy h
    have := hE x hx
    have := hE y hy
    change x / 2 = y / 2 at h
    omega
  have hve : v % 2 = 0 := hvE.elim (by omega) (fun h => (hE v h).2.2)
  let B := (A ∩ Icc 1 (N - v)).filter (fun x => x % 2 = 1)
  let F := (A ∩ Ioc (N - v) N).filter (fun x => x % 2 = 1)
  have hsub : C ⊆ (B ∪ E) ∪ F := by
    intro x hx
    obtain ⟨hx, hi⟩ := mem_inter.mp hx
    have := mem_Icc.mp hi
    simp only [B, E, F, C, mem_union, mem_filter, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    omega
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  let L := (Ioc N (n / 2)).filter (fun x => 4 * x + D ≤ 8 * U ∧ x ∉ A ∧ n - x ∉ A)
  let R := (Ioc N (n / 2)).filter (fun x => 8 * U < 4 * x + D ∧ x ∉ A ∧ n - x ∉ A)
  have hleft : F.card ≤ L.card := by
    rcases hvE with h | h
    · have hz : F = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        have := mem_Ioc.mp (mem_inter.mp (mem_filter.mp hx).1).2
        omega
      simp [hz]
    obtain ⟨hi, _⟩ := mem_filter.mp h
    obtain ⟨hvA, hm⟩ := mem_inter.mp hi
    obtain ⟨hv0, hvN⟩ := mem_Icc.mp hm
    exact outer_odd_high_shift hk hke hn hu hN ha hT hH hvA hve hv0 (he v hvA hvN hve)
  have hright : B.card + E.card ≤ D + R.card :=
    outer_odd_earlier hk hke hn hu hN ha hT ho hve hev hec
  have hdis : Disjoint L R := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_filter.mp hy).2.1.not_ge (mem_filter.mp hx).2.1
  have hp : L ∪ R ⊆ (Ioc N (n / 2)).filter (fun x => x ∉ A ∧ n - x ∉ A) := by
    intro x hx
    rcases mem_union.mp hx with h | h <;>
      exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
  have hslots := card_le_card hp
  rw [card_union_of_disjoint hdis] at hslots
  have hU := Nat.mul_le_mul_right D (show 7 ≤ k + 1 by omega)
  have hnU := Nat.mul_le_mul_right U (show 8 ≤ k + 2 by omega)
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  change A.card + _ ≤ C.card + _ at hpairs
  omega

end Erdos361.Reciprocal
