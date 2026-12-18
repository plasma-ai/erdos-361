module

public import Erdos361.Exact.FifthNine
import Erdos361.Exact.FifthNineFew
import all Erdos361.Exact.FifthNineLow
import Erdos361.Exact.FourthLocalNineClass
import Erdos361.Exact.FourthLocalNineExclude
import Erdos361.Exact.FourthLocalNineAccounting
import Erdos361.Exact.FourthLocalNineHigh
import Erdos361.Exact.OuterPairs

/-! # Local counts at the modulo-nine tie at seven thirtieths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- There are at most three exceptional terms. With few
empty pairs at the reflected cutoff they are absent altogether. -/
private theorem fourth_local_nine_prefix {n N u : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (h9 : ¬ 9 ∣ n) (hn : 100000000 ≤ n)
    (hN : N = 7 * (n / 30) ∨ N = 7 * (n / 30) - 1) (hu : n ≡ 6 * u [MOD 9])
    (ha : Avoids A n) (hh : 100000000 * ((multiplesInInterval N 9 \ A).card + 1) ≤ n)
    (ht : 6 ≤ (A.filter fun x => x ≡ u [MOD 9] ∧ x ≤ n / 6 + n / 10000).card) :
    (A ∩ Finset.Icc 1 N).card ≤ n / 30 + 8 ∧
      (N = 7 * (n / 30) - 1 →
        ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card ≤ 10 →
        ∀ x ∈ A ∩ Finset.Icc 1 N, 9 ∣ x ∨ (x ≡ u [MOD 9] ∧ 4 * n ≤ 25 * x)) := by
  let C := A ∩ Finset.Icc 1 N
  let T := (A ∩ Finset.Icc 1 (n / 4)).filter fun x => x ≡ 7 * u [MOD 9] ∨ x ≡ 8 * u [MOD 9]
  have hc := fourth_local_nine_classes h9 hn (by omega) (by omega) hu ha hh ht
  have hf : T.card ≤ 3 := by
    apply fifth_nine_few (N := 8 * (n / 42)) hd h9 hn (Or.inl rfl) hu ha _ ht
    have hle : (multiplesInInterval (8 * (n / 42)) 9 \ A).card ≤
        (multiplesInInterval N 9 \ A).card := by
      apply Finset.card_le_card
      apply Finset.sdiff_subset_sdiff _ (Finset.Subset.refl _)
      exact Finset.image_mono _ (Finset.Icc_subset_Icc_right
        (Nat.div_le_div_right (show 8 * (n / 42) ≤ N by omega)))
    omega
  refine ⟨?_, ?_⟩
  · let B := C \ T
    have hb : B ⊆ A := Finset.sdiff_subset.trans Finset.inter_subset_left
    have hbN : B ⊆ Finset.Icc 1 N := Finset.sdiff_subset.trans Finset.inter_subset_right
    have hclass : ∀ x ∈ B, 9 ∣ x ∨ (x ≡ u [MOD 9] ∧ 4 * n ≤ 25 * x) := by
      intro x hx
      obtain ⟨hxC, hxT⟩ := Finset.mem_sdiff.mp hx
      refine (hc x hxC).imp_right fun h => h.resolve_right fun he => hxT ?_
      obtain ⟨hxA, hxN⟩ := Finset.mem_inter.mp hxC
      have hx4 := Finset.Icc_subset_Icc_right (show N ≤ n / 4 by omega) hxN
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxA, hx4⟩, he⟩
    let E := B.filter (fun x => ¬ 9 ∣ x ∧ x ≤ n / 6)
    have hE : E.card ≤ (multiplesInInterval N 9 \ B).card + 5 := by
      refine fifth_nine_holes (by omega) hu ?_ (Finset.filter_subset _ B) ?_
      · intro D hD
        exact ha D (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hD).trans hb))
      intro x hx
      obtain ⟨hxB, hx9, htop⟩ := Finset.mem_filter.mp hx
      obtain ⟨hmod, hlow⟩ := (hclass x hxB).resolve_left hx9
      exact ⟨hx9, hmod, hlow, htop⟩
    have hcount : B.card + (multiplesInInterval N 9 \ B).card ≤ n / 30 + E.card :=
      fourth_local_nine_accounting hbN hN hd fun x hx => (hclass x hx).imp_right And.left
    have hle : C.card ≤ B.card + T.card := Finset.card_le_card_sdiff_add_card
    change C.card ≤ _
    omega
  · intro he he' x hx
    have h := fourth_local_nine_exclude h9 hn he hu ha hh hf he' x hx
    exact (hc x hx).imp_right fun h' => h'.resolve_right h

/-- The gain at the active cutoff absorbs all eight extra terms. -/
theorem fourth_local_nine_low {n N : ℕ} {A : Finset ℕ} (hd : 60060 ∣ n) (hn : 10 ^ 24 ≤ n)
    (hN : N = 7 * n / 30) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hs : FifthNineDense A N n) :
    A.card ≤ n / 30 + 2 + triangularInverse (n - 4 * N + 5) := by
  obtain ⟨h9, hh, u, hu, ht⟩ := hs
  have hd' := (by decide : 420 ∣ 60060).trans hd
  have hb := (fourth_local_nine_prefix hd' h9 (by omega) (Or.inl (by omega)) hu ha hh ht).1
  rw [Finset.inter_eq_left.mpr hA] at hb
  let L := triangularInverse (n - 4 * N + 5)
  have hL : 6 ≤ L := by
    by_contra! h
    have htri : n - 4 * N + 5 < (L + 1) * (L + 2) / 2 := (triangularInverse_spec _).2
    have := Nat.mul_le_mul (show L + 1 ≤ 6 by omega) (show L + 2 ≤ 7 by omega)
    omega
  change A.card ≤ n / 30 + 2 + L
  omega

/-- The reflected tie is bounded by the plateau count. -/
theorem fourth_local_nine_high {n N : ℕ} {A : Finset ℕ} (hd : 60060 ∣ n) (hn : 10 ^ 24 ≤ n)
    (hN : N = 7 * n / 30 - 1) (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hs : FifthNineDense A N n) : A.card ≤ n / 2 - N + n / 30 + 1 := by
  obtain ⟨h9, hh, u, hu, ht⟩ := hs
  have hd' := (by decide : 420 ∣ 60060).trans hd
  have he : N = 7 * (n / 30) - 1 := by omega
  obtain ⟨hb, hc⟩ := fourth_local_nine_prefix hd' h9 (by omega) (Or.inr he) hu ha hh ht
  have hp := outer_pairs (N := N) (by omega) hA ha
  by_contra! h
  exact h.not_ge (fourth_local_nine_upper_high hd' h9 (by omega) he hu hA ha (hc he (by omega)))

end Erdos361.Reciprocal
