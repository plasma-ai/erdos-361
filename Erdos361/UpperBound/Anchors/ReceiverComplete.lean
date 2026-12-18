module

public import Erdos361.UpperBound.Anchors.Receiver
public import Erdos361.Certificates.T4Receivers.Cells
import Erdos361.Certificates.T4Receivers.PairCensusSound
import Erdos361.Certificates.T4Receivers.PairData.Order39
import Erdos361.Certificates.T4Receivers.PairData.Order51
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Certified receiver comparisons at orders 39 and 51 -/

@[expose] public section

open scoped BigOperators Pointwise
open Filter

namespace Erdos361.Anchors

open Certificates.T4Receivers

private theorem kneser_add_card {e : ℕ} [NeZero e] {A B : Finset (ZMod e)}
    (hA : A.Nonempty) (hB : B.Nonempty) (haper : Aperiodic (A + B)) :
    A.card + B.card ≤ (A + B).card + 1 := by
  have h := Shared.kneser A B hA hB
  rw [(Shared.aperiodic_iff_addStab_eq_bot _).mp haper] at h
  have hbot : OpenMathAgents.subFin (⊥ : AddSubgroup (ZMod e)) = {0} := by
    ext x
    simp [OpenMathAgents.mem_subFin]
  simpa [hbot] using h

/-- For an admissible receiver pair the mixed sum has exactly one fewer label than
the sum of its input ranks. Kneser's lower bound and the odd half-word upper bound coincide. -/
theorem receiver_mixed_card {e : ℕ} [NeZero e] {A B : Finset (ZMod e)}
    (he : e = 39 ∨ e = 51) (hz : 0 ∈ B) (hBA : B ⊆ A)
    (hrank : A.card + B.card = receiverRank e)
    (hmiss : (3 : ZMod e) ∉ 4 • A + 4 • B) (haper : Aperiodic (4 • A + 4 • B)) :
    (A + B).card = receiverRank e - 1 := by
  let C := A + B
  have hfour : 4 • A + 4 • B = (C + C) + (C + C) := by rw [← nsmul_add]; dsimp [C]; abel
  rw [hfour] at haper hmiss
  have haper₂ : Aperiodic (C + C) := Shared.Aperiodic.of_add haper
  have haper₁ : Aperiodic C := Shared.Aperiodic.of_add haper₂
  have hC₀ : 0 ∈ C := by simpa [C] using Finset.add_mem_add (hBA hz) hz
  have hlow : A.card + B.card ≤ C.card + 1 :=
    kneser_add_card ⟨0, hBA hz⟩ ⟨0, hz⟩ haper₁
  have hdouble := kneser_add_card ⟨0, hC₀⟩ ⟨0, hC₀⟩ haper₂
  have hodd : Odd e := by rcases he with rfl | rfl <;> decide
  have hcap := (Shared.halfWordZMod e 3 (C + C) (by simpa using hmiss)).1 hodd
  change C.card = _
  rcases he with rfl | rfl <;> norm_num [receiverRank] at hrank ⊢ <;> omega

private theorem labels_eq_maskSet (e mask : ℕ) [NeZero e] : labels e mask = maskSet e mask := by
  ext r
  simp only [mem_labels, mem_maskSet, maskMem_eq_testBit]

private def cellKeys (e : ℕ) : List (ℕ × ℕ) :=
  (pairTrees e).map (fun item => (item.1.long, item.1.short))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rawPairs39_listed : rawPairs39.all (cellKeys 39).contains = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rawPairs51_listed : rawPairs51.all (cellKeys 51).contains = true := by
  decide +kernel

/-- Every admissible pair of support ranks has a checked receiver subdivision. -/
theorem receiverPairsComplete {e : ℕ} [NeZero e] {A B : Finset (ZMod e)}
    (he : e = 39 ∨ e = 51) (hz : 0 ∈ B) (hBA : B ⊆ A)
    (hrank : A.card + B.card = receiverRank e) (hlong : A.card ≤ receiverLongRank e)
    (hmiss : (3 : ZMod e) ∉ 4 • A + 4 • B) (haper : Aperiodic (4 • A + 4 • B)) :
    ∃ ab, Listed e ab ∧ labels e ab.long = A ∧ labels e ab.short = B := by
  have he₃ : 3 < e := by rcases he with rfl | rfl <;> decide
  have hC := receiver_mixed_card he hz hBA hrank hmiss haper
  have hzero : (0 : ZMod e) ∈ A + B := by simpa using Finset.add_mem_add (hBA hz) hz
  have hfour : 4 • A + 4 • B = ((A + B) + (A + B)) + ((A + B) + (A + B)) := by
    rw [← nsmul_add]
    abel
  rw [hfour] at hmiss
  obtain ⟨mask, hm, hmask⟩ := rootSearch_complete he₃ hzero hmiss
  have hcert (pairs : List (ℕ × ℕ)) (hp : checkPairs e (receiverRank e)
      (receiverLongRank e) mask pairs = true) (hmatch : pairs.all (cellKeys e).contains = true) :
      ∃ ab, Listed e ab ∧ labels e ab.long = A ∧ labels e ab.short = B := by
    obtain ⟨ab, hab, ha, hb⟩ := checkPairs_complete pairs hmask hz hBA hrank hlong hp
    have hkey : ab ∈ cellKeys e := List.contains_iff_mem.mp (List.all_eq_true.mp hmatch ab hab)
    obtain ⟨⟨item, tr⟩, htr, heq⟩ := List.mem_map.mp hkey
    have ha' := congrArg Prod.fst heq
    have hb' := congrArg Prod.snd heq
    change item.long = ab.1 at ha'
    change item.short = ab.2 at hb'
    refine ⟨item, List.mem_map.mpr ⟨(item, tr), htr, rfl⟩, ?_, ?_⟩
    · rwa [labels_eq_maskSet, ha']
    · rwa [labels_eq_maskSet, hb']
  rcases he with rfl | rfl
  · norm_num [receiverRank] at hC
    rw [hC] at hm
    change mask ∈ searchSumSupports 39 9 1 initial at hm
    rw [searchSumSupports39] at hm
    exact hcert rawPairs39 (List.all_eq_true.mp checkPairs39 mask hm) rawPairs39_listed
  · norm_num [receiverRank] at hC
    rw [hC] at hm
    change mask ∈ searchSumSupports 51 12 1 initial at hm
    rw [searchSumSupports51] at hm
    exact hcert rawPairs51 (List.all_eq_true.mp checkPairs51 mask hm) rawPairs51_listed

/-- The complete pair and subdivision certificates give the receiver score on every
admissible branch. -/
theorem receiverScoreBound : ReceiverScoreBound := by
  intro e _ A B a s t u lam he ha ha' hat htu hu hs hus hs' hzero hBA hrank hlong hmiss haper ho
  obtain ⟨ab, hlisted, hA, hB⟩ := receiverPairsComplete he hzero hBA hrank hlong hmiss haper
  exact listed_score he hlisted ⟨ha, ha', hat, htu, hu, hs, hus, hs'⟩
    (by simpa only [hA, hB] using ho)

/-- **A14.** The checked receiver pairs and subdivisions exclude each dense exceptional branch
by the exact order-specific margin. -/
theorem g22Receiver_checked {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t u : ℝ} {e : ℕ}
    {v : (ZMod e)ˣ} {A B : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (he : e = 39 ∨ e = 51) (ha : 1 / 50 ≤ a) (ha' : a ≤ 1 / 25)
    (hat : a ≤ t) (htu : t ≤ u) (hu : t + u = (1 + a) / 4)
    (hs : 2 / 9 ≤ s) (hus : u ≤ s) (hs' : s ≤ 5 / 21)
    (hzero : 0 ∈ B) (hBA : B ⊆ A) (hrank : A.card + B.card = receiverRank e)
    (hlong : A.card ≤ receiverLongRank e) (hmiss : (3 : ZMod e) ∉ 4 • A + 4 • B)
    (haper : Aperiodic (4 • A + 4 • B)) (hbranch : ReceiverBranch U S e v A B a t u) :
    P s ≤ subquarterBenchmark s - receiverMargin e :=
  g22Receiver receiverScoreBound hP he ha ha' hat htu hu hs hus hs' hzero hBA hrank hlong hmiss
    haper hbranch

end Erdos361.Anchors
