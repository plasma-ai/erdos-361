module

public import Erdos361.Reciprocal.Kneser
public import Erdos361.Reciprocal.LevGeneration
public import Erdos361.Reciprocal.LevLifts
public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

section Stabilizers

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

private theorem add_stabilizerFinset (S : Finset G) : S + stabilizerFinset S = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    have hz' := AddAction.mem_stabilizer_finset'.mp (mem_stabilizerFinset.mp hz) hy
    simpa [add_comm] using hz'
  · intro hx
    exact Finset.mem_add.mpr ⟨x, hx, 0,
      mem_stabilizerFinset.mpr (AddSubgroup.zero_mem _), add_zero x⟩

private theorem stabilizerFinset_add_self (S : Finset G) :
    stabilizerFinset S + stabilizerFinset S = stabilizerFinset S := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    exact mem_stabilizerFinset.mpr (AddSubgroup.add_mem _
      (mem_stabilizerFinset.mp hy) (mem_stabilizerFinset.mp hz))
  · intro hx
    exact Finset.mem_add.mpr ⟨x, hx, 0,
      mem_stabilizerFinset.mpr (AddSubgroup.zero_mem _), add_zero x⟩

private theorem succ_nsmul_stabilizerFinset (S : Finset G) (j : ℕ) :
    (j + 1) • stabilizerFinset S = stabilizerFinset S := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ih, stabilizerFinset_add_self]

private theorem stabilizerFinset_subset_add (S T : Finset G) :
    stabilizerFinset S ⊆ stabilizerFinset (S + T) := by
  intro x hx
  apply mem_stabilizerFinset.mpr
  apply AddAction.mem_stabilizer_finset'.mpr
  intro y hy
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp hy
  exact Finset.mem_add.mpr ⟨x + s,
    AddAction.mem_stabilizer_finset'.mp (mem_stabilizerFinset.mp hx) hs,
    t, ht, add_assoc x s t⟩

private theorem stabilizerFinset_subset_of_add_eq {S H : Finset G}
    (hsat : S + H = S) : H ⊆ stabilizerFinset S := by
  intro x hx
  apply mem_stabilizerFinset.mpr
  apply AddAction.mem_stabilizer_finset'.mpr
  intro y hy
  rw [← hsat]
  exact Finset.mem_add.mpr ⟨y, hy, x, hx, add_comm _ _⟩

private theorem card_nsmul_of_common_stabilizer {Q H : Finset G} (hQ : Q.Nonempty)
    (j : ℕ) (hsat : ∀ i ≤ j, ((i + 1) • Q) + H = (i + 1) • Q)
    (hstab : ∀ i ≤ j, stabilizerFinset ((i + 1) • Q) = H) :
    (j + 1) * Q.card ≤ ((j + 1) • Q).card + j * H.card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := ih (fun i hi => hsat i (by omega)) (fun i hi => hstab i (by omega))
    have hn : ((j + 1) • Q).Nonempty := hQ.nsmul
    have hK := add_kneser hn hQ
    dsimp at hK
    rw [← succ_nsmul, hstab (j + 1) le_rfl, hsat j (by omega)] at hK
    have hQH : Q + H = Q := by simpa using hsat 0 (Nat.zero_le _)
    rw [hQH] at hK
    rw [Nat.succ_mul (j + 1) Q.card, Nat.succ_mul j H.card]
    omega

/-- Kneser's bound for repeated sums, using the stabilizer of the final sum. -/
theorem card_nsmul_add_stabilizer {P : Finset G} (hP : P.Nonempty) (j : ℕ) :
    let H := stabilizerFinset ((j + 1) • P)
    (j + 1) * (P + H).card ≤ ((j + 1) • P).card + j * H.card := by
  dsimp only
  let H := stabilizerFinset ((j + 1) • P)
  let Q := P + H
  have hH : 0 ∈ H := mem_stabilizerFinset.mpr (AddSubgroup.zero_mem _)
  have hQ : Q.Nonempty := by
    obtain ⟨x, hx⟩ := hP
    exact ⟨x, Finset.mem_add.mpr ⟨x, hx, 0, hH, add_zero _⟩⟩
  have hsum (i : ℕ) : (i + 1) • Q = (i + 1) • P + H := by
    dsimp [Q]
    rw [nsmul_add, succ_nsmul_stabilizerFinset]
  have hfull : (j + 1) • Q = (j + 1) • P := by
    rw [hsum, add_stabilizerFinset]
  have hsat (i : ℕ) : (i + 1) • Q + H = (i + 1) • Q := by
    rw [hsum, add_assoc, stabilizerFinset_add_self]
  have hstab (i : ℕ) (hi : i ≤ j) : stabilizerFinset ((i + 1) • Q) = H := by
    apply Finset.Subset.antisymm _ (stabilizerFinset_subset_of_add_eq (hsat i))
    have hsplit : (i + 1) + (j - i) = j + 1 := by omega
    have hle := stabilizerFinset_subset_add ((i + 1) • Q) ((j - i) • Q)
    rwa [← add_nsmul, hsplit, hfull] at hle
  simpa only [hfull] using card_nsmul_of_common_stabilizer hQ j (fun i _ => hsat i) hstab

end Stabilizers

section CosetSums

variable {L : ℕ}

/-- A coset met by the residue set misses at most as many representatives as its saturation does. -/
private theorem card_coset_inter_ge {P H : Finset (ZMod L)} {x : ZMod L} (hx : x ∈ P) :
    H.card ≤ (({x} + H) ∩ P).card + ((P + H) \ P).card := by
  have hs : ({x} : Finset (ZMod L)) + H ⊆ P + H := by
    intro y hy
    obtain ⟨g, hg, a, ha, rfl⟩ := Finset.mem_add.mp hy
    exact Finset.mem_add.mpr ⟨g, (Finset.mem_singleton.mp hg).symm ▸ hx, a, ha, rfl⟩
  have hmono : ((({x} : Finset (ZMod L)) + H) \ P).card ≤ ((P + H) \ P).card :=
    Finset.card_le_card fun _ hy =>
      Finset.mem_sdiff.mpr ⟨hs (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
  have hcard : (({x} : Finset (ZMod L)) + H).card = H.card :=
    Finset.card_singleton_add x H
  have hc := Finset.card_sdiff_add_card_inter (({x} : Finset (ZMod L)) + H) P
  omega

/-- Replace each term by elements in its coset and count their distinct natural sums. -/
private theorem exists_many_coset_sums {B : Finset ℕ} {H : Finset (ZMod L)} {width : ℕ}
    (hzero : 0 ∈ H) (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) (hwidth : 0 < width)
    (hterm : ∀ b ∈ B, ∃ C ⊆ B, width ≤ C.card ∧
      (∀ x ∈ C, (x : ZMod L) ∈ {(b : ZMod L)} + H))
    (xs : List ℕ) (hxs : ∀ x ∈ xs, x ∈ B) :
    ∃ T : Finset ℕ, T.Nonempty ∧ T ⊆ repeatedSumset B xs.length ∧
      xs.length * width + 1 ≤ T.card + xs.length ∧
      (∀ t ∈ T, (t : ZMod L) ∈ {(xs.sum : ZMod L)} + H) := by
  induction xs with
  | nil =>
    refine ⟨{0}, Finset.singleton_nonempty _, by simp, by simp, ?_⟩
    intro t ht
    rcases Finset.mem_singleton.mp ht with rfl
    apply Finset.mem_add.mpr
    exact ⟨0, by simp, 0, hzero, by simp⟩
  | cons b xs ih =>
    have hb := hxs b (by simp)
    obtain ⟨C, hCB, hCcard, hCcoset⟩ := hterm b hb
    obtain ⟨T, hTne, hTB, hTcard, hTcoset⟩ :=
      ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    have hCne : C.Nonempty := Finset.card_pos.mp (hwidth.trans_le hCcard)
    refine ⟨T + C, hTne.add hCne, ?_, ?_, ?_⟩
    · intro t ht
      rw [repeatedSumset, List.length_cons, succ_nsmul]
      obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_add.mp ht
      exact Finset.mem_add.mpr ⟨a, hTB ha, c, hCB hc, rfl⟩
    · have hc := cauchy_davenport_add_of_linearOrder_isCancelAdd hTne hCne
      rw [List.length_cons, Nat.succ_mul]
      omega
    · intro t ht
      obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_add.mp ht
      obtain ⟨u, hu, h, hh, hcasta⟩ := Finset.mem_add.mp (hTcoset a ha)
      obtain ⟨v, hv, g, hg, hcastc⟩ := Finset.mem_add.mp (hCcoset c hc)
      rcases Finset.mem_singleton.mp hu with rfl
      rcases Finset.mem_singleton.mp hv with rfl
      refine Finset.mem_add.mpr ⟨_, Finset.mem_singleton_self _, h + g, hadd h hh g hg, ?_⟩
      rw [List.sum_cons, Nat.cast_add, Nat.cast_add, ← hcasta, ← hcastc]
      ac_rfl

end CosetSums

/-- Lev's one-step growth bound for repeated sums of a normalized set
(https://doi.org/10.1006/jnth.1996.0065, with the addendum
https://doi.org/10.1006/jnth.1997.2128). Each residue supplies a new lift.
When the residue count is too small, Kneser's theorem lets us improve the
count using the integer sums in one newly reached stabilizer coset. -/
theorem lev_growth {B : Finset ℕ} {L : ℕ}
    (hzero : 0 ∈ B) (htop : L ∈ B) (hbounded : B ⊆ Finset.Icc 0 L)
    (hgcd : B.gcd id = 1) (hcard : 3 ≤ B.card) (j : ℕ) :
    (repeatedSumset B j).card + min L ((j + 1) * (B.card - 2) + 1) ≤
      (repeatedSumset B (j + 1)).card := by
  have hL : B.card ≤ L + 1 := (Finset.card_le_card hbounded).trans (by simp)
  let _ : NeZero L := ⟨by omega⟩
  let cast : ℕ → ZMod L := fun x => (x : ZMod L)
  let P := B.image cast
  let U := (j + 1) • P
  let D := repeatedSumset B (j + 1) \ repeatedSumset B j
  have hDcard : D.card + (repeatedSumset B j).card = (repeatedSumset B (j + 1)).card :=
    Finset.card_sdiff_add_card_eq_card (repeatedSumset_subset_succ hzero j)
  suffices hnew : min L ((j + 1) * (B.card - 2) + 1) ≤ D.card by omega
  have hPzero : 0 ∈ P := Finset.mem_image.mpr ⟨0, hzero, by simp [cast]⟩
  have hP : P.Nonempty := ⟨0, hPzero⟩
  have hU : U.Nonempty := hP.nsmul
  have hbase : U.card ≤ D.card := by
    rw [← show D.image cast = U from image_repeatedSumset_sdiff htop j]
    exact Finset.card_image_le
  by_cases hfull : U = Finset.univ
  · have hcardU : U.card = L := by rw [hfull, Finset.card_univ, ZMod.card]
    exact (min_le_left _ _).trans (hcardU ▸ hbase)
  by_cases hlarge : (j + 1) * (B.card - 2) + 1 ≤ U.card
  · exact (min_le_right _ _).trans (hlarge.trans hbase)
  apply (min_le_right _ _).trans
  let H := stabilizerFinset U
  have hH0 : 0 ∈ H := mem_stabilizerFinset.mpr (AddSubgroup.zero_mem _)
  have hUH : U + H = U := add_stabilizerFinset _
  let δ := ((P + H) \ P).card
  have hδ : δ + P.card = (P + H).card := by
    apply Finset.card_sdiff_add_card_eq_card
    exact fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, hH0, add_zero _⟩
  have hK : (j + 1) * (P + H).card ≤ U.card + j * H.card :=
    card_nsmul_add_stabilizer hP j
  have hPcard : P.card = (B.card - 2) + 1 := by
    change (B.image cast).card = _
    rw [show (B.image cast).card = B.card - 1 from card_cast_residues hzero htop hbounded]
    omega
  rw [← hδ, Nat.mul_add, hPcard, Nat.mul_add, Nat.mul_one] at hK
  have hδlt : δ < H.card := by
    by_contra h
    have hle : (j + 1) * H.card ≤ (j + 1) * δ :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.succ_mul j H.card] at hle
    omega
  -- Equality of the successive saturated sumsets would imply full coverage.
  let old := j • P + H
  have holdP : old + P = U := by
    calc
      old + P = U + H := by
        change (j • P + H) + P = ((j + 1) • P) + H
        rw [succ_nsmul, add_right_comm]
      _ = U := hUH
  have holdsub : old ⊆ U := by
    intro x hx
    rw [← holdP]
    exact Finset.mem_add.mpr ⟨x, hx, 0, hPzero, add_zero _⟩
  have hnewcoset : ¬ U ⊆ old := by
    intro h
    have heq := Finset.Subset.antisymm holdsub h
    have hstable : U + P = U := heq ▸ holdP
    exact hfull (eq_univ_of_add_zmod_image_eq_self hgcd hU hstable)
  obtain ⟨z, hz, hzold⟩ := Finset.not_subset.mp hnewcoset
  let W : Finset (ZMod L) := {z} + H
  have hWold : ∀ x ∈ W, x ∉ j • P := by
    intro x hx hxold
    obtain ⟨y, hy, a, ha, rfl⟩ := Finset.mem_add.mp hx
    rw [Finset.mem_singleton.mp hy] at hxold
    apply hzold
    exact Finset.mem_add.mpr ⟨z + a, hxold, -a,
      mem_stabilizerFinset.mpr (AddSubgroup.neg_mem _ (mem_stabilizerFinset.mp ha)), by simp⟩
  -- Use one representative below the top endpoint for each residue of P.
  have hterm (b : ℕ) (hb : b ∈ B) :
      ∃ C ⊆ B, H.card - δ ≤ C.card ∧ (∀ x ∈ C, cast x ∈ {cast b} + H) := by
    let C := (B.erase L).filter fun x => cast x ∈ {cast b} + H
    have hCsub : C ⊆ B.erase L := Finset.filter_subset _ _
    refine ⟨C, hCsub.trans (Finset.erase_subset _ _), ?_,
      fun _ hx => (Finset.mem_filter.mp hx).2⟩
    have hCimg : C.image cast = (({cast b} : Finset (ZMod L)) + H) ∩ P := by
      change C.image cast = _ ∩ B.image cast
      rw [cast_residue_image_erase_top hzero]
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have ⟨hxerase, hxcoset⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_inter.mpr ⟨hxcoset, Finset.mem_image_of_mem cast hxerase⟩
      · intro hy
        obtain ⟨hycoset, hyerase⟩ := Finset.mem_inter.mp hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyerase
        exact Finset.mem_image_of_mem cast (Finset.mem_filter.mpr ⟨hx, hycoset⟩)
    have hCC : (C.image cast).card = C.card :=
      Finset.card_image_of_injOn
        (fun _ hx _ hy hxy => cast_residue_injOn_erase_top hbounded (hCsub hx) (hCsub hy) hxy)
    have hc := card_coset_inter_ge (H := H) (Finset.mem_image_of_mem cast hb)
    rw [← hCimg, hCC] at hc
    exact Nat.sub_le_of_le_add hc
  have hzimage : z ∈ (repeatedSumset B (j + 1)).image cast := by
    rw [image_repeatedSumset]
    exact hz
  obtain ⟨t, ht, htcast⟩ := Finset.mem_image.mp hzimage
  obtain ⟨xs, hlen, hxs, hsum⟩ := mem_repeatedSumset.mp ht
  have hsumcast : cast xs.sum = z := by rw [hsum, htcast]
  obtain ⟨T, _, hTB, hTcard, hTcoset⟩ := exists_many_coset_sums hH0
    (fun _ ha _ hb => mem_stabilizerFinset.mpr
      (AddSubgroup.add_mem _ (mem_stabilizerFinset.mp ha) (mem_stabilizerFinset.mp hb)))
    (show 0 < H.card - δ by omega) hterm xs hxs
  have hTW : ∀ x ∈ T, cast x ∈ W := by
    intro x hx
    have hmem := hTcoset x hx
    change cast x ∈ {cast xs.sum} + H at hmem
    simpa only [hsumcast] using hmem
  have hTD : T ⊆ D := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hlen ▸ hTB hx, ?_⟩
    intro hxold
    have himage := Finset.mem_image_of_mem cast hxold
    rw [image_repeatedSumset] at himage
    exact hWold _ (hTW x hx) himage
  have hcount : (U \ W).card + T.card ≤ D.card :=
    card_repeatedSumset_sdiff_ge htop j hTD (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact hTW y hy)
  have hWcard : W.card = H.card := Finset.card_singleton_add _ _
  have hUcount : U.card ≤ (U \ W).card + H.card := by
    rw [← hWcard]
    exact Finset.card_le_card_sdiff_add_card
  have hwidth : (j + 1) * (H.card - δ) + (j + 1) * δ = (j + 1) * H.card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hδlt.le]
  rw [hlen] at hTcard
  rw [Nat.succ_mul j H.card] at hwidth
  omega

end Erdos361.Reciprocal
