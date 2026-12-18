module

public import Erdos361.Certificates.LowBandsDense.Band5Transport.Supports
public import Erdos361.UpperBound.Outer.LowBands.Band5Prime
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Connecting exceptional prime profiles to the Band 5 certificates -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared Certificates.LowBandsDense Certificates.Band5Transport

/-- A nonzero prime target can be normalized to one. -/
theorem exists_band5_target_normalization {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : ¬ p ∣ n) :
    ∃ σ : ZMod p ≃+ ZMod p, σ (n : ZMod p) = 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨σ, d, hd, hdp, -, hσ⟩ := exists_divisor_target (d := p) hn
  rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl
  · exact ⟨σ, by simpa using hσ⟩
  · exact (lt_irrefl _ hdp).elim

/-- The increasing list of the numerical labels after normalizing the target. -/
def band5Labels {p : ℕ} (A : Finset (ZMod p)) (σ : ZMod p ≃+ ZMod p) : List ℕ :=
  ((A.image σ).image ZMod.val).sort

/-- A listed value is within the modulus and pulls back to an occupied label. -/
theorem mem_band5Labels {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    {σ : ZMod p ≃+ ZMod p} {j : ℕ} :
    j ∈ band5Labels A σ ↔ j < p ∧ σ.symm (j : ZMod p) ∈ A := by
  unfold band5Labels
  rw [Finset.mem_sort]
  constructor
  · intro hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨ZMod.val_lt _, by simpa only [ZMod.natCast_zmod_val, AddEquiv.symm_apply_apply] using hv⟩
  · rintro ⟨hj, hA⟩
    exact Finset.mem_image.mpr ⟨(j : ZMod p), Finset.mem_image.mpr ⟨σ.symm _, hA,
      σ.apply_symm_apply _⟩, ZMod.val_natCast_of_lt hj⟩

/-- The normalized list agrees with the support enumeration including zero. -/
theorem band5Labels_eq_labelList {d : ℕ} [NeZero d] {A : Finset (ZMod d)}
    (σ : ZMod d ≃+ ZMod d) (h0 : 0 ∈ A) :
    band5Labels A σ = 0 :: labelList (A.image σ) := by
  have h0' : (0 : ZMod d) ∈ A.image σ := by simpa using Finset.mem_image_of_mem σ h0
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (Finset.sortedLT_sort _).pairwise
    (List.pairwise_cons.mpr ⟨fun _ h => (labelList_range h).1, labelList_pairwise _⟩)
  intro j
  change j ∈ band5Labels A σ ↔ j ∈ 0 :: labelList (A.image σ)
  rw [mem_band5Labels]
  constructor
  · rintro ⟨hj, hA⟩
    have hmem : (j : ZMod d) ∈ A.image σ :=
      Finset.mem_image.mpr ⟨σ.symm _, hA, σ.apply_symm_apply _⟩
    simpa only [ZMod.val_natCast_of_lt hj] using (mem_iff_val h0' _).mp hmem
  · intro hj
    obtain ⟨hcast, hjd⟩ := cast_mem h0' hj
    obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hcast
    exact ⟨hjd, by simpa only [← hxj, AddEquiv.symm_apply_apply] using hx⟩

/-- Three or four normalized labels form a support for the certificate checker. -/
theorem band5Labels_support {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    (σ : ZMod p ≃+ ZMod p) (h0 : 0 ∈ A) (h3 : 3 ≤ A.card) (h4 : A.card ≤ 4) :
    Certificates.Band5Transport.Support p (band5Labels A σ) := by
  let F := (A.image σ).image ZMod.val
  let B := (F.erase 0).sort
  have hF0 : 0 ∈ F := by
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    exact (mem_band5Labels (A := A) (σ := σ)).mpr
      ⟨Nat.pos_of_ne_zero (NeZero.ne p), by simpa using h0⟩
  have hcard : F.card = A.card := by
    dsimp [F]
    rw [Finset.card_image_of_injective _ (ZMod.val_injective p),
      Finset.card_image_of_injective _ σ.injective]
  have hB : band5Labels A σ = 0 :: B := by
    change F.sort = 0 :: (F.erase 0).sort
    conv_lhs => rw [← Finset.insert_erase hF0]
    exact Finset.sort_insert (· ≤ ·) (fun j _ => Nat.zero_le j) (Finset.notMem_erase _ _)
  have hlen : B.length = A.card - 1 := by
    simp only [B, Finset.length_sort, Finset.card_erase_of_mem hF0, hcard]
  refine ⟨B, hB, by omega, (Finset.sortedLT_sort (F.erase 0)).pairwise, ?_⟩
  intro j hj
  have hjF : j ∈ F.erase 0 := by rwa [← Finset.mem_sort (r := (· ≤ ·))]
  have hjL : j ∈ band5Labels A σ := by rw [hB]; exact List.mem_cons_of_mem 0 hj
  exact ⟨Nat.pos_of_ne_zero (Finset.mem_erase.mp hjF).1, (mem_band5Labels.mp hjL).1⟩

/-- An occupied donor whose shifted threefold sum misses the target gives an actual pair. -/
theorem band5Labels_actual {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    {σ : ZMod p ≃+ ZMod p} {b r : ZMod p} (hσ : σ b = 1)
    (h0 : 0 ∈ A) (h3 : 3 ≤ A.card) (h4 : A.card ≤ 4) (hr : r ∈ A)
    (hmiss : ¬ WordSum A 3 (b - (r + r))) :
    Actual p (band5Labels A σ) (σ r).val := by
  have hr' : (σ r).val ∈ band5Labels A σ :=
    mem_band5Labels.mpr ⟨ZMod.val_lt _,
      by simpa only [ZMod.natCast_zmod_val, AddEquiv.symm_apply_apply] using hr⟩
  refine ⟨band5Labels_support σ h0 h3 h4, hr', ?_⟩
  rintro ⟨i, hi, j, hj, k, hk, hhit⟩
  have hcast := congrArg (fun d : ℕ => (d : ZMod p)) hhit
  rw [ZMod.natCast_mod] at hcast
  push_cast at hcast
  rw [ZMod.natCast_zmod_val] at hcast
  have heq : r + r + (σ.symm (i : ZMod p) + σ.symm (j : ZMod p) + σ.symm (k : ZMod p)) = b := by
    apply σ.injective
    simp only [map_add, AddEquiv.apply_symm_apply, hσ]
    convert hcast using 1
    ring
  refine hmiss ⟨[σ.symm (i : ZMod p), σ.symm (j : ZMod p), σ.symm (k : ZMod p)],
    by simp, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact (mem_band5Labels.mp hi).2
    · exact (mem_band5Labels.mp hj).2
    · exact (mem_band5Labels.mp hk).2
  · simp only [List.sum_cons, List.sum_nil, add_zero]
    rw [← heq]
    abel

/-- Separate the copies of one label from a word. -/
theorem band5_word_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) (i : ℕ) (W : List ℕ) :
    W.count i • f i + ((W.filter (· != i)).map f).sum = (W.map f).sum := by
  induction W with
  | nil => simp
  | cons j W ih =>
    by_cases hj : j = i
    · subst j
      have hfilter : (i :: W).filter (· != i) = W.filter (· != i) :=
        List.filter_cons_of_neg (by simp)
      rw [hfilter, List.count_cons_self, add_nsmul, one_nsmul, List.map_cons, List.sum_cons, ← ih]
      abel
    · have hfilter : (j :: W).filter (· != i) = j :: W.filter (· != i) :=
        List.filter_cons_of_pos (by simp [hj])
      rw [hfilter, List.count_cons_of_ne hj]
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      abel

/-- The recorded shifted target is the target less two copies of the donor label. -/
private theorem cast_band5_shiftedTarget {p : ℕ} [NeZero p] (r : ZMod p) :
    (shiftedTarget p r.val : ZMod p) = 1 - (r + r) := by
  have hle : 2 * r.val % p ≤ 1 + p :=
    (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))).le.trans (Nat.le_add_left _ _)
  rw [shiftedTarget, ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
  ring

/-- A profile with fixed prime labels supplies all inequalities used by the transport checker. -/
theorem band5_physical_of_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} {p : ℕ} [NeZero p] {A : Finset (ZMod p)} {μ z : ZMod p → ℝ}
    {b r : ZMod p} {σ : ZMod p ≃+ ZMod p} (hσ : σ b = 1)
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs' : s ≤ 1 / 5) (has : a ≤ s)
    (hst : s ≤ t) (hL : LabelProfile U S s p μ z)
    (hZ : PositiveLabelOnsets U S s p A z) (hz₀ : z 0 = a) (h0 : 0 ∈ A)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) p ⌊s * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card) :
    Physical p (band5Labels A σ) (σ r).val s t
      (fun j => μ (σ.symm (j : ZMod p))) (fun j => z (σ.symm (j : ZMod p))) := by
  let f (j : ℕ) := σ.symm (j : ZMod p)
  have hf₀ : f 0 = 0 := by simp [f]
  have hσf (j : ℕ) : σ (f j) = j := σ.apply_symm_apply _
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hdvd := hfib.mono fun _ h => h.2.1
  have hperiod : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) :=
    hfib.mono fun _ h => ⟨h.1, h.2.1⟩
  have hfA {j : ℕ} (hj : j ∈ band5Labels A σ) : f j ∈ A := (mem_band5Labels.mp hj).2
  have hwm {W : List ℕ} (hW : ∀ j ∈ W, j ∈ band5Labels A σ) :
      ∀ c ∈ W.map f, c ∈ A := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    exact hfA (hW j hj)
  have hsum (W : List ℕ) : (W.map f).sum = f (label p W) := by
    rw [show W.map f = (W.map fun i : ℕ => (i : ZMod p)).map σ.symm from by simp [List.map_map, f],
      ← map_list_sum, ← Nat.cast_list_sum]
    simp [f, label, ZMod.natCast_mod]
  have hhit (W : List ℕ) (hW : label p W = 1) : (W.map f).sum = b := by
    apply σ.injective
    rw [hsum, hσf, hW, Nat.cast_one, hσ]
  change Physical p (band5Labels A σ) (σ r).val s t (μ ∘ f) (z ∘ f)
  refine ⟨hs, fun j _ => labelMass_nonneg hL _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact ha.trans (hZ.bounds hP hs hp hL (hfA hj)).1
  · intro j hj
    exact (hZ.bounds hP hs hp hL (hfA hj)).2
  · intro j hj
    simpa only [Function.comp_apply, hf₀, hz₀] using (hZ.bounds hP hs hp hL (hfA hj)).1
  · intro W hW
    have hrow := hZ.closure hP hA (W.map f) (hwm fun j hj => (hW.2 j hj).2)
      (by simpa using hW.1)
    rw [hsum, List.map_map] at hrow
    have hmem : label p W ∈ band5Labels A σ ↔ f (label p W) ∈ A := by
      rw [mem_band5Labels]
      exact ⟨And.right, fun h => ⟨Nat.mod_lt _ hp, h⟩⟩
    simpa only [hmem, Function.comp_apply] using hrow
  · intro W hW ht
    have hWsum : σ ((W.map f).sum) = 1 - (σ r + σ r) := by
      rw [hsum, hσf, ht, cast_band5_shiftedTarget]
    have htarget : r + r + (W.map f).sum = b := by
      apply σ.injective
      simp only [map_add, hWsum, hσ]
      abel
    have hrow := band5_shifted_onset_row hP hs has hZ hb hst hp hfib (W.map f)
      (hwm fun j hj => (hW.2 j hj).2) htarget
    simpa only [List.map_map, Function.comp_apply, hf₀, hz₀] using hrow
  · intro i hi j hj hcase
    rcases hcase with hout | ⟨c, hc, d, hd, e, he, hcomp⟩
    · have hfadd : f ((i + j) % p) = f i + f j := by simp [f, ZMod.natCast_mod]
      have hnot : f i + f j ∉ A := fun hin =>
        hout (mem_band5Labels.mpr ⟨Nat.mod_lt _ hp, show f ((i + j) % p) ∈ A by rwa [hfadd]⟩)
      have hrow := hZ.closure hP hA [f i, f j] (by simpa using ⟨hfA hi, hfA hj⟩) (by simp)
      have hfit₁ := (hZ.bounds hP hs hp hL (hfA hi)).2
      have hfit₂ := (hZ.bounds hP hs hp hL (hfA hj)).2
      simp [hnot] at hrow
      dsimp
      linarith
    · refine band5_pair_mass_le hP hs hs' hp hL hA hb hperiod ?_
      refine ⟨[f c, f d, f e], by simp, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hfA hc
        · exact hfA hd
        · exact hfA he
      · apply σ.injective
        simp only [List.sum_cons, List.sum_nil, add_zero, map_add, map_sub, hσf, hσ]
        have hcast := congrArg (fun k : ℕ => (k : ZMod p)) hcomp
        rw [ZMod.natCast_mod] at hcast
        push_cast at hcast
        rw [eq_sub_iff_add_eq]
        convert hcast using 1
        ring
  · intro hd W hW htarget
    have hrow := band5_zero_onset_row hP hs has hp hL hZ h0 hdvd hb
      (by simpa only [Function.comp_apply, hf₀] using hd) (W.map f)
      (hwm fun j hj => (hW.2 j hj).2) (hhit W htarget)
    simpa only [List.map_map, Function.comp_apply, hf₀] using hrow
  · intro i hi _ hd W hW htarget hk
    have hrow := band5_dense_onset_row hP hs hp hL hZ hdvd (hfA hi) hb hd hk
      ((W.filter (· != i)).map f)
      (hwm fun j hj => (hW.2 j (List.mem_of_mem_filter hj)).2)
      ((band5_word_split f i W).trans (hhit W htarget))
    simpa only [List.map_map, Function.comp_apply] using hrow

/-- A normalized support has total mass equal to the scaled profile. -/
theorem sum_band5Labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s : ℝ} {p : ℕ} [NeZero p] {A : Finset (ZMod p)} {μ z : ZMod p → ℝ}
    (hP : IsProfile U S P) (hL : LabelProfile U S s p μ z)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) p ⌊s * n⌋₊ = A) (σ : ZMod p ≃+ ZMod p) :
    ((band5Labels A σ).map fun j : ℕ => μ (σ.symm (j : ZMod p))).sum = p * P s := by
  classical
  rw [← sum_labelMass hP hL, ← Finset.sum_subset (Finset.subset_univ A)
    (fun j _ hj => labelMass_eq_zero_of_notMem hL hA hj)]
  unfold band5Labels
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Finset.sum_image (fun _ _ _ _ h => ZMod.val_injective p h),
    Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
  simp only [ZMod.natCast_zmod_val, AddEquiv.symm_apply_apply]

/-- A checked transport segment bounds the profile of the corresponding wide support. -/
theorem band5_profile_le_transport_segment {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {p : ℕ} {r : ZMod p} {seg : Segment}
    (hbound : ∀ {A : List ℕ} {k : ℕ} {m z : ℕ → ℝ}, Eligible p A k seg.restricted →
      (seg.lo : ℝ) ≤ s → s ≤ (seg.hi : ℝ) → Physical p A k s (seg.top s) m z →
      (A.map m).sum ≤ (seg.slope : ℝ) * s + (seg.intercept : ℝ))
    (hp : p.Prime) (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs' : s ≤ 1 / 5) (has : a ≤ s)
    (hlo : (seg.lo : ℝ) ≤ s) (hhi : s ≤ (seg.hi : ℝ))
    (ht : seg.top s = max (4 / 21 : ℝ) s)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(4 / 21 : ℝ) * n⌋₊ r).card)
    (hwide : ∀ᶠ n : ℕ in U,
      let A := rowResidues (S n) p ⌊s * n⌋₊
      let C := rowResidues (S n) p ⌊max (4 / 21 : ℝ) s * n⌋₊
      3 ≤ A.card ∧ A ⊆ C ∧ C.card ≤ 4 ∧ r ∈ C ∧
        ¬ WordSum C 3 ((n : ZMod p) - (r + r))) :
    (p : ℝ) * P s ≤ (seg.slope : ℝ) * s + (seg.intercept : ℝ) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨A, hA⟩ := exists_eventually_eq_of_finite U
    (fun n : ℕ => rowResidues (S n) p ⌊s * n⌋₊)
  obtain ⟨C, hC⟩ := exists_eventually_eq_of_finite U
    (fun n : ℕ => rowResidues (S n) p ⌊max (4 / 21 : ℝ) s * n⌋₊)
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨n, hnA, hnC, hnb, hnf, hnwide⟩ := (hA.and (hC.and (hb.and (hfib.and hwide)))).exists
  have hgeom : 3 ≤ A.card ∧ A ⊆ C ∧ C.card ≤ 4 ∧ r ∈ C ∧ ¬ WordSum C 3 (b - (r + r)) := by
    simpa only [hnA, hnC, hnb] using hnwide
  obtain ⟨hA3, hAC, hC4, hr, hmiss⟩ := hgeom
  have hA0 : 0 ∈ A := hnA ▸ zero_mem_rowResidues _ _ _
  have hC0 : 0 ∈ C := hnC ▸ zero_mem_rowResidues _ _ _
  have hcard := Finset.card_le_card hAC
  have hApos : ∃ j ∈ A, j ≠ 0 := by
    by_contra! hzero
    have hone : A.card ≤ 1 := Finset.card_le_one_iff.mpr fun hj hk =>
      (hzero _ hj).trans (hzero _ hk).symm
    omega
  obtain ⟨σ, hσ⟩ := exists_band5_target_normalization hp hnf.2.2.1
  rw [hnb] at hσ
  have hvalid : Eligible p (band5Labels A σ) (σ r).val seg.restricted := by
    have hactual := band5Labels_actual hσ hC0 (hA3.trans hcard) hC4 hr hmiss
    cases hm : seg.restricted
    · have hCA : C = A := by
        have hh : seg.top s = s := by simp [Segment.top, hm]
        have hmax := ht.symm.trans hh
        rw [hmax] at hnC
        exact hnC.symm.trans hnA
      simpa only [Eligible, Bool.false_eq_true, ite_false, hCA] using hactual
    · refine ⟨band5Labels_support σ hA0 hA3 (hcard.trans hC4), band5Labels C σ, hactual, ?_⟩
      intro j hj
      exact mem_band5Labels.mpr ⟨(mem_band5Labels.mp hj).1, hAC (mem_band5Labels.mp hj).2⟩
  have hperiod : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) :=
    hfib.mono fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨μ, z, hL, hZ, hz₀⟩ := exists_band5_labelOnsets hP hs hA hperiod hApos
  have hst : s ≤ seg.top s := ht ▸ le_max_right _ _
  have hf := eventually_halfFull_mono (t' := seg.top s) (ht ▸ le_max_left _ _) hfib
  have hphysical := band5_physical_of_profile hσ hP hs hs' has hst hL hZ hz₀ hA0 hA hb
    (hf.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)
  simpa only [sum_band5Labels hP.toIsProfile hL hA σ] using hbound hvalid hlo hhi hphysical

end Erdos361
