module

public import Erdos361.UpperBound.Anchors.ReceiverFill
public import Erdos361.UpperBound.General.HalfWord
public import Erdos361.UpperBound.Rows.Row19.PairedOrders
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Receiver windows of the `3/11` paired cap

The half-word window cap of `halfWordWindowCap` also keeps the aperiodicity of the doubled
half-word in the stabilizer quotient. Two windows of total mass above `3/11` of a period then
leave less than one fiber of holes at an exceptional order. At the receiver orders 39 and 51
the rank is exactly that of the A14 receiver, every occupied fiber has the receiver's small
deficit, and a unit sends the target to `3`. -/

@[expose] public section

open scoped BigOperators Pointwise

namespace Erdos361.Row19

open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-- The word with `m` copies of each of two entries. -/
private def twoSlotWord {α : Type*} (m : ℕ) (u v : α) : Fin (m + m) → α :=
  Fin.append (fun _ : Fin m => u) (fun _ : Fin m => v)

/-- The sum of a doubled two-slot word counts each input `2 * m` times. -/
private theorem sum_double_twoSlotWord {α : Type*} [AddCommMonoid α] (m : ℕ) (u v : α) :
    (∑ i, Fin.append (twoSlotWord m u v) (twoSlotWord m u v) i) = (2 * m) • (u + v) := by
  simp only [twoSlotWord, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_mul, add_nsmul, nsmul_add]
  ac_rfl

/-- A family sumset is the pointwise sum of the family of finsets. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- Kneser's sumset of an appended word is the sum of the two component sumsets. -/
private theorem sumFinset_append {G : Type} [AddCommMonoid G] [DecidableEq G]
    {j k : ℕ} (A : Fin j → Finset G) (B : Fin k → Finset G) :
    sumFinset (Fin.append A B) = sumFinset A + sumFinset B := by
  simp only [sumFinset_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- **The half-word cap with its quotient word.** The half-word window cap of
`halfWordWindowCap`, which also keeps the aperiodicity of the doubled half-word in the
stabilizer quotient. -/
theorem halfWordWindowCap_aperiodic {S : AddSubmonoid ℕ} {n x U V m : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hm : 0 < m) (hUV : U ≤ V)
    (hbudget : (2 * m) * (U + V) + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧ ¬ e ∣ n ∧
      let U' := (rowResidues S x U).image (ZMod.cast : ZMod x → ZMod e)
      let V' := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
      let X := (∑ _ : Fin m, U') + ∑ _ : Fin m, V'
      0 ∈ U' ∧ U' ⊆ V' ∧ (n : ZMod e) ∉ X + X ∧ Aperiodic (X + X) ∧
      1 + m * (U'.card + V'.card - 2) ≤ X.card ∧
      2 * X.card + halfWordFixedPointCorrection e n ≤ e ∧
      (rowResidues S x U).card ≤ U'.card * (x / e) ∧
      (rowResidues S x V).card ≤ V'.card * (x / e) := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let A := twoSlotWord m U V
  let T := Fin.append A A
  let R := fun i => rowResidues S x (T i)
  have ht : ∑ i, T i = (2 * m) * (U + V) := by
    exact (sum_double_twoSlotWord m U V).trans (Nat.nsmul_eq_mul _ _)
  have hmiss := Shared.wordOmission S n x _ T hn hxS hx (by rwa [ht])
  obtain ⟨e, hex, he, hpre, haper, _, _, hsize⟩ :=
    Shared.kneserZModQuotient x _ R (by omega) (fun i => ⟨0, zero_mem_rowResidues S x (T i)⟩)
  let _ : NeZero e := ⟨he.ne'⟩
  let π : ZMod x → ZMod e := ZMod.cast
  let U' := (rowResidues S x U).image π
  let V' := (rowResidues S x V).image π
  let X := (∑ _ : Fin m, U') + ∑ _ : Fin m, V'
  let B := twoSlotWord m U' V'
  have hzero (t : ℕ) : (0 : ZMod e) ∈ (rowResidues S x t).image π :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x t, ZMod.cast_zero⟩
  have hsub : U' ⊆ V' := Finset.image_subset_image (rowResidues_mono S x hUV)
  have hB (i : Fin (m + m)) : 0 ∈ B i := by
    refine Fin.addCases ?_ ?_ i <;> intro j
    · simpa only [B, twoSlotWord, Fin.append_left] using hzero U
    · simpa only [B, twoSlotWord, Fin.append_right] using hzero V
  have hX : sumFinset B = X := by
    simp only [B, twoSlotWord, X, sumFinset_eq_sum, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right]
  have hproject : (fun i => (R i).image π) = Fin.append B B := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      refine Fin.addCases ?_ ?_ j <;> intro k <;>
        simp only [R, T, A, B, twoSlotWord, Fin.append_left, Fin.append_right, U', V']
  have hXmiss : (n : ZMod e) ∉ X + X := by
    intro h
    apply hmiss
    apply (hpre (n : ZMod x)).mpr
    change π (n : ZMod x) ∈ sumFinset (fun i => (R i).image π)
    rwa [hproject, sumFinset_append, hX, show π (n : ZMod x) = (n : ZMod e) from
      ZMod.cast_natCast hex n]
  have hndvd : ¬ e ∣ n := by
    intro h
    have hXzero : 0 ∈ X := by
      rw [← hX]
      exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, hB, by simp⟩
    apply hXmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr h]
    simpa using Finset.add_mem_add hXzero hXzero
  have hXaper : Aperiodic (X + X) := by
    change Aperiodic (sumFinset (fun i => (R i).image π)) at haper
    rwa [hproject, sumFinset_append, hX] at haper
  have hBaper : Aperiodic (sumFinset B) := by
    rw [hX]
    exact Shared.Aperiodic.of_add hXaper
  have hK := Shared.sum_card_le_of_aperiodic (by omega : 1 ≤ m + m) B
    (fun i => ⟨0, hB i⟩) hBaper
  have hcard : ∑ i, (B i).card = m * (U'.card + V'.card) := by
    simp only [B, twoSlotWord, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_add]
  rw [hcard, hX] at hK
  have htwo : 2 ≤ U'.card + V'.card := by
    have hU : 0 < U'.card := Finset.card_pos.mpr ⟨0, hzero U⟩
    have hV : 0 < V'.card := Finset.card_pos.mpr ⟨0, hzero V⟩
    omega
  have hlower : 1 + m * (U'.card + V'.card - 2) ≤ X.card := by
    have hsplit : m * (U'.card + V'.card - 2) + (m + m) = m * (U'.card + V'.card) := by
      rw [← Nat.mul_two, ← Nat.mul_add, Nat.sub_add_cancel htwo]
    omega
  have hupper : 2 * X.card + halfWordFixedPointCorrection e n ≤ e := by
    have hparity := Shared.halfWordZMod e n X hXmiss
    unfold halfWordFixedPointCorrection
    split
    · exact hparity.1 ‹Odd e›
    · split
      · exact hparity.2 (Nat.not_odd_iff_even.mp ‹¬ Odd e›) ‹Even n›
      · have h := Shared.halfWord X (n : ZMod e) hXmiss
        rw [ZMod.card] at h
        omega
  have hslot {t : ℕ} (h : (rowResidues S x t).card * e ≤ ((rowResidues S x t).image π).card * x) :
      (rowResidues S x t).card ≤ ((rowResidues S x t).image π).card * (x / e) := by
    apply Nat.le_of_mul_le_mul_right _ he
    rwa [Nat.mul_assoc, Nat.div_mul_cancel hex]
  let i₀ : Fin m := ⟨0, hm⟩
  have hU := hslot (t := U) (by
    simpa only [R, T, A, twoSlotWord, Fin.append_left, π] using
      hsize (Fin.castAdd (m + m) (Fin.castAdd m i₀)))
  have hV := hslot (t := V) (by
    simpa only [R, T, A, twoSlotWord, Fin.append_left, Fin.append_right, π] using
      hsize (Fin.castAdd (m + m) (Fin.natAdd m i₀)))
  exact ⟨e, he, hex, hndvd, hzero U, hsub, hXmiss, hXaper, hlower, hupper, hU, hV⟩

/-- The receiver data of one target at order `e`: normalized supports `B ⊆ A` with `0 ∈ B` and
the receiver rank, whose aperiodic fourfold sum misses the normalized target `3`; the
members through the two cutoffs lie in the supports; and every occupied fiber has at most
`receiverDeficitNumerator e / 11` of a fiber of holes. The short cutoff reaches the period. -/
def ReceiverWindow (S : AddSubmonoid ℕ) (n x T₁ T₂ e : ℕ) (A B : Finset (ZMod e))
    (v : (ZMod e)ˣ) : Prop :=
  e ∣ x ∧ x ≤ T₁ ∧ (v : ZMod e) * (n : ZMod e) = 3 ∧ 0 ∈ B ∧ B ⊆ A ∧
    A.card + B.card = Anchors.receiverRank e ∧ (3 : ZMod e) ∉ 4 • A + 4 • B ∧
    Aperiodic (4 • A + 4 • B) ∧
    (∀ z ∈ S, 0 < z → z ≤ T₁ → (v : ZMod e) * (z : ZMod e) ∈ B) ∧
    (∀ z ∈ S, 0 < z → z ≤ T₂ → (v : ZMod e) * (z : ZMod e) ∈ A) ∧
    (∀ r ∈ B, 11 * windowHoles S x e T₁ ((↑v⁻¹ : ZMod e) * r) ≤
      Anchors.receiverDeficitNumerator e * (x / e)) ∧
    (∀ r ∈ A, 11 * windowHoles S x e T₂ ((↑v⁻¹ : ZMod e) * r) ≤
      Anchors.receiverDeficitNumerator e * (x / e))

/-- On multiples of `420` a unit sends the target to `3` at both receiver orders. -/
theorem exists_unit_mul_eq_three {e n : ℕ} (he : e = 39 ∨ e = 51) (h420 : 420 ∣ n)
    (hen : ¬ e ∣ n) : ∃ v : (ZMod e)ˣ, (v : ZMod e) * (n : ZMod e) = 3 := by
  obtain ⟨j, rfl⟩ := h420
  have hne : ((420 * j : ℕ) : ZMod e) ≠ 0 := fun h => hen ((ZMod.natCast_eq_zero_iff _ e).mp h)
  push_cast at hne ⊢
  generalize (j : ZMod e) = J at hne ⊢
  have key : ∀ J : ZMod e, 420 * J ≠ 0 → ∃ v : ZMod e, v * (420 * J) = 3 ∧ ∃ w, v * w = 1 := by
    rcases he with rfl | rfl <;> decide +kernel
  obtain ⟨v, hv, w, hvw⟩ := key J hne
  exact ⟨Units.mkOfMulEqOne v w hvw, hv⟩

/-- Multiplication by a unit keeps a set aperiodic. -/
theorem aperiodic_image_mulLeft {e : ℕ} (v : (ZMod e)ˣ) {Y : Finset (ZMod e)}
    (h : Aperiodic Y) : Aperiodic (Y.image (AddMonoidHom.mulLeft (v : ZMod e))) := by
  intro g hg
  have hsub : ((↑v⁻¹ : ZMod e) * g) +ᵥ Y ⊆ Y := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hz
    have hmem : g + (v : ZMod e) * y ∈ g +ᵥ Y.image (AddMonoidHom.mulLeft (v : ZMod e)) :=
      Finset.mem_vadd_finset.mpr ⟨_, Finset.mem_image_of_mem _ hy, rfl⟩
    rw [hg] at hmem
    obtain ⟨y', hy', hyy⟩ := Finset.mem_image.mp hmem
    simp only [AddMonoidHom.coe_mulLeft] at hyy
    have : (↑v⁻¹ : ZMod e) * g +ᵥ y = y' := by
      rw [vadd_eq_add, ← Units.inv_mul_cancel_left v y', hyy, mul_add,
        Units.inv_mul_cancel_left]
    rwa [this]
  have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_vadd_finset _ _).ge
  have h0 := h _ heq
  simpa using congrArg ((v : ZMod e) * ·) h0

/-- Normalize the quotient supports of an excess at a receiver order by the unit that sends
the target to `3`. -/
theorem receiverWindow_of_supports {S : AddSubmonoid ℕ} {n x T₁ T₂ e : ℕ}
    (he : e = 39 ∨ e = 51) (hex : e ∣ x) (hx : 2 * e ≤ x) (hmin : ∀ z ∈ S, 0 < z → x ≤ z)
    (h420 : 420 ∣ n) (hen : ¬ e ∣ n) {U' V' : Finset (ZMod e)} (h0 : 0 ∈ U') (hsub : U' ⊆ V')
    (hmiss : (n : ZMod e) ∉ 4 • U' + 4 • V') (haper : Aperiodic (4 • U' + 4 • V'))
    (hrank : U'.card + V'.card = Anchors.receiverRank e)
    (hU : ∀ z ∈ S, z ≤ T₁ → (z : ZMod e) ∈ U') (hV : ∀ z ∈ S, z ≤ T₂ → (z : ZMod e) ∈ V')
    (hholes : 11 * (∑ α ∈ U', windowHoles S x e T₁ α + ∑ α ∈ V', windowHoles S x e T₂ α) <
      Anchors.receiverDeficitNumerator e * (x / e)) :
    ∃ A B v, ReceiverWindow S n x T₁ T₂ e A B v := by
  classical
  obtain ⟨v, hv⟩ := exists_unit_mul_eq_three he h420 hen
  let f := AddMonoidHom.mulLeft (v : ZMod e)
  have hinv (r : ZMod e) : (↑v⁻¹ : ZMod e) * f r = r := Units.inv_mul_cancel_left v r
  have hf : Function.Injective f := fun y z h => by
    simpa only [hinv] using congrArg ((↑v⁻¹ : ZMod e) * ·) h
  have hnum : Anchors.receiverDeficitNumerator e ≤ 4 := by
    rcases he with rfl | rfl <;> decide
  have hq : 2 ≤ x / e := (Nat.le_div_iff_mul_le (by omega)).mpr hx
  have hnumq : Anchors.receiverDeficitNumerator e * (x / e) ≤ 4 * (x / e) :=
    Nat.mul_le_mul_right _ hnum
  have h₁ (α : ZMod e) (hα : α ∈ U') : 11 * windowHoles S x e T₁ α ≤
      Anchors.receiverDeficitNumerator e * (x / e) := by
    have : windowHoles S x e T₁ α ≤ ∑ β ∈ U', windowHoles S x e T₁ β :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα
    omega
  have h₂ (α : ZMod e) (hα : α ∈ V') : 11 * windowHoles S x e T₂ α ≤
      Anchors.receiverDeficitNumerator e * (x / e) := by
    have : windowHoles S x e T₂ α ≤ ∑ β ∈ V', windowHoles S x e T₂ β :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα
    omega
  have hT₁ : x ≤ T₁ := by
    by_contra! hlt
    have hfiber : (windowFiber S x e T₁ 0).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y hy z hz => ?_
      have hle {w : ℕ} (hw : w ∈ windowFiber S x e T₁ 0) : w = 0 := by
        obtain ⟨hwW, -, hwS⟩ := Finset.mem_filter.mp hw
        by_contra hw0
        exact absurd ((hmin w hwS (Nat.pos_of_ne_zero hw0)).trans
          (Shared.mem_lastWindow.mp hwW).1) (not_le.mpr hlt)
      rw [hle hy, hle hz]
    have h := h₁ 0 h0
    unfold windowHoles at h
    omega
  have hf3 : (3 : ZMod e) ∉ 4 • V'.image f + 4 • U'.image f := by
    rw [← Finset.image_nsmul, ← Finset.image_nsmul, ← Finset.image_add]
    intro h
    obtain ⟨y, hy, hy3⟩ := Finset.mem_image.mp h
    apply hmiss
    have hyn : y = (n : ZMod e) := hf (show f y = f n from hy3.trans hv.symm)
    rw [← hyn, add_comm]
    exact hy
  refine ⟨V'.image f, U'.image f, v, hex, hT₁, hv,
    Finset.mem_image.mpr ⟨0, h0, map_zero f⟩,
    Finset.image_subset_image hsub, ?_, hf3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hf, add_comm]
    exact hrank
  · rw [← Finset.image_nsmul, ← Finset.image_nsmul, ← Finset.image_add, add_comm]
    exact aperiodic_image_mulLeft v haper
  · exact fun z hz _ hzT => Finset.mem_image_of_mem f (hU z hz hzT)
  · exact fun z hz _ hzT => Finset.mem_image_of_mem f (hV z hz hzT)
  · intro r hr
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hr
    rw [hinv]
    exact h₁ α hα
  · intro r hr
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hr
    rw [hinv]
    exact h₂ α hα

/-- **Dichotomy for one target.** Two windows whose rows together exceed `3/11` of the
period leave more than one fiber of zero-label members at a conductor or literal conductor
order, or give receiver data at order 39 or 51. -/
theorem threeElevenWindow_cases {S : AddSubmonoid ℕ} {n x T₁ T₂ : ℕ}
    (hxS : x ∈ S) (hx : 102 ≤ x) (hmin : ∀ z ∈ S, 0 < z → x ≤ z) (hn : n ∉ S)
    (h420 : 420 ∣ n) (hT : T₁ ≤ T₂) (hbudget : 4 * (T₁ + T₂) + 1 ≤ n + x)
    (hmass : 3 * x < 11 * ((rowResidues S x T₁).card + (rowResidues S x T₂).card)) :
    (∃ e ∈ lowGuards ∪ {18, 25, 27}, 0 < e ∧ e ∣ x ∧
      x / e < (windowFiber S x e T₁ 0).card + (windowFiber S x e T₂ 0).card) ∨
    (∃ A B v, ReceiverWindow S n x T₁ T₂ 39 A B v) ∨
    ∃ A B v, ReceiverWindow S n x T₁ T₂ 51 A B v := by
  classical
  obtain ⟨e, he, hex, hen, h0, hsub, hmiss, haper, hlow, hup, hUc, hVc⟩ :=
    halfWordWindowCap_aperiodic (m := 2) hxS (by omega) hn (by norm_num) hT (by omega)
  have hxq : e * (x / e) = x := Nat.mul_div_cancel' hex
  have hholes (T : ℕ) : ∑ α ∈ (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e),
      windowHoles S x e T α + (rowResidues S x T).card =
        ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card * (x / e) := by
    rw [← Shared.sum_card_windowFiber hxS (by omega) hex, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun α _ => by
        unfold windowHoles
        exact Nat.sub_add_cancel (Shared.card_windowFiber_le_div he hex T α),
      Finset.sum_const, smul_eq_mul]
  have h₁ := hholes T₁
  have h₂ := hholes T₂
  set U' := (rowResidues S x T₁).image (ZMod.cast : ZMod x → ZMod e)
  set V' := (rowResidues S x T₂).image (ZMod.cast : ZMod x → ZMod e)
  have hpair : HalfWordPair e 2 420 (U'.card + V'.card) :=
    ⟨n, h420, hen, U', V', h0, hsub, hmiss, hlow, hup, rfl⟩
  have hkq : (U'.card + V'.card) * (x / e) = U'.card * (x / e) + V'.card * (x / e) :=
    Nat.add_mul _ _ _
  have hlt : 3 * e * (x / e) < 11 * (U'.card + V'.card) * (x / e) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, hxq, hkq]
    omega
  have hk' := Nat.lt_of_mul_lt_mul_right hlt
  rcases threeElevenPair_cases hpair with hk | ⟨hk, hE⟩
  · omega
  have hk₂ := Nat.mul_le_mul_right (x / e) hk
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, hxq, hkq] at hk₂
  have hU (z : ℕ) (hz : z ∈ S) (hzT : z ≤ T₁) : (z : ZMod e) ∈ U' :=
    Finset.mem_image.mpr ⟨(z : ZMod x), natCast_mem_rowResidues hz hzT, ZMod.cast_natCast hex z⟩
  have hV (z : ℕ) (hz : z ∈ S) (hzT : z ≤ T₂) : (z : ZMod e) ∈ V' :=
    Finset.mem_image.mpr ⟨(z : ZMod x), natCast_mem_rowResidues hz hzT, ZMod.cast_natCast hex z⟩
  have hX : ((∑ _ : Fin 2, U') + ∑ _ : Fin 2, V') + ((∑ _ : Fin 2, U') + ∑ _ : Fin 2, V') =
      4 • U' + 4 • V' := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    abel
  rw [hX] at hmiss haper
  have hguards (hE : e ∈ lowGuards ∪ {18, 25, 27}) : ∃ e ∈ lowGuards ∪ {18, 25, 27}, 0 < e ∧
      e ∣ x ∧ x / e < (windowFiber S x e T₁ 0).card + (windowFiber S x e T₂ 0).card := by
    have hz₁ : windowHoles S x e T₁ 0 ≤ ∑ α ∈ U', windowHoles S x e T₁ α :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    have hz₂ : windowHoles S x e T₂ 0 ≤ ∑ α ∈ V', windowHoles S x e T₂ α :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hsub h0)
    have hf₁ := Shared.card_windowFiber_le_div (S := S) he hex T₁ 0
    have hf₂ := Shared.card_windowFiber_le_div (S := S) he hex T₂ 0
    have hw₁ : windowHoles S x e T₁ 0 + (windowFiber S x e T₁ 0).card = x / e := by
      unfold windowHoles
      exact Nat.sub_add_cancel hf₁
    have hw₂ : windowHoles S x e T₂ 0 + (windowFiber S x e T₂ 0).card = x / e := by
      unfold windowHoles
      exact Nat.sub_add_cancel hf₂
    exact ⟨e, hE, he, hex, by omega⟩
  rcases hE with hE | hE | hE
  · exact Or.inl (hguards (Finset.mem_union_left _ hE))
  · exact Or.inl (hguards (Finset.mem_union_right _ hE))
  · rcases (show e = 39 ∨ e = 51 by simpa using hE) with rfl | rfl
    · have hk : U'.card + V'.card = 11 := by omega
      have hkq' : (U'.card + V'.card) * (x / 39) = 11 * (x / 39) := by rw [hk]
      refine Or.inr (Or.inl (receiverWindow_of_supports (Or.inl rfl) hex (by omega) hmin h420
        hen h0 hsub hmiss haper hk hU hV ?_))
      rw [show Anchors.receiverDeficitNumerator 39 = 4 from rfl]
      omega
    · have hk : U'.card + V'.card = 14 := by omega
      have hkq' : (U'.card + V'.card) * (x / 51) = 14 * (x / 51) := by rw [hk]
      refine Or.inr (Or.inr (receiverWindow_of_supports (Or.inr rfl) hex (by omega) hmin h420
        hen h0 hsub hmiss haper hk hU hV ?_))
      rw [show Anchors.receiverDeficitNumerator 51 = 1 from rfl]
      omega

end Erdos361.Row19
