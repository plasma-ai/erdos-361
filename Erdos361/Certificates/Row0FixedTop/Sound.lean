module

public import Erdos361.Certificates.Row0FixedTop.Checker
public import Erdos361.Certificates.Row0Missing13.CensusMasks
import Erdos361.Certificates.Kernel

/-! # Soundness of the fixed-top pair search -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row0FixedTop

open Row0Missing13.CensusKernel

variable {d b : ℕ} [NeZero d]

/-- The reduced residue of `k` copies of a label is that multiple. -/
private theorem cast_mod_mul (k : ℕ) (v : ZMod d) :
    (((k * v.val) % d : ℕ) : ZMod d) = (k : ZMod d) * v := by
  rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]

/-- A label outside a represented support that passes the leaf test reaches the target with
one to three copies of itself. -/
theorem extraBlocked_sound {sums : Sums} {W : Finset (ZMod d)} (h : Represents sums W)
    (hb : b < d) {v : ZMod d} (hv : v ∉ W) (hblock : extraBlocked d b sums v.val = true) :
    (b : ZMod d) ∈ v +ᵥ power 3 W ∨ (b : ZMod d) ∈ (v + v) +ᵥ power 2 W ∨
      (b : ZMod d) ∈ (v + v + v) +ᵥ W := by
  have hv' : sums.one.testBit v.val = false := by
    by_contra hc
    exact hv (h.one ▸ mem_decode.mpr (Bool.eq_true_of_not_eq_false hc))
  have hpos := NeZero.pos d
  simp only [extraBlocked, hv', Bool.false_or, Bool.or_eq_true, nat_mod, Nat.mul_eq] at hblock
  rcases hblock with (h₃ | h₂) | h₁
  · left
    have hm := (natCast_mem_decode hb).mpr h₃
    rwa [decode_rotate h.three_lt (Nat.mod_lt _ hpos), h.three, ZMod.natCast_mod,
      ZMod.natCast_zmod_val] at hm
  · right; left
    have hm := (natCast_mem_decode hb).mpr h₂
    rwa [decode_rotate h.two_lt (Nat.mod_lt _ hpos), h.two, cast_mod_mul, Nat.cast_ofNat,
      two_mul] at hm
  · right; right
    have hm := (natCast_mem_decode hb).mpr h₁
    rwa [decode_rotate h.one_lt (Nat.mod_lt _ hpos), h.one, cast_mod_mul,
      show ((3 : ℕ) : ZMod d) * v = v + v + v by push_cast; ring] at hm

/-- Every support between a represented prefix and the labels from `start` on, of the searched
rank and omitting the target fourfold, makes every outside label reach the target. -/
theorem search_sound {size : ℕ} (hb : b < d) :
    ∀ (fuel : ℕ) (sums : Sums) (start : ℕ) (P W : Finset (ZMod d)),
      search d b size fuel sums start = true → Represents sums P →
      (∀ z ∈ P, z.val < start) → P ⊆ W → (∀ z ∈ W, z ∉ P → start ≤ z.val) →
      W.card = size → (b : ZMod d) ∉ power 4 W → ∀ v ∉ W,
        (b : ZMod d) ∈ v +ᵥ power 3 W ∨ (b : ZMod d) ∈ (v + v) +ᵥ power 2 W ∨
          (b : ZMod d) ∈ (v + v + v) +ᵥ W := by
  intro fuel
  induction fuel with
  | zero =>
    intro sums start P W h
    simp [search] at h
  | succ fuel ih =>
    intro sums start P W h hP hlt hPW hstart hcard hmiss v hv
    have hPcard : P.card = rank d sums.one := by rw [← hP.one, card_decode]
    by_cases hr : rank d sums.one = size
    · have hPeq : P = W :=
        Finset.eq_of_subset_of_card_le hPW (by rw [hcard, hPcard, hr])
      subst hPeq
      simp only [search, hr, Nat.beq_refl, Bool.cond_true] at h
      exact extraBlocked_sound hP hb hv (List.all_eq_true.mp h v.val (List.mem_range.mpr v.val_lt))
    · have hbeq : Nat.beq (rank d sums.one) size = false := by
        rw [Bool.eq_false_iff]
        exact fun h' => hr (Nat.eq_of_beq_eq_true h')
      simp only [search, hbeq, Bool.cond_false] at h
      have hQ : (W.filter (· ∉ P)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
        have hWP : W ⊆ P := fun z hz => by simpa using hempty hz
        exact hr (by rw [← hPcard, le_antisymm (Finset.card_le_card hPW)
          (Finset.card_le_card hWP), hcard])
      obtain ⟨z, hzQ, hzmin⟩ := Finset.exists_min_image _ ZMod.val hQ
      obtain ⟨hzW, hzP⟩ := Finset.mem_filter.mp hzQ
      have hzstart := hstart z hzW hzP
      have hmem : z.val ∈ List.range' start (Nat.sub d start) :=
        List.mem_range'_1.mpr ⟨hzstart, by have := z.val_lt; change _ < start + (d - start); omega⟩
      have hstep := List.all_eq_true.mp h z.val hmem
      have hP' := hP.extend z.val_lt
      rw [ZMod.natCast_zmod_val] at hP'
      have hsub : insert z P ⊆ W := Finset.insert_subset_iff.mpr ⟨hzW, hPW⟩
      have hfour : (extend d sums z.val).four.testBit b = false := by
        by_contra hc
        have hm := (natCast_mem_decode hb).mpr (Bool.eq_true_of_not_eq_false hc)
        rw [hP'.four] at hm
        exact hmiss (power_mono hsub 4 hm)
      simp only [hfour, Bool.false_or] at hstep
      refine ih _ _ (insert z P) W hstep hP' ?_ hsub ?_ hcard hmiss v hv
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_le ((hlt y hy).le.trans hzstart)
      · intro y hyW hyP
        have hyP' : y ∉ P := fun h' => hyP (Finset.mem_insert_of_mem h')
        have hle := hzmin y (Finset.mem_filter.mpr ⟨hyW, hyP'⟩)
        have hne : z.val ≠ y.val := fun h' =>
          hyP (Finset.mem_insert.mpr (Or.inl (ZMod.val_injective d h').symm))
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hle hne)

/-- The root masks represent `{0}`. -/
theorem rootSums_represents : Represents rootSums ({0} : Finset (ZMod d)) := by
  have hpos := NeZero.pos d
  have hone : decode d 1 = {0} := by
    rw [show (1 : ℕ) = bit 0 from rfl, decode_bit hpos, Nat.cast_zero]
  have hlt : (1 : ℕ) < 2 ^ d := Nat.one_lt_two_pow (NeZero.ne d)
  have hpow (n : ℕ) : power (n + 1) ({0} : Finset (ZMod d)) = {0} := by
    induction n with
    | zero => exact power_one _
    | succ n ih =>
      change power (n + 1) _ + _ = _
      rw [ih, Finset.singleton_add_singleton, add_zero]
  exact ⟨hone, (hpow 1).symm ▸ hone, (hpow 2).symm ▸ hone, (hpow 3).symm ▸ hone, hlt, hlt, hlt,
    hlt⟩

/-- A passing case leaves no support of at least the searched rank, containing zero and
omitting the target fourfold, with an extra label avoiding the target in all three words. -/
theorem pairOK_sound (hok : pairOK d b = true) (hb : b < d) (hsize : 1 ≤ pairRank d - 1)
    {W : Finset (ZMod d)} (h0 : (0 : ZMod d) ∈ W) (hcard : pairRank d - 1 ≤ W.card)
    (hmiss : (b : ZMod d) ∉ power 4 W) {v : ZMod d} (hv : v ∉ W)
    (h₁ : (b : ZMod d) ∉ v +ᵥ power 3 W) (h₂ : (b : ZMod d) ∉ (v + v) +ᵥ power 2 W)
    (h₃ : (b : ZMod d) ∉ (v + v + v) +ᵥ W) : False := by
  obtain ⟨W₀, h0W₀, hW₀W, hW₀card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.singleton_subset_iff.mpr h0) (by simpa using hsize) hcard
  have hstart (z : ZMod d) (hz : z ∈ W₀) (hz0 : z ∉ ({0} : Finset (ZMod d))) : 1 ≤ z.val := by
    rw [Finset.mem_singleton] at hz0
    exact Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero z).mpr hz0)
  rcases search_sound hb d rootSums 1 {0} W₀ hok rootSums_represents
      (fun z hz => by simp [Finset.mem_singleton.mp hz]) h0W₀ hstart hW₀card
      (fun h => hmiss (power_mono hW₀W 4 h)) v (fun h => hv (hW₀W h)) with h | h | h
  · exact h₁ (Finset.vadd_finset_subset_vadd_finset (power_mono hW₀W 3) h)
  · exact h₂ (Finset.vadd_finset_subset_vadd_finset (power_mono hW₀W 2) h)
  · exact h₃ (Finset.vadd_finset_subset_vadd_finset hW₀W h)

end Erdos361.Certificates.Row0FixedTop
