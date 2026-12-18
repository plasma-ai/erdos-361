module

public import Erdos361.Reciprocal.RepeatedSumset
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting in residue classes and in submonoids

These statements hold for every finite set of natural numbers and every submonoid. A set in one
class modulo `d` inside an interval is counted by the interval length over `d`. Two members of a
submonoid that sum to an omitted multiple of `d` cannot both lie in it, so at most half of the
multiples of `d` below the omission belong to it. A repeated sum on a dilated translate stays in
the submonoid. A target with the predecessor power of `p` as its exact `p`-part is reached from
any non-multiple of `p ^ v` by a small multiplier, and a target divisible by `gcd(x, d)` is
reached from `x` modulo `d` by some multiplier. -/

@[expose] public section

namespace Erdos361

/-- A set of naturals in `[a, b]` in the class of `a` modulo `d` has at most `(b - a) / d + 1`
points. -/
theorem card_le_div_add_one {T : Finset ℕ} {a b d : ℕ}
    (hT : ∀ m ∈ T, a ≤ m ∧ m ≤ b ∧ m ≡ a [MOD d]) : T.card ≤ (b - a) / d + 1 := by
  have hdvd (m : ℕ) (hm : m ∈ T) : d ∣ m - a :=
    (Nat.modEq_iff_dvd' (hT m hm).1).mp (hT m hm).2.2.symm
  calc T.card ≤ (Finset.range ((b - a) / d + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun m => (m - a) / d)
        · intro m hm
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le
            (Nat.div_le_div_right (by have := hT m hm; omega)))
        · intro m hm m' hm' heq
          have h₁ := Nat.div_mul_cancel (hdvd m hm)
          have h₂ := Nat.div_mul_cancel (hdvd m' hm')
          simp only at heq
          have := hT m hm
          have := hT m' hm'
          rw [heq] at h₁
          omega
    _ = (b - a) / d + 1 := Finset.card_range _

/-- A set of naturals in `(a, b]` in the class of `a` modulo `d` has at most `(b - a) / d`
points. -/
theorem card_le_div {T : Finset ℕ} {a b d : ℕ} (hd : 0 < d)
    (hT : ∀ m ∈ T, a < m ∧ m ≤ b ∧ m ≡ a [MOD d]) : T.card ≤ (b - a) / d := by
  have hdvd (m : ℕ) (hm : m ∈ T) : d ∣ m - a :=
    (Nat.modEq_iff_dvd' (hT m hm).1.le).mp (hT m hm).2.2.symm
  calc T.card ≤ (Finset.Icc 1 ((b - a) / d)).card := by
        apply Finset.card_le_card_of_injOn (fun m => (m - a) / d)
        · intro m hm
          have hm' := hT m hm
          refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩
          show 1 ≤ (m - a) / d
          obtain ⟨q, hq⟩ := hdvd m hm
          rw [hq, Nat.mul_div_cancel_left _ hd]
          rcases q with _ | q
          · omega
          · omega
        · intro m hm m' hm' heq
          have h₁ := Nat.div_mul_cancel (hdvd m hm)
          have h₂ := Nat.div_mul_cancel (hdvd m' hm')
          simp only at heq
          have := hT m hm
          have := hT m' hm'
          rw [heq] at h₁
          omega
    _ = (b - a) / d := by simp

open Classical in
/-- At most half of the positive multiples of `d` below an omitted multiple `N` of `d` lie in a
submonoid, since two members summing to `N` would put `N` in it. -/
theorem two_mul_card_le_of_notMem {S : AddSubmonoid ℕ} {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    (hN : N ∉ S) :
    2 * ((Finset.Ioo 0 N).filter fun m => m ∈ S ∧ d ∣ m).card ≤ N / d - 1 := by
  set F := (Finset.Ioo 0 N).filter fun m => m ∈ S ∧ d ∣ m
  set U := (Finset.Ioo 0 N).filter fun m => d ∣ m
  have hFU : F ⊆ U := fun m hm =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.2⟩
  -- The reflection `m ↦ N - m` maps `F` into `U` and misses `F`.
  have hRU : F.image (N - ·) ⊆ U := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hmI, -, hdm⟩ := Finset.mem_filter.mp hm
    have hmI := Finset.mem_Ioo.mp hmI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr (by omega), Nat.dvd_sub hdN hdm⟩
  have hdisj : Disjoint F (F.image (N - ·)) := by
    rw [Finset.disjoint_left]
    intro m hm hmR
    obtain ⟨m', hm', hmm'⟩ := Finset.mem_image.mp hmR
    obtain ⟨hmI, hmS, -⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm'I, hm'S, -⟩ := Finset.mem_filter.mp hm'
    have hm'I := Finset.mem_Ioo.mp hm'I
    apply hN
    have : N = m' + m := by omega
    rw [this]
    exact S.add_mem hm'S hmS
  have hinj : Set.InjOn (N - ·) (F : Set ℕ) := by
    intro m hm m' hm' heq
    have := Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1
    have := Finset.mem_Ioo.mp (Finset.mem_filter.mp hm').1
    simp only at heq
    omega
  have hunion := Finset.card_le_card (Finset.union_subset hFU hRU)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj] at hunion
  -- The positive multiples of `d` below `N` lie in `(0, N - d]`.
  have hUcard : U.card ≤ N / d - 1 := by
    obtain ⟨q, rfl⟩ := hdN
    have hbound := card_le_div (T := U) (a := 0) (b := d * q - d) hd fun m hm => by
      obtain ⟨hmI, ⟨i, rfl⟩⟩ := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Ioo.mp hmI
      have hiq : i < q := Nat.lt_of_mul_lt_mul_left hmI.2
      have hle : d * i ≤ d * (q - 1) := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_sub_one] at hle
      exact ⟨hmI.1, hle, (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d i))⟩
    rw [Nat.sub_zero, ← Nat.mul_sub_one, Nat.mul_div_cancel_left _ hd] at hbound
    rwa [Nat.mul_div_cancel_left _ hd]
  omega

/-- A repeated sum of `H` points of `A` on the dilated translate `X + d A` of a set inside `S`
lies in `S`. -/
theorem mem_of_hasRepeatedSum {S : AddSubmonoid ℕ} {A : Finset ℕ} {X d H t : ℕ}
    (hA : ∀ a ∈ A, X + d * a ∈ S) (hsum : Reciprocal.HasRepeatedSum A H t) :
    H * X + d * t ∈ S := by
  obtain ⟨xs, hlen, hmem, rfl⟩ := hsum
  have hmap : (xs.map fun a => X + d * a).sum = H * X + d * xs.sum := by
    rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, hlen,
      smul_eq_mul, List.map_id']
  rw [← hmap]
  exact S.list_sum_mem fun z hz => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact hA a (hmem a ha)

/-- If `gcd(x, d)` divides `n`, some multiplier `H` has `H x ≡ n (mod d)`. -/
theorem exists_mul_modEq_of_gcd_dvd {x d n : ℕ} (hd : 0 < d) (hg : Nat.gcd x d ∣ n) :
    ∃ H : ℕ, H * x ≡ n [MOD d] := by
  rcases Nat.lt_or_ge (Nat.gcd x d) d with hlt | hge
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hlt
    obtain ⟨q, rfl⟩ := hg
    refine ⟨m * q, ?_⟩
    have hxm : x * m ≡ Nat.gcd x d [MOD d] := by
      show x * m % d = Nat.gcd x d % d
      rw [hm, Nat.mod_eq_of_lt hlt]
    have heq : m * q * x = x * m * q := by ring
    rw [heq]
    exact hxm.mul_right q
  · -- `gcd(x, d) = d`, so `d` divides `n`.
    have hgd : Nat.gcd x d = d := le_antisymm (Nat.gcd_le_right x hd) hge
    rw [hgd] at hg
    refine ⟨0, ?_⟩
    rw [Nat.zero_mul]
    exact (Nat.modEq_zero_iff_dvd.mpr hg).symm

/-- Let `n` have exact `p`-part `p ^ (v - 1)` and let `X` be a non-multiple of `p ^ v`. Some
`1 ≤ h ≤ p ^ v - p ^ (v - 1)` has `h X ≡ n` modulo `p ^ v`. -/
theorem exists_mul_modEq_of_prime_pow {p v X n : ℕ} (hp : p.Prime) (hv : 1 ≤ v)
    (hX : ¬ p ^ v ∣ X) (hn : p ^ (v - 1) ∣ n) (hn' : ¬ p ^ v ∣ n) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ p ^ v - p ^ (v - 1) ∧ h * X ≡ n [MOD p ^ v] := by
  have hX0 : X ≠ 0 := by rintro rfl; exact hX (dvd_zero _)
  obtain ⟨w, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hX0 p hp.ne_one
  have hwv : w + 1 ≤ v := by
    by_contra hlt
    exact hX (Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) m)
  obtain ⟨n', rfl⟩ := hn
  have hpn' : ¬ p ∣ n' := by
    rintro ⟨q, rfl⟩
    apply hn'
    exact ⟨q, by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hv]⟩
  -- Solve `i m ≡ n'` modulo `p` with `0 < i < p`.
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set i := ((n' : ZMod p) * (m : ZMod p)⁻¹).val
  have hi : (i : ZMod p) = n' * (m : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
  have hip : i < p := ZMod.val_lt _
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, eq_comm, mul_eq_zero, inv_eq_zero] at hi
    rcases hi with hi | hi
    · exact hpn' ((ZMod.natCast_eq_zero_iff _ _).mp hi)
    · exact hm0 hi
  have himod : i * m ≡ n' [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hi, mul_assoc, inv_mul_cancel₀ hm0,
      mul_one]
  refine ⟨i * p ^ (v - 1 - w), ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.pos_of_ne_zero hi0) (pow_pos hp.pos _)
  · have hpow : p ^ v = p ^ (v - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hv]
    have h1 : i * p ^ (v - 1 - w) ≤ (p - 1) * p ^ (v - 1) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp.pos (by omega))
    have h2 : (p - 1) * p ^ (v - 1) = p ^ v - p ^ (v - 1) := by
      rw [hpow, Nat.sub_one_mul, Nat.mul_comm p]
    omega
  · have hpow : p ^ (v - 1 - w) * p ^ w = p ^ (v - 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpv : p ^ v = p * p ^ (v - 1) := by rw [← pow_succ', Nat.sub_add_cancel hv]
    have heq : i * p ^ (v - 1 - w) * (p ^ w * m) = i * m * p ^ (v - 1) := by
      rw [← hpow]
      ring
    rw [heq, hpv, Nat.mul_comm (p ^ (v - 1)) n']
    exact Nat.ModEq.mul_right' _ himod

end Erdos361
