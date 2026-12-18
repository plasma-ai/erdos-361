module

public import Erdos361.UpperBound.Outer.CandidateBounds
public import Erdos361.UpperBound.Outer.Sparse
public import Erdos361.UpperBound.Outer.TwoClass
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The outer bound with a dense phase

Let `x ≤ E = ⌊s n⌋` be a member of a submonoid `S` that omits `n`, and suppose every integer
through `k + 1` divides `n`. A dense phase is a subgroup `H` of the residues modulo `x` that
misses `n`, has index `d < 2k - 2`, and has a coset `g + H` holding more than half of its points
in the row through `E`. Then `d` is a prime power `p ^ v ≥ k + 2` with `p ^ (v - 1) ∣ n`.

Sums of two points of the row cover the coset `2 g + H`, so `k - 2` copies of the row plus `H`
miss `n - 2 u` for a point `u` of the dense coset. Kneser's theorem then shows that the row meets
at most two cosets of `H`. So the positive members of `S` through `E` are multiples of `d` or lie
in a single class modulo `d`, and the two-class bound applies. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

/-- A non-divisor `d ≤ 2 (k + 1)` of `n`, where every integer through `k + 1` divides `n`, is a
prime power `p ^ v` with `p ^ (v - 1) ∣ n`. -/
theorem eq_prime_pow_of_not_dvd {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hdk : d ≤ 2 * (k + 1))
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hdn : ¬ d ∣ n) :
    ∃ p v : ℕ, p.Prime ∧ 1 ≤ v ∧ d = p ^ v ∧ p ^ (v - 1) ∣ n := by
  obtain ⟨p, v, hp, hv, ⟨m, hm⟩, hpn⟩ := exists_prime_pow_dvd_not_dvd hd hn hdn
  have hpv : 0 < p ^ v := pow_pos hp.pos v
  -- A cofactor `m ≥ 2` would put `p ^ v ≤ k + 1`, so `p ^ v ∣ n`.
  have hm1 : m = 1 := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · rcases m with _ | _ | m
      · rw [Nat.mul_zero] at hm
        omega
      · rfl
      · omega
    · exfalso
      have : p ^ v * 2 ≤ p ^ v * m := Nat.mul_le_mul_left _ hge
      exact hpn (hdiv _ hpv (by omega))
  rw [hm1, Nat.mul_one] at hm
  refine ⟨p, v, hp, by omega, hm, hdiv _ (pow_pos hp.pos _) ?_⟩
  have hsplit : p ^ v = p ^ (v - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have : p ^ (v - 1) * 2 ≤ p ^ (v - 1) * p := Nat.mul_le_mul_left _ hp.two_le
  omega

open Classical in
/-- Let `H` be a subgroup of the residues modulo `x` with index below `2k - 2`, and let a coset
`g + H` hold more than half of its points in the row through `E`.
If `k E < n + x` and every integer through `k + 1` divides `n`, then any two points of the row
outside `H` lie in one coset of `H`. -/
theorem sub_mem_of_majority {S : AddSubmonoid ℕ} {n x E k : ℕ} (hk : 3 ≤ k) (hn : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hkE : k * E < n + x) (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    {H : AddSubgroup (ZMod x)} (hHk : H.index + 3 ≤ 2 * k)
    {g : ZMod x} (hmaj : Nat.card H < 2 * ((rowResidues S x E).filter fun u => u - g ∈ H).card)
    {a b : ZMod x} (ha : a ∈ rowResidues S x E) (hb : b ∈ rowResidues S x E) (haH : a ∉ H)
    (hbH : b ∉ H) : a - b ∈ H := by
  have : NeZero x := ⟨hx.ne'⟩
  set D := rowResidues S x E
  set D' := D + OpenMathAgents.subFin H
  have hD0 : (0 : ZMod x) ∈ D := zero_mem_rowResidues S x E
  have hsub : D ⊆ D' := fun u hu =>
    Finset.mem_add.mpr ⟨u, hu, 0, OpenMathAgents.zero_mem_subFin H, add_zero u⟩
  have hD'0 : (0 : ZMod x) ∈ D' := hsub hD0
  -- A point `u` of the dense coset.
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (D.filter fun u => u - g ∈ H).card)
  obtain ⟨huD, hug⟩ := Finset.mem_filter.mp hu
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  -- `m + 1` copies of `D + H` miss `n - 2 u`: two more points of `D` would reach `n`.
  have homit : (n : ZMod x) - 2 • u ∉ OpenMathAgents.sumFinset (fun _ : Fin (m + 1) => D') := by
    intro hz
    obtain ⟨w, hw, hzw⟩ := exists_sub_mem_of_mem_sumFinset_add_subFin hz
    have hcos : ((n : ZMod x) - w) - 2 • g ∈ H := by
      have heq : ((n : ZMod x) - w) - 2 • g = ((n : ZMod x) - 2 • u - w) + 2 • (u - g) := by
        rw [smul_sub]
        abel
      rw [heq]
      exact H.add_mem hzw (H.nsmul_mem hug 2)
    obtain ⟨a', ha', b', hb', hab⟩ := exists_add_eq_of_two_mul_card_gt hmaj hcos
    apply natCast_notMem_sumFinset_rowResidues hxS hn hkE
    show (n : ZMod x) ∈ OpenMathAgents.sumFinset (fun _ : Fin (m + 1) => D) + D + D
    have hn' : (n : ZMod x) = w + a' + b' := by
      rw [add_assoc, hab]
      abel
    rw [hn']
    exact Finset.add_mem_add (Finset.add_mem_add hw ha') hb'
  obtain ⟨K, hK, j, hj, hkn, hper⟩ :=
    exists_addSubgroup_of_notMem_sumFinset hD'0 (by omega : 1 ≤ m + 1) homit
  have hHK : H ≤ K := fun η hη => (hper η).mpr fun w hw => add_mem_sumFinset_add_subFin hη hw
  have hcardx (L : AddSubgroup (ZMod x)) : Nat.card L * L.index = x := by
    rw [AddSubgroup.card_mul_index, Nat.card_zmod]
  have hindex (L : AddSubgroup (ZMod x)) : 0 < L.index :=
    Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  rcases eq_or_ne K.index H.index with hKH | hKH
  · -- Equal indices give `K = H`, and Kneser's bound leaves at most two cosets.
    have hcard : Nat.card K = Nat.card H := by
      have h₁ := hcardx K
      rw [hKH] at h₁
      exact Nat.eq_of_mul_eq_mul_right (hindex H) (h₁.trans (hcardx H).symm)
    have hKeq : H = K := AddSubgroup.eq_of_le_of_card_ge hHK hcard.le
    rw [← hKeq] at hj hkn
    have hj2 : j ≤ 2 := by
      by_contra hj3
      have := Nat.mul_le_mul_left (m + 1) (show 2 ≤ j - 1 by omega)
      omega
    have hD'card : D'.card ≤ 2 * Nat.card H := by
      have h₁ : D'.card ≤ (D' + OpenMathAgents.subFin H).card := Finset.card_le_card fun z hz =>
        Finset.mem_add.mpr ⟨z, hz, 0, OpenMathAgents.zero_mem_subFin H, add_zero z⟩
      rw [hj] at h₁
      exact h₁.trans (Nat.mul_le_mul_right _ hj2)
    exact sub_mem_of_card_add_subFin_le hD0 hD'card ha hb haH hbH
  · -- A proper divisor `e` of the index divides `n`, and `n - 2 u = (n - e u) + (e - 2) u`.
    exfalso
    obtain ⟨t, ht⟩ := AddSubgroup.index_dvd_of_le hHK
    have ht2 : 2 ≤ t := by
      rcases t with _ | _ | t
      · rw [Nat.mul_zero] at ht
        have := hindex H
        omega
      · rw [Nat.mul_one] at ht
        exact absurd ht.symm hKH
      · omega
    have hle : K.index * 2 ≤ K.index * t := Nat.mul_le_mul_left _ ht2
    have hen : K.index ∣ n := hdiv _ (hindex K) (by omega)
    have hnK : (n : ZMod x) ∈ K := (natCast_mem_iff_index_dvd K n).mpr hen
    rcases Nat.lt_or_ge K.index 2 with he1 | he2
    · have htop : K = ⊤ := AddSubgroup.index_eq_one.mp (by have := hindex K; omega)
      exact hK (htop ▸ AddSubgroup.mem_top _)
    · obtain ⟨f, hf⟩ : ∃ f, K.index = f + 2 := ⟨K.index - 2, by omega⟩
      have hfW := nsmul_mem_sumFinset hD'0 (hsub huD) (m := m + 1) (j := f) (by omega)
      have hshift : (n : ZMod x) - K.index • u ∈ K := K.sub_mem hnK (K.nsmul_index_mem u)
      apply homit
      have hmem := (hper _).mp hshift _ hfW
      have heq : (n : ZMod x) - K.index • u + f • u = (n : ZMod x) - 2 • u := by
        rw [hf, add_nsmul]
        abel
      rwa [heq] at hmem

open Classical in
/-- The count with a dense phase. On the band of index `k ≥ 5`, let `x ≤ ⌊s n⌋` be a member of
a submonoid `S` that omits `n`, and let every integer through `k + 1` divide `n`. If the phases
are not sparse, the positive members of `S` through `⌊s n⌋` number at most `n L + 3`, where `L`
is the candidate. -/
theorem semigroupPrefixCard_le_of_not_sparsePhases {S : AddSubmonoid ℕ} {n x k : ℕ} {s : ℝ}
    (hk : 5 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) (hn : n ∉ S) (hxS : x ∈ S)
    (hx : 0 < x) (hxE : x ≤ ⌊s * n⌋₊) (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hdense : ¬ SparsePhases S n x ⌊s * n⌋₊ (2 * k - 2)) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 3 := by
  have : NeZero x := ⟨hx.ne'⟩
  set E := ⌊s * n⌋₊
  have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hks : (k : ℝ) * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ k by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs2 : s ≤ 1 / 2 :=
    hs'.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hn (h0 ▸ S.zero_mem)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hER : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hkE : k * E ≤ n := by
    have : (k : ℝ) * E ≤ n := by nlinarith
    exact_mod_cast this
  -- The dense coset and its subgroup of index `d`.
  obtain ⟨H, hnH, hHJ, g, hmaj⟩ : ∃ H : AddSubgroup (ZMod x), (n : ZMod x) ∉ H ∧
      H.index < 2 * k - 2 ∧ ∃ g : ZMod x,
        Nat.card H < 2 * ((rowResidues S x E).filter fun u => u - g ∈ H).card := by
    by_contra hcon
    apply hdense
    intro H hnH hHJ g
    by_contra hlt
    exact hcon ⟨H, hnH, hHJ, g, not_le.mp hlt⟩
  obtain ⟨d, hd⟩ : ∃ d, d = H.index := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hdx : d ∣ x := by
    rw [hd]
    simpa [Nat.card_zmod] using H.index_dvd_card
  have hdn : ¬ d ∣ n := hd ▸ not_index_dvd_of_natCast_notMem hnH
  have hkd : k + 2 ≤ d := by
    by_contra hlt
    exact hdn (hdiv d hd0 (by omega))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hmemH (y : ℕ) : (y : ZMod x) ∈ H ↔ d ∣ y := by
    rw [hd]
    exact natCast_mem_iff_index_dvd H y
  by_cases hex : ∃ m, m ∈ S ∧ 0 < m ∧ m ≤ E ∧ ¬ d ∣ m
  · -- The non-multiples of `d` form one class, that of the least one `X`.
    obtain ⟨X, ⟨hXS, hX0, hXE, hdX⟩, hXmin⟩ : ∃ X, (X ∈ S ∧ 0 < X ∧ X ≤ E ∧ ¬ d ∣ X) ∧
        ∀ m, m ∈ S → 0 < m → m ≤ E → ¬ d ∣ m → X ≤ m :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hmS hm0 hmE hdm =>
        Nat.find_min' hex ⟨hmS, hm0, hmE, hdm⟩⟩
    have hclass : ∀ m ∈ S, 0 < m → m ≤ E → ¬ d ∣ m → X ≤ m ∧ m ≡ X [MOD d] := by
      intro m hmS hm0 hmE hdm
      refine ⟨hXmin m hmS hm0 hmE hdm, ?_⟩
      have hsub := sub_mem_of_majority (by omega) hn hxS hx (by omega) hdiv (by omega) hmaj
        (natCast_mem_rowResidues hXS hXE) (natCast_mem_rowResidues hmS hmE)
        (fun h => hdX ((hmemH X).mp h)) (fun h => hdm ((hmemH m).mp h))
      have hint : (((X : ℤ) - (m : ℤ) : ℤ) : ZMod x) ∈ H := by
        push_cast
        exact hsub
      rw [intCast_mem_iff_index_dvd, ← hd] at hint
      exact Nat.modEq_iff_dvd.mpr hint
    obtain ⟨p, v, hp, hv, hdpv, hpn⟩ :=
      eq_prime_pow_of_not_dvd hn0 hd0 (by omega : d ≤ 2 * (k + 1)) hdiv hdn
    obtain ⟨h, hh1, hhd, hhX⟩ :=
      exists_mul_modEq_of_prime_pow hp hv (hdpv ▸ hdX) hpn (hdpv ▸ hdn)
    rw [← hdpv] at hhX
    have hE2 : 2 * E < n := by
      have := Nat.mul_le_mul_right E hk
      omega
    have hdE : (d + 2) * E ≤ 2 * n := by
      have h₁ := Nat.mul_le_mul_right E (show d + 2 ≤ 2 * k by omega)
      have h₂ : 2 * k * E = 2 * (k * E) := Nat.mul_assoc 2 k E
      omega
    have htwo := semigroupPrefixCard_le_twoClass hn hxS hx hxE hdx (by omega) hXS hX0 hXE hdX
      hclass hh1 hhX hE2 hdE
    have hweight := twoClassWeight_le_lowCutoffCandidate hk hs hs' hp hv (hdpv ▸ hkd)
      (hdpv ▸ hdn) hn0 hh1 hhd
    rw [← hdpv] at hweight
    -- `E + (E - n / h)₊ ≤ n (s + (s - 1 / h)₊)`.
    have hmax : max 0 ((E : ℝ) - n / h) ≤ n * max 0 (s - 1 / h) := by
      rw [mul_max_of_nonneg _ _ hnR.le, mul_zero]
      refine max_le_max le_rfl ?_
      rw [mul_sub, mul_one_div]
      linarith
    have hnum : (E : ℝ) + max 0 ((E : ℝ) - n / h) ≤ n * (s + max 0 (s - 1 / h)) := by
      linarith
    calc (semigroupPrefixCard S E : ℝ) ≤ (E + max 0 ((E : ℝ) - n / h)) / d + 3 := htwo
      _ ≤ n * ((s + max 0 (s - 1 / h)) / d) + 3 := by
          rw [← mul_div_assoc]
          linarith [div_le_div_of_nonneg_right hnum hdR.le]
      _ ≤ n * lowCutoffCandidate s n + 3 := by
          linarith [mul_le_mul_of_nonneg_left hweight hnR.le]
  · -- Every positive member through `E` is a multiple of `d`.
    have hall (m : ℕ) (hmS : m ∈ S) (hm0 : 0 < m) (hmE : m ≤ E) : d ∣ m := by
      by_contra hdm
      exact hex ⟨m, hmS, hm0, hmE, hdm⟩
    have hc : semigroupPrefixCard S E ≤ E / d := by
      have h₁ := card_le_div (T := (Finset.Icc 1 E).filter (· ∈ S)) (a := 0) (b := E) hd0
        fun m hm => by
          obtain ⟨hmI, hmS⟩ := Finset.mem_filter.mp hm
          have hmI := Finset.mem_Icc.mp hmI
          exact ⟨by omega, hmI.2, Nat.modEq_zero_iff_dvd.mpr (hall m hmS (by omega) hmI.2)⟩
      rw [Nat.sub_zero] at h₁
      unfold semigroupPrefixCard
      convert h₁ using 3
    have hcR : (semigroupPrefixCard S E : ℝ) ≤ (E : ℝ) / d :=
      (Nat.cast_le.mpr hc).trans Nat.cast_div_le
    have hsd := div_le_lowCutoffCandidate hs0 hs2 hn0 hd0 hdn
    have hEd : (E : ℝ) / d ≤ n * (s / d) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hdR.le
    linarith [mul_le_mul_of_nonneg_left hsd hnR.le]

end Erdos361
