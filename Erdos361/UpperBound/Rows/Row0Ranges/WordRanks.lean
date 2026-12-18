module

public import Erdos361.Certificates.SmallScale.Rows
public import Erdos361.UpperBound.Outer.Rows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row0Ranges.Quotients
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window

/-! # Ranks of the small-scale words

Consider a word with `h` slots of a long prefix through `E` and `k` slots of a short prefix through
`T`. In the actual stabilizer quotient of order `e`, Kneser's theorem, the half-word reflection
and the nesting of `min k I` short prefixes in the long one bound the ranks (`pairWord_ranks`),
and these bounds give at most the certificate's `rankBound` (`ranks_le_rankBound`), or its
ordinary rank at four and four slots (`ranks_le_literalRank`). A last window of period `Y` with
`e ∣ Y` has at most the rank times `Y / e` members, less the holes of its zero fiber
(`card_add_windowHoles_le`). The certificate's `allowed` bounds every such normalized rank
(`orderTerm_le_allowed`, `literalTerm_le_allowed`, `high_le_allowed`). -/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row0Ranges

open Certificates.SmallScale

/-! ## Kneser's theorem for words of two sets -/

/-- The iterated sumset of a family is its finite sum. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- Kneser's bound for `j` copies of `A` and `k` copies of `B` with an aperiodic sum. -/
private theorem card_nsmul_add_nsmul {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {j k : ℕ} (hjk : 1 ≤ j + k)
    (hap : Aperiodic (j • A + k • B)) :
    j * A.card + k * B.card ≤ (j • A + k • B).card + (j + k - 1) := by
  have hsum : sumFinset (Fin.append (fun _ : Fin j => A) (fun _ : Fin k => B)) =
      j • A + k • B := by
    rw [sumFinset_eq_sum, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  have hne (i : Fin (j + k)) :
      (Fin.append (fun _ : Fin j => A) (fun _ : Fin k => B) i).Nonempty := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using hA
    · simpa only [Fin.append_right] using hB
  have h := Shared.sum_card_le_of_aperiodic hjk _ hne (by rw [hsum]; exact hap)
  rw [hsum, Fin.sum_univ_add] at h
  simpa [Fin.append_left, Fin.append_right] using h

/-- Kneser's bound for `m` copies of one set with an aperiodic sum. -/
private theorem card_nsmul {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {m : ℕ} (hm : 1 ≤ m) (hap : Aperiodic (m • A)) :
    m * A.card ≤ (m • A).card + (m - 1) := by
  simpa using card_nsmul_add_nsmul hA hA (k := 0) (by omega) (by simpa using hap)

/-- Every multiple of a set containing zero contains zero. -/
private theorem zero_mem_nsmul {G : Type} [AddCommGroup G] [DecidableEq G]
    {C : Finset G} (hC : (0 : G) ∈ C) (m : ℕ) : (0 : G) ∈ m • C := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul]
    exact Finset.mem_add.mpr ⟨0, ih, 0, hC, zero_add 0⟩

/-- A set whose double sumset omits an even target fills at most half the group. -/
private theorem reflection_card {e n : ℕ} [NeZero e] (hn : Even n) {X : Finset (ZMod e)}
    (hmiss : (n : ZMod e) ∉ X + X) : 2 * X.card + (2 - e % 2) ≤ e := by
  obtain ⟨hodd, heven⟩ := Shared.halfWordZMod e n X hmiss
  rcases Nat.even_or_odd e with he | ho
  · have h := heven he hn
    have hmod : e % 2 = 0 := Nat.even_iff.mp he
    omega
  · have h := hodd ho
    have hmod : e % 2 = 1 := Nat.odd_iff.mp ho
    omega

/-- Sums of `m` residues through `T` are residues through `m T`. -/
theorem nsmul_rowResidues_subset (S : AddSubmonoid ℕ) (e T : ℕ) :
    ∀ m : ℕ, m • rowResidues S e T ⊆ rowResidues S e (m * T)
  | 0 => by
    intro x hx
    rw [zero_nsmul, Finset.mem_zero] at hx
    rw [hx]
    exact zero_mem_rowResidues S e _
  | m + 1 => by
    classical
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨r, hr, r', hr', rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (nsmul_rowResidues_subset S e T m hr)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hr'
    obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzT', hzS'⟩ := Finset.mem_filter.mp hz'
    rw [Finset.mem_range] at hzT hzT'
    rw [← Nat.cast_add]
    exact natCast_mem_rowResidues (S.add_mem hzS hzS') (by rw [Nat.succ_mul]; omega)

/-- **The ranks of a two-prefix word**. An omitted word with `h`
slots through `E` and `k` slots through `T`, within the budget `n + Y` for a positive member `Y`,
has a quotient of order `e ∣ Y` not dividing `n`, whose ranks `r_E`, `r_T` obey Kneser's bound
with the `fixedLabels` of the half-word reflection, and the nesting
`r_E - 1 ≥ min k I (r_T - 1)` when `min k I` short prefixes fit in the long one. The word of
labels omits the target and is aperiodic. -/
theorem pairWord_ranks {S : AddSubmonoid ℕ} {n Y E T h k I : ℕ} (hYS : Y ∈ S) (hY : 0 < Y)
    (hn : n ∉ S) (hneven : Even n) (hh : 1 ≤ h) (hnest : min k I * T ≤ E)
    (hbudget : h * E + k * T + 1 ≤ n + Y) :
    ∃ e : ℕ, 0 < e ∧ e ∣ Y ∧ ¬ e ∣ n ∧
      h * (rowResidues S e E).card + k * (rowResidues S e T).card + 2 + fixedLabels e h k ≤
        e + h + k ∧
      min k I * ((rowResidues S e T).card - 1) + 1 ≤ (rowResidues S e E).card ∧
      (n : ZMod e) ∉ h • rowResidues S e E + k • rowResidues S e T ∧
      Aperiodic (h • rowResidues S e E + k • rowResidues S e T) := by
  classical
  obtain ⟨e, he, hey, hap, hmiss, hrank, -, -⟩ := word_quotient hYS hY hn (by omega) hbudget
  have : NeZero e := ⟨he.ne'⟩
  refine ⟨e, he, hey, ?_⟩
  have hX := (nsmul_rowResidues_subset S e T (min k I)).trans (rowResidues_mono S e hnest)
  have hzE := zero_mem_rowResidues S e E
  have hzT := zero_mem_rowResidues S e T
  generalize rowResidues S e E = CE at hap hmiss hrank hX hzE ⊢
  generalize rowResidues S e T = CT at hap hmiss hrank hX hzT ⊢
  refine ⟨fun hdvd => hmiss ?_, ?_, ?_, hmiss, hap⟩
  · rw [(ZMod.natCast_eq_zero_iff n e).mpr hdvd]
    exact Finset.mem_add.mpr ⟨0, zero_mem_nsmul hzE h, 0, zero_mem_nsmul hzT k, add_zero 0⟩
  · -- The half word `(h/2) C_E + (k/2) C_T` and its target reflection.
    have hhalf (hh2 : h % 2 = 0) (hk2 : k % 2 = 0) :
        h * CE.card + k * CT.card + 2 + (2 - e % 2) ≤ e + h + k := by
      obtain ⟨h', rfl⟩ : ∃ h', h = 2 * h' := ⟨h / 2, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
      have hHH : (2 * h') • CE + (2 * k') • CT =
          (h' • CE + k' • CT) + (h' • CE + k' • CT) := by
        rw [two_mul, two_mul, add_nsmul, add_nsmul]
        abel
      have hapH : Aperiodic (h' • CE + k' • CT) :=
        Shared.Aperiodic.of_add (Y := h' • CE + k' • CT) (by rw [← hHH]; exact hap)
      have hreflect := reflection_card hneven (X := h' • CE + k' • CT) (by rw [← hHH]; exact hmiss)
      have hK := card_nsmul_add_nsmul ⟨0, hzE⟩ ⟨0, hzT⟩ (j := h') (k := k') (by omega) hapH
      rw [mul_assoc, mul_assoc]
      omega
    simp only [fixedLabels]
    split_ifs with h2 hodd
    · have := hhalf h2.1 h2.2
      omega
    · have := hhalf h2.1 h2.2
      omega
    · omega
  · -- The nesting of `m = min k I` short prefixes in the long one.
    have hm : min k I ≤ k := min_le_left _ _
    generalize min k I = m at hX hm ⊢
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rw [hm0, zero_mul, zero_add]
      exact Finset.card_pos.mpr ⟨0, hzE⟩
    have hsplit : h • CE + k • CT = m • CT + (h • CE + (k - m) • CT) := by
      conv_lhs => rw [show k = m + (k - m) by omega, add_nsmul]
      abel
    have hapX : Aperiodic (m • CT) := Shared.Aperiodic.of_add (by rw [← hsplit]; exact hap)
    have hK := card_nsmul ⟨0, hzT⟩ hm0 hapX
    have hsub := Finset.card_le_card hX
    have hCT : 1 ≤ CT.card := Finset.card_pos.mpr ⟨0, hzT⟩
    rw [Nat.mul_sub_one]
    have : m ≤ m * CT.card := Nat.le_mul_of_pos_right m hCT
    omega

/-! ## The certificate's rank bound -/

/-- A left fold of `max` bounds its initial value and every term. -/
theorem le_foldl_max {α β : Type} [LinearOrder α] (f : β → α) (L : List β) (b : α) :
    b ≤ L.foldl (fun R x => max R (f x)) b ∧ ∀ x ∈ L, f x ≤ L.foldl (fun R x => max R (f x)) b := by
  induction L generalizing b with
  | nil => simp
  | cons x L ih =>
    obtain ⟨h₁, h₂⟩ := ih (max b (f x))
    refine ⟨(le_max_left b (f x)).trans h₁, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (le_max_right b (f z)).trans h₁
    · exact h₂ z hz

/-- **The certificate's ranks.** Kneser's bound with its reflection, and the nesting, give at
most `rankBound`, away from the literal four-and-four case. -/
theorem ranks_le_rankBound {e h k I rE rT : ℕ} (hh : 1 ≤ h) (hrT : 1 ≤ rT)
    (hkneser : h * rE + k * rT + 2 + fixedLabels e h k ≤ e + h + k)
    (hnest : min k I * (rT - 1) + 1 ≤ rE) (hlit : ¬ (h = 4 ∧ k = 4 ∧ e ∈ literalOrders)) :
    h * rE + k * rT ≤ rankBound e h k I := by
  obtain ⟨b, rfl⟩ : ∃ b, rE = b + 1 := ⟨rE - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, rT = c + 1 := ⟨rT - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hnest
  unfold rankBound
  dsimp only
  generalize fixedLabels e h k = f at hkneser ⊢
  have hexp : h * (b + 1) + k * (c + 1) = h * b + k * c + h + k := by ring
  have hbc : h * b + k * c ≤ e - 2 - f := by omega
  have hgpos : 0 < Nat.gcd h k := Nat.gcd_pos_of_pos_left k hh
  have hM : h * b + k * c ≤ Nat.gcd h k * ((e - 2 - f) / Nat.gcd h k) := by
    obtain ⟨q, hq⟩ : Nat.gcd h k ∣ h * b + k * c :=
      dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left h k) b)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right h k) c)
    rw [hq]
    refine Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hgpos).mpr ?_)
    rw [mul_comm]
    omega
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl]
    rw [Nat.gcd_zero_right] at hM ⊢
    omega
  · rw [ite_eq_right hk, ite_eq_right hlit]
    generalize Nat.gcd h k * ((e - 2 - f) / Nat.gcd h k) = M at hM ⊢
    have hmI : min I k = min k I := min_comm I k
    generalize min I k = m at hmI ⊢
    have hmc : m * c ≤ b := by
      rw [hmI]
      omega
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hc : c ≤ M / (h * m + k) := by
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      calc c * (h * m + k) = h * (m * c) + k * c := by ring
        _ ≤ h * b + k * c := Nat.add_le_add_right (Nat.mul_le_mul_left h hmc) _
        _ ≤ M := hM
    have hb : b ≤ (M - k * c) / h :=
      (Nat.le_div_iff_mul_le hh).mpr (by rw [mul_comm]; omega)
    have hterm : h * b + k * c ≤ h * ((M - k * c) / h) + k * c :=
      Nat.add_le_add_right (Nat.mul_le_mul_left h hb) _
    have hmem := (le_foldl_max (fun v => h * ((M - k * v) / h) + k * v)
      (List.range (M / (h * m + k) + 1)) 0).2 c (List.mem_range.mpr (by omega))
    rw [List.foldl_map]
    omega

/-- **The ordinary rank at four and four slots.** It is the rank that `allowed` restores at the
orders with a literal exclusion. -/
theorem ranks_le_literalRank {e rE rT : ℕ}
    (hkneser : 4 * rE + 4 * rT + 2 + fixedLabels e 4 4 ≤ e + 4 + 4) :
    4 * rE + 4 * rT ≤ 8 + 4 * ((e - 2 - fixedLabels e 4 4) / 4) := by
  omega

/-! ## The certificate's normalized ranks -/

/-- The full-period rank at large or growing orders is at most `allowed`. -/
theorem high_le_allowed (u v y : ℚ) (h k I : ℕ) :
    1 + ((h : ℚ) + k - 2) / 144 ≤ allowed u v y h k I := by
  have hcap : 1 + ((h : ℚ) + k - 2) / 144 ≤ orderCap u v y h k I :=
    (le_foldl_max (orderTerm u v y h k I) orders _).1
  unfold allowed
  split_ifs
  · exact hcap.trans (le_foldl_max _ _ _).1
  · exact hcap

/-- The normalized rank at an order of the list is at most `allowed`. -/
theorem orderTerm_le_allowed {u v y : ℚ} {h k I e : ℕ} (he : e ∈ orders) :
    orderTerm u v y h k I e ≤ allowed u v y h k I := by
  have hcap : orderTerm u v y h k I e ≤ orderCap u v y h k I :=
    (le_foldl_max (orderTerm u v y h k I) orders _).2 e he
  unfold allowed
  split_ifs
  · exact hcap.trans (le_foldl_max _ _ _).1
  · exact hcap

/-- At four and four slots, the ordinary rank at a literal order is at most `allowed`. -/
theorem literalTerm_le_allowed {u v y : ℚ} {I e : ℕ} (he : e ∈ literalOrders)
    (hep : ¬ e ∣ period) : literalTerm u v y e ≤ allowed u v y 4 4 I := by
  unfold allowed
  rw [ite_eq_left ⟨rfl, rfl⟩]
  exact (le_foldl_max (literalTerm u v y) _ _).2 e (List.mem_filter.mpr ⟨he, by simpa using hep⟩)

/-! ## Window counts with the zero fiber -/

/-- A label takes at most one full fiber in a last window, even when the window is clipped at
zero. -/
theorem card_windowFiber_le_period {S : AddSubmonoid ℕ} {Y e T : ℕ} (hY : 0 < Y) (he : 0 < e)
    (hey : e ∣ Y) (c : ZMod e) : (windowFiber S Y e T c).card ≤ Y / e := by
  classical
  have h := card_mul_le_of_same_label (lo := T + 1 - Y) (hi := T) he (windowFiber S Y e T c) c
    (fun z hz => by
      obtain ⟨hzW, hzlabel, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzT, hlast⟩ := Shared.mem_lastWindow.mp hzW
      exact ⟨by omega, hzT, hzlabel⟩)
  have hlength : T - (T + 1 - Y) + e < Y + e := by omega
  have hprod : e * (Y / e + 1) = Y + e := by
    rw [Nat.mul_add, Nat.mul_comm e (Y / e), Nat.div_mul_cancel hey, Nat.mul_one]
  have hstrict := h.trans_lt (hlength.trans_eq hprod.symm)
  have := Nat.lt_of_mul_lt_mul_left hstrict
  omega

/-- **A window by its labels**. With `e ∣ Y`, the last window through
`T` has at most `Y / e` members of each label through `T`, and its zero fiber misses
`windowHoles` of its `Y / e` integers. -/
theorem card_add_windowHoles_le {S : AddSubmonoid ℕ} {Y e T : ℕ} (hYS : Y ∈ S) (hY : 0 < Y)
    (he : 0 < e) (hey : e ∣ Y) :
    (rowResidues S Y T).card + windowHoles S Y e T 0 ≤ (rowResidues S e T).card * (Y / e) := by
  classical
  set A := rowResidues S e T
  have hz : (0 : ZMod e) ∈ A := zero_mem_rowResidues S e T
  have hmaps : ((rowResidues S Y T : Finset (ZMod Y)) : Set (ZMod Y)).MapsTo
      (ZMod.cast : ZMod Y → ZMod e) A := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
    rw [ZMod.cast_natCast hey]
    exact natCast_mem_rowResidues hzS (Nat.lt_succ_iff.mp (Finset.mem_range.mp hzT))
  have hcount : (rowResidues S Y T).card = ∑ c ∈ A, (windowFiber S Y e T c).card :=
    (Finset.card_eq_sum_card_fiberwise hmaps).trans
      (Finset.sum_congr rfl fun c _ =>
        (card_windowFiber_eq_card_rowResidues_filter hYS hY hey c).symm)
  have hsum : (∑ c ∈ A.erase 0, (windowFiber S Y e T c).card) ≤ (A.erase 0).card * (Y / e) := by
    simpa only [Finset.sum_const, smul_eq_mul] using
      Finset.sum_le_sum (s := A.erase 0) fun c _ => card_windowFiber_le_period hY he hey c
  have hsplit := Finset.sum_erase_add A (fun c => (windowFiber S Y e T c).card) hz
  have hcard := Finset.card_erase_add_one hz
  have hcapacity : (A.erase 0).card * (Y / e) + Y / e = A.card * (Y / e) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hcard]
  have hzero := card_windowFiber_le_period (S := S) (T := T) hY he hey 0
  unfold windowHoles
  omega

end Erdos361.Row0Ranges
