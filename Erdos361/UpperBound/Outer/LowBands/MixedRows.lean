module

public import Erdos361.UpperBound.Outer.Bands.PhysicalRows
public import Erdos361.UpperBound.Outer.Bands.ScalarCells
import Erdos361.UpperBound.Outer.Bands.CoupledRows
import Erdos361.UpperBound.Outer.Bands.Join
import Erdos361.UpperBound.Outer.Bands.Mixed
import Erdos361.UpperBound.Outer.Bands.ProjectionCounts
import Erdos361.UpperBound.Outer.Bands.Sampling
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Scalar rows with mixed words

The scalar row model of the scalar bands, with two additions for the low bands. A word of
`r` copies of one nonterminal row and `u` copies of a lower one, within the strict budget
`1 + a`, has a missing quotient that bounds both row masses at once (`ScalarMixedRows`). And a
cell may close with equality at the baseline (`ScalarCellBounds`), since the low bands need
only `P u ≤ B_*` at the join, and band 8 reaches it at `a = 8/135`. -/

@[expose] public section

namespace Erdos361

/-- Two nonterminal rows `i₁ < i₂` whose word of `r` and `u` copies keeps its cost below
`1 + a` share a missing index `d ∤ m`, with `r (j - 1) + u (j' - 1) + 2 ≤ d` for their projected
class counts. Below `J` the half condition halves both masses. -/
def ScalarMixedRows (k m J : ℕ) (a : ℝ) (mass : ℕ → ℝ) : Prop :=
  ∀ i₁ i₂ r u : ℕ, i₁ < i₂ → i₂ + 1 < ⌊bandJoin k / a⌋₊ → 0 < r → 0 < u →
    (r : ℝ) * (bandJoin k - i₁ * a) + u * (bandJoin k - i₂ * a) < 1 + a →
    ∃ d j j' : ℕ, 0 < d ∧ ¬ d ∣ m ∧ 1 ≤ j ∧ j ≤ d ∧ 1 ≤ j' ∧ j' ≤ d ∧
      r * (j - 1) + u * (j' - 1) + 2 ≤ d ∧
      (d : ℝ) * mass i₁ ≤ a * j ∧ (d : ℝ) * mass i₂ ≤ a * j' ∧
      (d < J → 2 * (d : ℝ) * mass i₁ ≤ a * j ∧ 2 * (d : ℝ) * mass i₂ ≤ a * j')

/-- A numerical cover through the normalized minimum `A` for the scalar row model with mixed
words, closing at the band baseline. -/
def MixedScalarCover (k m J : ℕ) (A : ℝ) (P L : ℕ → ℝ) (C T : ℝ) : Prop :=
  ∀ (a : ℝ) (mass : ℕ → ℝ), 0 < a → a ≤ A → (∀ i, 0 ≤ mass i) →
    ScalarRowModel k a P L C T mass → ScalarMixedRows k m J a mass →
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ bandBaseline k

/-- The corrected mass of a row is at most its physical mass. -/
private theorem correctedBandRowMass_le {S : AddSubmonoid ℕ} {k n x E D i : ℕ} :
    correctedBandRowMass S k n x E D i ≤ bandRowMass S n x E i := by
  have hb : 0 ≤ bandRowMass S n x E i := by
    unfold bandRowMass
    split_ifs <;> positivity
  have hc : 0 ≤ (x : ℝ) / n / D + if i = ⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1 then (D : ℝ) / n
      else 0 := by
    split_ifs <;> positivity
  unfold correctedBandRowMass
  exact max_le hb (by linarith)

/-- The physical row through `E - i x` is no longer than its real height when `i` is a row of
the model. -/
private theorem row_height_le {k n x E i : ℕ} (hn : 0 < n) (hE : E ≤ ⌊bandJoin k * n⌋₊)
    (hi : i < ⌊bandJoin k / ((x : ℝ) / n)⌋₊) :
    ((E - i * x : ℕ) : ℝ) ≤ n * (bandJoin k - i * ((x : ℝ) / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hjoin : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
  have hER : (E : ℝ) ≤ bandJoin k * n :=
    (Nat.cast_le.mpr hE).trans (Nat.floor_le (by positivity))
  have hiR : (i : ℝ) * ((x : ℝ) / n) < bandJoin k := by
    rcases Nat.eq_zero_or_pos x with hx | hx
    · simp only [hx, Nat.cast_zero, zero_div] at hi ⊢
      rw [div_zero, Nat.floor_zero] at hi
      omega
    · have hiR : (i : ℝ) < bandJoin k / ((x : ℝ) / n) := Nat.lt_of_lt_floor hi
      rwa [lt_div_iff₀ (by positivity)] at hiR
  have hexp : (n : ℝ) * (bandJoin k - i * ((x : ℝ) / n)) = bandJoin k * n - i * x := by
    field_simp
  rw [hexp]
  rcases le_total (i * x) E with h | h
  · rw [Nat.cast_sub h, Nat.cast_mul]
    linarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have := mul_lt_mul_of_pos_left hiR hn'
    rw [show (n : ℝ) * (i * ((x : ℝ) / n)) = i * x by field_simp] at this
    linarith

/-- **Physical mixed rows.** The corrected row masses of a prefix omitting `n` obey the
mixed-word facts, with the half condition below `J` from sparse phases. -/
theorem scalarMixedRows_of_physical {S : AddSubmonoid ℕ} {k n x E E₀ D m J : ℕ} (hn : 0 < n)
    (hx : 0 < x) (hxS : x ∈ S) (hmiss : n ∉ S) (hm : m ∣ n) (hE : E ≤ ⌊bandJoin k * n⌋₊)
    (hE₀ : E ≤ E₀) (hsparse : SparsePhases S n x E₀ J) :
    ScalarMixedRows k m J ((x : ℝ) / n) (correctedBandRowMass S k n x E D) := by
  classical
  intro i₁ i₂ r u h12 h2M hr hu hbud
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hY₁ := row_height_le (x := x) hn hE (show i₁ < _ by omega)
  have hY₂ := row_height_le (x := x) hn hE (show i₂ < _ by omega)
  have hbudget : r * (E - i₁ * x) + u * (E - i₂ * x) < n + x := by
    have h : ((r * (E - i₁ * x) + u * (E - i₂ * x) : ℕ) : ℝ) < n + x := by
      push_cast
      have hmul := mul_lt_mul_of_pos_left hbud hn'
      have hx' : (n : ℝ) * (1 + (x : ℝ) / n) = n + x := by field_simp
      have h₁ := mul_le_mul_of_nonneg_left hY₁ (Nat.cast_nonneg (α := ℝ) r)
      have h₂ := mul_le_mul_of_nonneg_left hY₂ (Nat.cast_nonneg (α := ℝ) u)
      nlinarith
    exact_mod_cast h
  obtain ⟨d, hdx, hdn, hd, hj, hj', hrank, -, -⟩ := exists_mixedRowRanks hmiss hxS hx hr hu hbudget
  let : NeZero d := ⟨hd.ne'⟩
  have hcard (Y : ℕ) : ((rowResidues S x Y).image (ZMod.cast : ZMod x → ZMod d)).card ≤ d :=
    (Finset.card_le_univ _).trans_eq (ZMod.card d)
  have hproj (Y : ℕ) : (projectedBandRow S x Y d).card =
      ((rowResidues S x Y).image (ZMod.cast : ZMod x → ZMod d)).card := by
    rw [projectedBandRow_eq_image]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hrow (i : ℕ) : (d : ℝ) * correctedBandRowMass S k n x E D i ≤
      (x : ℝ) / n * (projectedBandRow S x (E - i * x) d).card := by
    have h := (correctedBandRowMass_le (k := k) (D := D)).trans
      (bandRowMass_le_rank (S := S) (E := E) (i := i) hn hx hd hdx le_rfl)
    rw [mul_div_assoc'] at h
    rw [mul_comm]
    exact (le_div_iff₀ hd').mp h
  have hhalf (i : ℕ) (hdJ : d < J) : 2 * (d : ℝ) * correctedBandRowMass S k n x E D i ≤
      (x : ℝ) / n * (projectedBandRow S x (E - i * x) d).card := by
    have h := (correctedBandRowMass_le (k := k) (D := D)).trans
      (bandRowMass_le_halfRank (S := S) (i := i) hn hx hd hdx hdn hdJ hE₀ hsparse)
    rw [mul_div_assoc', div_div, mul_comm (d : ℝ) 2] at h
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h
  refine ⟨d, _, _, hd, fun h => hdn (h.trans hm), hj, hcard _, hj', hcard _, hrank, ?_, ?_,
    fun hdJ => ⟨?_, ?_⟩⟩
  · exact (hrow i₁).trans_eq (by rw [hproj])
  · exact (hrow i₂).trans_eq (by rw [hproj])
  · exact (hhalf i₁ hdJ).trans_eq (by rw [hproj])
  · exact (hhalf i₂ hdJ).trans_eq (by rw [hproj])

/-- **Mixed prefix bound.** A mixed scalar cover through `A` bounds the prefix through `s n`
once the normalized minimum is at most `A` and the corrected rows obey both models. -/
theorem semigroupPrefixCard_le_of_mixedModel {S : AddSubmonoid ℕ} {k n x D m J : ℕ}
    {s A : ℝ} (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hA : (x : ℝ)/n ≤ A) {P L : ℕ → ℝ} {C T : ℝ} (hcover : MixedScalarCover k m J A P L C T)
    (hmodel : ScalarRowModel k ((x : ℝ)/n) P L C T
      (correctedBandRowMass S k n x ⌊min s (bandJoin k)*n⌋₊ D))
    (hmixed : ScalarMixedRows k m J ((x : ℝ)/n)
      (correctedBandRowMass S k n x ⌊min s (bandJoin k)*n⌋₊ D)) :
    (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ) ≤ n*bandBase k s + n*(bandJoin k/D) + D + 1 := by
  let E := ⌊min s (bandJoin k)*n⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : E ≤ ⌊bandJoin k*n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have hsum := sum_bandRowMass_le_corrected (S := S) (k := k) (E := E) (D := D) hn hx
  have hB := hcover ((x : ℝ)/n) (correctedBandRowMass S k n x E D) (by positivity) hA
    (fun _ => le_max_left _ _) hmodel hmixed
  dsimp only at hsum
  rw [sum_bandRowMass_eq hn hx hxS hmin hE] at hsum
  have hcount : (semigroupPrefixCard S E : ℝ)/n ≤ bandBaseline k + bandJoin k/D + (D : ℝ)/n :=
    hsum.trans (by linarith)
  rw [div_le_iff₀ hn', add_mul, add_mul, div_mul_cancel₀ _ hn'.ne'] at hcount
  have hclip : (semigroupPrefixCard S ⌊min s (bandJoin k)*n⌋₊ : ℝ) ≤
      n*bandBaseline k + (n*(bandJoin k/D) + D) := by
    change (semigroupPrefixCard S E : ℝ) ≤ _
    linarith
  linarith [semigroupPrefixCard_le_of_join_clip S hclip]

/-- A cell closes at the baseline if each terminal alternative has two caps whose convex
combination bounds the score by `B` at both endpoints. -/
def ScalarCellBounds (top B l u coeff : ℝ) (M : ℕ) (cases : List (List ScalarCap)) : Prop :=
  ∀ caps ∈ cases, ∃ p ∈ caps, ∃ q ∈ caps, ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
    l * coeff + (p.mix q z).value l (top - M * l) ≤ B ∧
    u * coeff + (p.mix q z).value u (top - M * u) ≤ B

/-- An affine bound holding at both endpoints holds throughout the closed cell. -/
theorem ScalarCap.le_of_endpoints {c : ScalarCap} {l a u coeff top B : ℝ} {M : ℕ}
    (hla : l ≤ a) (hau : a ≤ u) (hl : l * coeff + c.value l (top - M * l) ≤ B)
    (hu : u * coeff + c.value u (top - M * u) ≤ B) :
    a * coeff + c.value a (top - M * a) ≤ B := by
  rcases le_or_gt 0 (coeff + c.rise - M * c.fall) with h | h
  · have hmono := mul_le_mul_of_nonneg_right hau h
    unfold ScalarCap.value at *
    nlinarith
  · have hmono := mul_le_mul_of_nonpos_right hla h.le
    unfold ScalarCap.value at *
    nlinarith

/-- A nonterminal row is bounded by its scalar density at the arity frozen at `l ≤ a`. -/
theorem mass_le_frozenDensity {k : ℕ} {l a cap strip : ℝ} {P L : ℕ → ℝ} {mass : ℕ → ℝ}
    (hl : 0 ≤ l) (ha : 0 < a) (hla : l ≤ a) (hP : Antitone P) (hL : Antitone L)
    (hm : ScalarRowModel k a P L cap strip mass) {i : ℕ} (hi : i + 1 < ⌊bandJoin k / a⌋₊) :
    mass i ≤ a * scalarDensity P L cap (scalarArity l (bandJoin k - i * l)) := by
  have hjoin : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
  have hiR : (i : ℝ) < ⌊bandJoin k / a⌋₊ := by exact_mod_cast (show i < _ by omega)
  have hpos : 0 < bandJoin k - i * a := by
    have h := (Nat.floor_le (div_nonneg hjoin ha.le)).trans_lt' hiR
    rw [lt_div_iff₀ ha] at h
    linarith
  have harity : scalarArity l (bandJoin k - i * l) ≤ scalarArity a (bandJoin k - i * a) :=
    scalarArity_mono hl hla hpos (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  have hd : scalarDensity P L cap (scalarArity a (bandJoin k - i * a)) ≤
      scalarDensity P L cap (scalarArity l (bandJoin k - i * l)) :=
    min_le_min_right _ (max_le_max (div_le_div_of_nonneg_right (hP harity) (by norm_num))
      (hL harity))
  exact (hm.1 i (by omega)).trans (mul_le_mul_of_nonneg_left hd ha.le)

/-- **Closed cell.** If the nonterminal rows are at most `a coeff` and the cell closes at `B`
for the terminal caps frozen at `l`, the rows sum to at most `B`. -/
theorem sum_scalarRows_le_of_bounds {k : ℕ} {l a u cap strip B coeff : ℝ} {P L : ℕ → ℝ}
    {mass : ℕ → ℝ} (hk : 2 ≤ k) (hl : 0 ≤ l) (ha : 0 < a) (hla : l ≤ a) (hau : a ≤ u)
    (hP : Antitone P) (hL : Antitone L) (hm : ScalarRowModel k a P L cap strip mass)
    (hM : 0 < ⌊bandJoin k / a⌋₊)
    (hbefore : ∑ i ∈ Finset.range (⌊bandJoin k / a⌋₊ - 1), mass i ≤ a * coeff)
    (hclose : let top := bandJoin k
      let M := ⌊top / a⌋₊
      let h := scalarArity l (top - ((M - 1 : ℕ) : ℝ) * l)
      ScalarCellBounds top B l u coeff M (scalarCellCaps P L cap strip h)) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ B := by
  let top := bandJoin k
  let M := ⌊top / a⌋₊
  let w := top - M * a
  let i := M - 1
  change 0 < M at hM
  have htop : 0 ≤ top := by unfold top bandJoin bandBaseline; positivity
  have hMx : (M : ℝ) * a ≤ top := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg htop ha.le))
  have hw : 0 ≤ w := sub_nonneg.mpr hMx
  have hiM : (i : ℝ) < M := by exact_mod_cast (show i < M by omega)
  have hheight : 0 < top - (i : ℝ) * a := by nlinarith [mul_lt_mul_of_pos_right hiM ha]
  have hfl : scalarArity l (top - (i : ℝ) * l) ≤ scalarArity a (top - (i : ℝ) * a) :=
    scalarArity_mono hl hla hheight (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  have hsmall : 0 < scalarArity l (top - (i : ℝ) * l) := by
    have hheight' : 0 < top - (i : ℝ) * l := by
      nlinarith [mul_lt_mul_of_pos_right hiM ha, Nat.cast_nonneg (α := ℝ) i]
    have ht1 : top - (i : ℝ) * l < 1 := by
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hklt : 1 / (k : ℝ) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
      have ht : top < 1 := (bandJoin_mem (by omega)).2.trans_lt hklt
      linarith [mul_nonneg (Nat.cast_nonneg i) hl]
    have hf0 : (1 : ℝ) < (1 + l) / (top - (i : ℝ) * l) := by
      rw [lt_div_iff₀ hheight']
      linarith
    have hceil : 1 < ⌈(1 + l) / (top - (i : ℝ) * l)⌉₊ := Nat.lt_ceil.mpr (by simpa using hf0)
    change 0 < ⌈(1 + l) / (top - (i : ℝ) * l)⌉₊ - 1
    omega
  have hrecip : 1 / (scalarArity a (top - (i : ℝ) * a) : ℝ) ≤
      1 / (scalarArity l (top - (i : ℝ) * l) : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hsmall) (by exact_mod_cast hfl)
  have hlast : mass i ≤ scalarLast P L cap strip a w (scalarArity l (top - (i : ℝ) * l)) := by
    refine (hm.2 hM).trans ?_
    unfold scalarLast
    exact min_le_min_right _ (min_le_min_left _ (max_le_max
      (min_le_min (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hP hfl) ha.le)
        (by norm_num)) (mul_le_mul_of_nonneg_left (hP hfl) hw))
      (max_le_max (mul_le_mul_of_nonneg_left (hL hfl) hw)
        (by
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hrecip ha.le))))
  obtain ⟨caps, hcaps, hcap⟩ := exists_scalarCellCaps hlast
  obtain ⟨p, hp, q, hq, z, hz, hz', hb₀, hb₁⟩ := hclose caps hcaps
  have hlast' := ScalarCap.le_mix hz hz' (hcap p hp) (hcap q hq)
  have hb := ScalarCap.le_of_endpoints hla hau hb₀ hb₁
  change ∑ j ∈ Finset.range M, mass j ≤ B
  rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
  change ∑ j ∈ Finset.range (M - 1), mass j + mass i ≤ B
  have hiw : ((M - 1 : ℕ) : ℝ) = i := rfl
  linarith

/-- Two terms of a sum bounded together and the rest termwise. -/
theorem sum_le_of_pair {M i₁ i₂ : ℕ} {f g : ℕ → ℝ} {W : ℝ} (h12 : i₁ < i₂) (h2 : i₂ < M)
    (hfg : ∀ i < M, f i ≤ g i) (hpair : f i₁ + f i₂ ≤ W) :
    ∑ i ∈ Finset.range M, f i ≤ ∑ i ∈ Finset.range M, g i - g i₁ - g i₂ + W := by
  have h₁ : i₁ ∈ Finset.range M := Finset.mem_range.mpr (h12.trans h2)
  have h₂ : i₂ ∈ (Finset.range M).erase i₁ :=
    Finset.mem_erase.mpr ⟨h12.ne', Finset.mem_range.mpr h2⟩
  have hf := Finset.add_sum_erase _ f h₁
  have hf' := Finset.add_sum_erase _ f h₂
  have hg := Finset.add_sum_erase _ g h₁
  have hg' := Finset.add_sum_erase _ g h₂
  have hrest : ∑ i ∈ ((Finset.range M).erase i₁).erase i₂, f i ≤
      ∑ i ∈ ((Finset.range M).erase i₁).erase i₂, g i :=
    Finset.sum_le_sum fun i hi => hfg i (Finset.mem_range.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))
  linarith

end Erdos361
