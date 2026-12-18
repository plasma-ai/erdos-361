module

public import Erdos361.UpperBound.Outer.Rows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row25PairExceptions.Cover
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Quotients of the row-25 top cap

The fourfold
top word through the cutoff has an actual stabilizer quotient of order `e`, in which the fourfold
of the labels `D` omits the target, and the fourfold is the full preimage of its image, so a fifth
slot `z` keeps `n - z` out of it (`fourfold_quotient`); Kneser and reflection give
`4|D| ≤ e + 1` (`fourfold_rank`). In `ZMod e`, the mixed word `4D + B` has a quotient of order
`d ∣ e` where `B` keeps at most two labels (`low_quotient`), and two nested supports `U ⊆ V`
with `U + V ⊆ D` obey the paired cap `6/19` (`pair_cap`). The pair cap reflects the doubled
half-word; its only exceptions are the orders 8 and 9 with ranks one and two, where the two
fibers over `{0, j}` fill up in `D` and reach the target. -/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row25

/-- The iterated sumset of a family is its finite sum. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- Reducing the residues modulo `x` to a divisor `e` gives the residues modulo `e`. -/
theorem image_cast_rowResidues {S : AddSubmonoid ℕ} {x e : ℕ} (hex : e ∣ x) (E : ℕ) :
    (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod e) = rowResidues S e E := by
  classical
  unfold rowResidues
  rw [Finset.image_image]
  exact Finset.image_congr fun z _ => ZMod.cast_natCast hex z

/-- Four constant slots sum to the double of the double. -/
private theorem sum_four {G : Type} [AddCommMonoid G] (C : G) :
    ∑ _ : Fin 4, C = (C + C) + (C + C) := by
  rw [Fin.sum_univ_four, ← add_assoc]

/-- Four constant slots of a sumset are the double of the double. -/
private theorem sumFinset_four {G : Type} [AddCommMonoid G] [DecidableEq G] (C : Finset G) :
    sumFinset (fun _ : Fin 4 => C) = (C + C) + (C + C) := by
  rw [sumFinset_eq_sum, sum_four]

/-- **The fourfold top quotient**. Four full slots through `E` within the budget
`n + x` have an actual stabilizer quotient of order `e ∣ x`. There the fourfold of the labels
through `E` is aperiodic and omits the target, each label holds at most `x / e` residues modulo
`x`, and a member `z` with `4E + z + 1 ≤ n + x` keeps `n - z` out of the fourfold, since the
fourfold modulo `x` is the full preimage of its image. -/
theorem fourfold_quotient {S : AddSubmonoid ℕ} {n x E : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hn : n ∉ S) (hbudget : 4 * E + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧
      Aperiodic ((rowResidues S e E + rowResidues S e E) +
        (rowResidues S e E + rowResidues S e E)) ∧
      (n : ZMod e) ∉ (rowResidues S e E + rowResidues S e E) +
        (rowResidues S e E + rowResidues S e E) ∧
      (rowResidues S x E).card * e ≤ (rowResidues S e E).card * x ∧
      ∀ z ∈ S, 4 * E + z + 1 ≤ n + x → (n : ZMod e) - z ∉
        (rowResidues S e E + rowResidues S e E) + (rowResidues S e E + rowResidues S e E) := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let A := rowResidues S x E
  obtain ⟨e, hex, he, hpre, haper, -, -, hcard⟩ := Shared.kneserZModQuotient x 4 (fun _ => A)
    (by norm_num) (fun _ => ⟨0, zero_mem_rowResidues S x E⟩)
  have hD : A.image (ZMod.cast : ZMod x → ZMod e) = rowResidues S e E :=
    image_cast_rowResidues hex E
  simp only [hD, sumFinset_four] at hpre haper
  have hmiss := Shared.wordOmission S n x 4 (fun _ => E) hn hxS hx (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega)
  simp only [sumFinset_four] at hmiss
  refine ⟨e, he, hex, haper, fun h => hmiss ((hpre _).mpr ?_), by simpa [hD] using hcard 0, ?_⟩
  · rwa [ZMod.cast_natCast hex]
  intro z hz hzb hmem
  have hword : sumFinset (fun i : Fin (4 + 1) => rowResidues S x
      (Fin.append (fun _ : Fin 4 => E) (fun _ : Fin 1 => z) i)) =
      ((A + A) + (A + A)) + rowResidues S x z := by
    rw [sumFinset_eq_sum, Fin.sum_univ_add, Fin.sum_univ_one]
    simp only [Fin.append_left, Fin.append_right, sum_four]
    rfl
  have hmiss₅ := Shared.wordOmission S n x _ (Fin.append (fun _ : Fin 4 => E) (fun _ : Fin 1 => z))
    hn hxS hx (by
      rw [Fin.sum_univ_add, Fin.sum_univ_one]
      simp only [Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      omega)
  rw [hword] at hmiss₅
  have hsub : ((n : ZMod x) - z) ∈ (A + A) + (A + A) := (hpre _).mpr (by
    rwa [ZMod.cast_sub hex, ZMod.cast_natCast hex, ZMod.cast_natCast hex])
  exact hmiss₅ (Finset.mem_add.mpr ⟨_, hsub, z, natCast_mem_rowResidues hz le_rfl,
    sub_add_cancel _ _⟩)

/-- **The fourfold rank**. An aperiodic fourfold of `D ∋ 0` omitting an even
target has `4|D| ≤ e + 1`: Kneser bounds the double from below, and the double misses its
reflection in the target. -/
theorem fourfold_rank {e n : ℕ} [NeZero e] {D : Finset (ZMod e)} (hD0 : (0 : ZMod e) ∈ D)
    (hn : Even n) (haper : Aperiodic ((D + D) + (D + D)))
    (hmiss : (n : ZMod e) ∉ (D + D) + (D + D)) : 4 * D.card ≤ e + 1 := by
  classical
  have hK := Shared.sum_card_le_of_aperiodic (by norm_num : 1 ≤ 2) (fun _ => D)
    (fun _ => ⟨0, hD0⟩) (by
      simpa only [sumFinset_eq_sum, Fin.sum_univ_two] using Shared.Aperiodic.of_add haper)
  simp only [sumFinset_eq_sum, Fin.sum_univ_two] at hK
  obtain ⟨hodd, heven⟩ := Shared.halfWordZMod e n (D + D) hmiss
  rcases Nat.even_or_odd e with h | h
  · have h' := heven h hn
    omega
  · have h' := hodd h
    omega

/-- Five slots: four copies of `D` and one of `B`. -/
private def lowWord {G : Type} (D B : Finset G) : Fin (4 + 1) → Finset G :=
  Fin.append (fun _ : Fin 4 => D) (fun _ : Fin 1 => B)

/-- The sumset of the low word is `4D + B`. -/
private theorem sumFinset_lowWord {G : Type} [AddCommMonoid G] [DecidableEq G]
    (D B : Finset G) : sumFinset (lowWord D B) = ((D + D) + (D + D)) + B := by
  rw [sumFinset_eq_sum, lowWord, Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [Fin.append_left, Fin.append_right, sum_four]

/-- **The low bound**. In `ZMod e`, let `4D + B` omit `b`, with `0 ∈ B ⊆ D`
and `4|D| > e`. The actual stabilizer quotient of `4D + B` has order `d ∣ e`, in which the
fourfold of the image of `D` is aperiodic and omits the image of `b`. Kneser gives
`4|D'| + |B'| ≤ d + 3`, and `4|D'| > d`, so `B` meets at most two fibers: `|B| d ≤ 2e`. -/
theorem low_quotient {e : ℕ} [NeZero e] {D B : Finset (ZMod e)} {b : ZMod e}
    (hD0 : (0 : ZMod e) ∈ D) (hB0 : (0 : ZMod e) ∈ B) (hmiss : b ∉ ((D + D) + (D + D)) + B)
    (hD : e < 4 * D.card) :
    ∃ d : ℕ, 0 < d ∧ d ∣ e ∧
      Aperiodic ((D.image (ZMod.cast : ZMod e → ZMod d) + D.image ZMod.cast) +
        (D.image ZMod.cast + D.image ZMod.cast)) ∧
      (b.cast : ZMod d) ∉ (D.image (ZMod.cast : ZMod e → ZMod d) + D.image ZMod.cast) +
        (D.image ZMod.cast + D.image ZMod.cast) ∧
      B.card * d ≤ 2 * e := by
  classical
  obtain ⟨d, hde, hd, hpre, haper, -, hrank, hcard⟩ := Shared.kneserZModQuotient e _
    (lowWord D B) (by norm_num) (fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact ⟨0, by simpa [lowWord] using hD0⟩
      · exact ⟨0, by simpa [lowWord] using hB0⟩)
  have himage : (fun i => (lowWord D B i).image (ZMod.cast : ZMod e → ZMod d)) =
      lowWord (D.image ZMod.cast) (B.image ZMod.cast) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [lowWord]
  have hbW : b ∉ sumFinset (lowWord D B) := by rwa [sumFinset_lowWord]
  have hrank' := hrank b hbW
  rw [himage] at haper hpre
  simp only [sumFinset_lowWord] at haper hpre
  rw [Fin.sum_univ_add, Fin.sum_univ_one] at hrank'
  simp only [lowWord, Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hrank'
  have hcD := hcard (Fin.castAdd 1 0)
  have hcB := hcard (Fin.natAdd 4 0)
  simp only [lowWord, Fin.append_left, Fin.append_right] at hcD hcB
  have hD' : d < 4 * (D.image (ZMod.cast : ZMod e → ZMod d)).card := by
    have h₁ : e * d < 4 * D.card * d := Nat.mul_lt_mul_of_pos_right hD hd
    have h₂ : 4 * D.card * d ≤ e * (4 * (D.image (ZMod.cast : ZMod e → ZMod d)).card) := by
      calc 4 * D.card * d = 4 * (D.card * d) := Nat.mul_assoc _ _ _
        _ ≤ 4 * ((D.image (ZMod.cast : ZMod e → ZMod d)).card * e) := Nat.mul_le_mul_left 4 hcD
        _ = e * (4 * (D.image (ZMod.cast : ZMod e → ZMod d)).card) := by ring
    exact Nat.lt_of_mul_lt_mul_left (h₁.trans_le h₂)
  have hB' : (B.image (ZMod.cast : ZMod e → ZMod d)).card ≤ 2 := by omega
  refine ⟨d, hd, hde, Shared.Aperiodic.of_add haper, fun h => ?_, ?_⟩
  · refine hmiss ((hpre b).mpr (Finset.mem_add.mpr ⟨_, h, 0, ?_, add_zero _⟩))
    exact Finset.mem_image.mpr ⟨0, hB0, ZMod.cast_zero⟩
  · exact hcB.trans (Nat.mul_le_mul_right e hB')

/-- A fiber of the reduction `ZMod e → ZMod d` has at most `e / d` members. -/
theorem card_fiber_mul_le {e d : ℕ} [NeZero e] [NeZero d] (hde : d ∣ e) (X : Finset (ZMod e))
    (c : ZMod d) (hX : ∀ y ∈ X, (y.cast : ZMod d) = c) : X.card * d ≤ e := by
  classical
  have h := Shared.card_mul_card_le_card_image_mul (ZMod.castHom hde (ZMod d)).toAddMonoidHom
    (ZMod.castHom_surjective hde) X
  have himage : (X.image (ZMod.castHom hde (ZMod d)).toAddMonoidHom).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp q hq => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    change (y.cast : ZMod d) = z.cast
    rw [hX y hy, hX z hz]
  rw [ZMod.card, ZMod.card] at h
  nlinarith

/-- **Full fibers reach the target.** If every class over `F` lies in `D`, a residue whose image is
a sum of three images of `D` and one point of `F` lies in the fourfold of `D`. -/
theorem mem_four_of_full {e d : ℕ} [NeZero e] (hde : d ∣ e) {D : Finset (ZMod e)}
    {F : Finset (ZMod d)} (hF : ∀ y : ZMod e, (y.cast : ZMod d) ∈ F → y ∈ D) {z : ZMod e}
    (hz : (z.cast : ZMod d) ∈ (D.image ZMod.cast + D.image ZMod.cast) +
      (D.image ZMod.cast + F)) : z ∈ (D + D) + (D + D) := by
  classical
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.mem_add.mp hz
  obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Finset.mem_add.mp hp
  obtain ⟨p₃, hp₃, f, hf, rfl⟩ := Finset.mem_add.mp hq
  obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hp₁
  obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hp₂
  obtain ⟨y₃, hy₃, rfl⟩ := Finset.mem_image.mp hp₃
  have hw : z - y₁ - y₂ - y₃ ∈ D := hF _ (by
    rw [ZMod.cast_sub hde, ZMod.cast_sub hde, ZMod.cast_sub hde, ← hpq]
    convert hf using 1
    ring)
  refine Finset.mem_add.mpr ⟨y₁ + y₂, Finset.add_mem_add hy₁ hy₂, y₃ + (z - y₁ - y₂ - y₃),
    Finset.add_mem_add hy₃ hw, by ring⟩

/-- **The exceptional pair.** At an order `d ≥ 7` with ranks `{0}` and `{0, j}`, a pair above the
cap `6/19` fills the two fibers over `0` and `j`: their total vacancy is below one fiber, so for
each point `y` of these fibers, `U` and `y - V` meet. -/
theorem full_of_pair {e d : ℕ} [NeZero e] [NeZero d] (hde : d ∣ e) (hd : 7 ≤ d)
    {U V D : Finset (ZMod e)} {j : ZMod d} (hU : ∀ u ∈ U, (u.cast : ZMod d) = 0)
    (hV : ∀ v ∈ V, (v.cast : ZMod d) = 0 ∨ (v.cast : ZMod d) = j) (hsub : U + V ⊆ D)
    (hcap : 6 * e < 19 * (U.card + V.card)) (y : ZMod e)
    (hy : (y.cast : ZMod d) = 0 ∨ (y.cast : ZMod d) = j) : y ∈ D := by
  classical
  let W := V.filter (fun v => (v.cast : ZMod d) = y.cast)
  let O := V.filter (fun v => ¬ (v.cast : ZMod d) = y.cast)
  have hVO : W.card + O.card = V.card := Finset.card_filter_add_card_filter_not _
  have hO : O.card * d ≤ e := by
    refine card_fiber_mul_le hde O (if (y.cast : ZMod d) = 0 then j else 0) fun v hv => ?_
    obtain ⟨hvV, hvc⟩ := Finset.mem_filter.mp hv
    split_ifs with hc
    · rcases hV v hvV with h | h
      · exact absurd (h.trans hc.symm) hvc
      · exact h
    · rcases hV v hvV with h | h
      · exact h
      · exact absurd (h.trans (hy.resolve_left hc).symm) hvc
  have hU' : U.card * d ≤ e := card_fiber_mul_le hde U 0 hU
  -- The two parts fit in the fiber over zero.
  let F := (Finset.univ : Finset (ZMod e)).filter (fun z => (z.cast : ZMod d) = 0)
  have hF : F.card * d ≤ e := card_fiber_mul_le hde F 0 fun z hz => (Finset.mem_filter.mp hz).2
  let Y := W.image (fun w => y - w)
  have hY : Y.card = W.card := Finset.card_image_of_injective _ sub_right_injective
  have hUF : U ⊆ F := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU u hu⟩
  have hYF : Y ⊆ F := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hwy : (w.cast : ZMod d) = y.cast := (Finset.mem_filter.mp hw).2
    rw [ZMod.cast_sub hde, hwy, sub_self]
  have hbig : e < (U.card + W.card) * d := by
    have h₁ : 6 * e * d < 19 * (U.card + V.card) * d := Nat.mul_lt_mul_of_pos_right hcap (by omega)
    have h₂ : 7 * e ≤ e * d := by nlinarith
    rw [← hVO] at h₁
    nlinarith
  obtain ⟨u, huU, huY⟩ : ∃ u ∈ U, u ∈ Y := by
    by_contra! hdisj
    have hcard := Finset.card_le_card (Finset.union_subset hUF hYF)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hdisj), hY] at hcard
    nlinarith
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp huY
  have hwV := (Finset.mem_filter.mp hw).1
  exact hsub (Finset.mem_add.mpr ⟨y - w, huU, w, hwV, sub_add_cancel y w⟩)

/-- Two slots of `U` and two of `V`. -/
private def pairWord {G : Type} (U V : Finset G) : Fin (2 + 2) → Finset G :=
  Fin.append (fun _ : Fin 2 => U) (fun _ : Fin 2 => V)

/-- The sumset of the pair word is `(U + U) + (V + V)`. -/
private theorem sumFinset_pairWord {G : Type} [AddCommMonoid G] [DecidableEq G]
    (U V : Finset G) : sumFinset (pairWord U V) = (U + U) + (V + V) := by
  rw [sumFinset_eq_sum, pairWord, Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.append_left, Fin.append_right]

/-- The doubled pair word. -/
private theorem sumFinset_pairWord_append {G : Type} [AddCommMonoid G] [DecidableEq G]
    (U V : Finset G) : sumFinset (Fin.append (pairWord U V) (pairWord U V)) =
      ((U + U) + (V + V)) + ((U + U) + (V + V)) := by
  rw [sumFinset_eq_sum, Fin.sum_univ_add, ← sumFinset_eq_sum, ← sumFinset_eq_sum]
  simp only [Fin.append_left, Fin.append_right]
  rw [sumFinset_pairWord]

/-- The two exceptional order checks of the pair cap (`pairException_eight` and
`pairException_nine`). At order 8 the target `4` is reached by four slots from `{0, j}`; at
order 9 the targets `3` and `6` are reached by three slots from `{0, j, v}` and one from
`{0, j}`. -/
theorem pairException_eight : ∀ j : ZMod 8, j ≠ 0 →
    (4 : ZMod 8) ∈ (({0, j} : Finset (ZMod 8)) + {0, j}) + ({0, j} + {0, j}) :=
  Certificates.Row25PairExceptions.eight_hits

/-- See `pairException_eight`. -/
theorem pairException_nine : ∀ j v : ZMod 9, j ≠ 0 → v ≠ 0 → v ≠ j →
    (3 : ZMod 9) ∈ (({0, j, v} : Finset (ZMod 9)) + {0, j, v}) + ({0, j, v} + {0, j}) ∧
    (6 : ZMod 9) ∈ (({0, j, v} : Finset (ZMod 9)) + {0, j, v}) + ({0, j, v} + {0, j}) :=
  Certificates.Row25PairExceptions.nine_hits

/-- A member of every slot of the pair word. -/
private theorem zero_mem_pairWord {G : Type} [Zero G] {U V : Finset G} (hU : (0 : G) ∈ U)
    (hV : (0 : G) ∈ V) (i : Fin (2 + 2)) : (0 : G) ∈ pairWord U V i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [pairWord, Fin.append_left]
    exact hU
  · rw [pairWord, Fin.append_right]
    exact hV

/-- A member of every slot of the doubled pair word. -/
private theorem zero_mem_append_pairWord {G : Type} [Zero G] {U V : Finset G}
    (hU : (0 : G) ∈ U) (hV : (0 : G) ∈ V) (i : Fin (2 + 2 + (2 + 2))) :
    (0 : G) ∈ Fin.append (pairWord U V) (pairWord U V) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact zero_mem_pairWord hU hV j
  · rw [Fin.append_right]
    exact zero_mem_pairWord hU hV j

/-- **Pair ranks.** On multiples of `4620`, a half-word pair of ranks `u ≤ v` at an order `d` not
dividing the target, with `2u + 2v ≤ x + 3` and `2x + 1 ≤ d`, obeys `19(u + v) ≤ 6d` except at
`d = 8, 9` with ranks one and two. -/
private theorem pair_rank_cases {d n u v x : ℕ} (hn : 4620 ∣ n) (hnd : ¬ d ∣ n) (hu : 1 ≤ u)
    (huv : u ≤ v) (hK : 2 * u + 2 * v ≤ x + 3) (hhalf : 2 * x + 1 ≤ d) :
    19 * (u + v) ≤ 6 * d ∨ ((d = 8 ∨ d = 9) ∧ u = 1 ∧ v = 2) := by
  by_cases hbig : 19 * (u + v) ≤ 6 * d
  · exact Or.inl hbig
  right
  have hd19 : d < 19 := by omega
  interval_cases d <;> omega

/-- **The pair cap**. In `ZMod e` on multiples of `4620`, let `U ⊆ V`
contain zero with `U + V ⊆ D`, where the fourfold of `D` omits the target and `4|D| > e`. Then
`19 (|U| + |V|) ≤ 6e`. In the stabilizer quotient of `4U + 4V`, of order `d`, the half-word
`2U' + 2V'` is aperiodic and misses its reflection, so `4k + 1 ≤ d + 6` for `k = |U'| + |V'|`,
and `19k ≤ 6d` except at `d = 8, 9` with `k = 3`. -/
theorem pair_cap {e n : ℕ} [NeZero e] {U V D : Finset (ZMod e)} (hn : 4620 ∣ n)
    (hU0 : (0 : ZMod e) ∈ U) (hUV : U ⊆ V) (hsub : U + V ⊆ D)
    (hmiss : (n : ZMod e) ∉ (D + D) + (D + D)) (hD : e < 4 * D.card) :
    19 * (U.card + V.card) ≤ 6 * e := by
  classical
  by_contra! hcap
  obtain ⟨d, hde, hd, hpre, haper, -, -, hcard⟩ := Shared.kneserZModQuotient e _
    (Fin.append (pairWord U V) (pairWord U V)) (by norm_num)
    (fun i => ⟨0, zero_mem_append_pairWord hU0 (hUV hU0) i⟩)
  let _ : NeZero d := ⟨hd.ne'⟩
  let U' := U.image (ZMod.cast : ZMod e → ZMod d)
  let V' := V.image (ZMod.cast : ZMod e → ZMod d)
  set X' := (U' + U') + (V' + V') with hX'
  have himage : (fun i => (Fin.append (pairWord U V) (pairWord U V) i).image
      (ZMod.cast : ZMod e → ZMod d)) =
      Fin.append (pairWord U' V') (pairWord U' V') := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right] <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp only [pairWord, Fin.append_left, Fin.append_right] <;> rfl
  rw [himage, sumFinset_pairWord_append, sumFinset_pairWord_append] at hpre
  rw [himage, sumFinset_pairWord_append] at haper
  -- The word lies in the fourfold of `D`, so it omits the target.
  have hXD : ((U + U) + (V + V)) + ((U + U) + (V + V)) ⊆ (D + D) + (D + D) := by
    have h : ((U + U) + (V + V)) + ((U + U) + (V + V)) =
        ((U + V) + (U + V)) + ((U + V) + (U + V)) := by abel
    rw [h]
    exact Finset.add_subset_add (Finset.add_subset_add hsub hsub) (Finset.add_subset_add hsub hsub)
  have hmiss' : (n : ZMod d) ∉ X' + X' := by
    intro h
    apply hmiss (hXD ((hpre _).mpr _))
    rwa [ZMod.cast_natCast hde n]
  have hU'0 : (0 : ZMod d) ∈ U' := Finset.mem_image.mpr ⟨0, hU0, ZMod.cast_zero⟩
  have hUV' : U' ⊆ V' := Finset.image_subset_image hUV
  -- Kneser on the aperiodic half-word, and the reflection in the target.
  have hXaper : Aperiodic X' := Shared.Aperiodic.of_add haper
  have hK := Shared.sum_card_le_of_aperiodic (by norm_num : 1 ≤ 2 + 2) (pairWord U' V')
    (fun i => ⟨0, zero_mem_pairWord hU'0 (hUV' hU'0) i⟩) (by rwa [sumFinset_pairWord])
  rw [sumFinset_pairWord, ← hX'] at hK
  unfold pairWord at hK
  rw [Fin.sum_univ_add] at hK
  simp only [Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hK
  have hev : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4620).trans hn)
  have hhalf : 2 * X'.card + 1 ≤ d := by
    obtain ⟨hodd, heven⟩ := Shared.halfWordZMod d n X' hmiss'
    rcases Nat.even_or_odd d with h | h
    · linarith [heven h hev]
    · exact hodd h
  have hnd : ¬ d ∣ n := by
    intro h
    apply hmiss'
    rw [(ZMod.natCast_eq_zero_iff n d).mpr h]
    have h0 : (0 : ZMod d) ∈ X' := Finset.mem_add.mpr ⟨0, Finset.mem_add.mpr ⟨0, hU'0, 0, hU'0,
      add_zero _⟩, 0, Finset.mem_add.mpr ⟨0, hUV' hU'0, 0, hUV' hU'0, add_zero _⟩, add_zero _⟩
    exact Finset.mem_add.mpr ⟨0, h0, 0, h0, add_zero _⟩
  have hcU := hcard (Fin.castAdd 4 (Fin.castAdd 2 0))
  have hcV := hcard (Fin.castAdd 4 (Fin.natAdd 2 0))
  simp only [pairWord, Fin.append_left, Fin.append_right] at hcU hcV
  have hU'pos : 1 ≤ U'.card := Finset.card_pos.mpr ⟨0, hU'0⟩
  have hU'V' : U'.card ≤ V'.card := Finset.card_le_card hUV'
  -- Outside the orders 8 and 9, the normalized cap holds.
  have hcases := pair_rank_cases hn hnd hU'pos hU'V' (by omega) hhalf
  rcases hcases with hk | ⟨hd89, hU1, hV2⟩
  · have hsum : (U.card + V.card) * d ≤ (U'.card + V'.card) * e := by
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add hcU hcV
    have h₁ : d * (19 * (U.card + V.card)) ≤ d * (6 * e) := by
      calc d * (19 * (U.card + V.card)) = 19 * ((U.card + V.card) * d) := by ring
        _ ≤ 19 * ((U'.card + V'.card) * e) := Nat.mul_le_mul_left 19 hsum
        _ = 19 * (U'.card + V'.card) * e := by ring
        _ ≤ 6 * d * e := Nat.mul_le_mul_right e hk
        _ = d * (6 * e) := by ring
    exact absurd (Nat.le_of_mul_le_mul_left h₁ hd) (not_le.mpr hcap)
  -- Ranks `{0}` and `{0, j}`.
  have hU'eq : U' = {0} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hU1
    rw [hu] at hU'0 ⊢
    rw [Finset.mem_singleton.mp hU'0]
  obtain ⟨j, hjV, hj0⟩ := Finset.exists_mem_ne (by omega : 1 < V'.card) (0 : ZMod d)
  have hV'eq : V' = {0, j} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset (hUV' hU'0)
      (Finset.singleton_subset_iff.mpr hjV)) ?_
    rw [Finset.card_pair hj0.symm, hV2]
  have hUfib (u : ZMod e) (hu : u ∈ U) : (u.cast : ZMod d) = 0 := by
    have h : (u.cast : ZMod d) ∈ U' := Finset.mem_image_of_mem _ hu
    rwa [hU'eq, Finset.mem_singleton] at h
  have hVfib (v : ZMod e) (hv : v ∈ V) : (v.cast : ZMod d) = 0 ∨ (v.cast : ZMod d) = j := by
    have h : (v.cast : ZMod d) ∈ V' := Finset.mem_image_of_mem _ hv
    rwa [hV'eq, Finset.mem_insert, Finset.mem_singleton] at h
  have hfull (y : ZMod e) (hy : (y.cast : ZMod d) ∈ ({0, j} : Finset (ZMod d))) : y ∈ D := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    exact full_of_pair hde (by omega) hUfib hVfib hsub hcap y hy
  -- The images of `D` contain `0` and `j`.
  have hcast_surj : Function.Surjective (ZMod.cast : ZMod e → ZMod d) := ZMod.castHom_surjective hde
  have hD'0j : ({0, j} : Finset (ZMod d)) ⊆ D.image (ZMod.cast : ZMod e → ZMod d) := by
    intro c hc
    obtain ⟨y, rfl⟩ := hcast_surj c
    exact Finset.mem_image_of_mem _ (hfull y hc)
  apply hmiss
  apply mem_four_of_full hde hfull
  rcases hd89 with rfl | rfl
  · -- Order 8: the target is `4`.
    have h4 : (n : ZMod 8) = 4 := by
      have h : n % 8 = 4 := by omega
      rw [← ZMod.natCast_mod n 8, h]
      rfl
    rw [show ((n : ZMod e).cast : ZMod 8) = (n : ZMod 8) from ZMod.cast_natCast hde n, h4]
    exact Finset.add_subset_add (Finset.add_subset_add hD'0j hD'0j)
      (Finset.add_subset_add hD'0j le_rfl) (pairException_eight j hj0)
  · -- Order 9: a third class of `D` and the targets `3` and `6`.
    obtain ⟨v, hvD, hv⟩ : ∃ v ∈ D, (v.cast : ZMod 9) ∉ ({0, j} : Finset (ZMod 9)) := by
      by_contra! hall
      have h₀ := card_fiber_mul_le hde (D.filter fun y => (y.cast : ZMod 9) = 0) 0
        fun y hy => (Finset.mem_filter.mp hy).2
      have h₁ := card_fiber_mul_le hde (D.filter fun y => ¬ (y.cast : ZMod 9) = 0) j fun y hy => by
        obtain ⟨hyD, hy0⟩ := Finset.mem_filter.mp hy
        have h := hall y hyD
        rw [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.resolve_left hy0
      have hsplit := Finset.card_filter_add_card_filter_not (s := D) fun y => (y.cast : ZMod 9) = 0
      omega
    have hvD' : (v.cast : ZMod 9) ∈ D.image (ZMod.cast : ZMod e → ZMod 9) :=
      Finset.mem_image_of_mem _ hvD
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have h36 : (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
      have h : n % 9 = 3 ∨ n % 9 = 6 := by omega
      rw [← ZMod.natCast_mod n 9]
      rcases h with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsub₃ : ({0, j, (v.cast : ZMod 9)} : Finset (ZMod 9)) ⊆
        D.image (ZMod.cast : ZMod e → ZMod 9) := by
      intro c hc
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact hD'0j (by simp)
      · exact hD'0j (by simp)
      · exact hvD'
    have hmono := Finset.add_subset_add (Finset.add_subset_add hsub₃ hsub₃)
      (Finset.add_subset_add hsub₃ (le_refl ({0, j} : Finset (ZMod 9))))
    rw [show ((n : ZMod e).cast : ZMod 9) = (n : ZMod 9) from ZMod.cast_natCast hde n]
    obtain ⟨h3, h6⟩ := pairException_nine j (v.cast : ZMod 9) hj0 hv.1 hv.2
    rcases h36 with h | h <;> rw [h]
    exacts [hmono h3, hmono h6]

end Erdos361.Row25
