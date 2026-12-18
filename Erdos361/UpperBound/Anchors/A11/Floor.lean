module

public import Erdos361.UpperBound.Anchors.A11.Widths
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Erdos361.UpperBound.General.Windows
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith

/-! # Anchor A11: the four-full-slot order floor

A bounded quotient of order `e ≤ 63` dividing a padding of scale at most `4a`, in which the
fourfold of the occupied labels omits the target and is aperiodic, carries at most `e B` of
prefix mass by `FourFullWidthBound`, after the target is normalized by a unit to a proper
divisor of `e`. The actual stabilizer quotient of an omitted word with four full prefix slots is
such a quotient, so under strict excess its order is eventually at least `64`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A11

section Transport

variable {G H : Type} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H]

/-- The width rows move along an additive isomorphism. -/
theorem FourFullWidths.map {s a : ℝ} {A : Finset G} {b : G} {w : G → ℝ} (σ : G ≃+ H)
    (hw : FourFullWidths s A b a w) : FourFullWidths s (A.image σ) (σ b) a (w ∘ σ.symm) := by
  refine ⟨fun r => hw.nonneg _, fun r hr => hw.offSupport _ fun h => hr ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨_, h, σ.apply_symm_apply r⟩
  · rintro _ hr
    obtain ⟨r, hr', rfl⟩ := Finset.mem_image.mp hr
    simpa using hw.site r hr'
  · rintro _ hx _ hy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
    simpa [← map_add] using hw.translation x hx' y hy'
  · rintro _ hx _ hy rest hrest hword
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
    have hrest' : ∀ r ∈ rest.map σ.symm, r ∈ A := by
      intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hrest r' hr')
      simpa using hz
    have hword' : x + y + (rest.map σ.symm).sum = b := by
      apply σ.injective
      rw [map_add, map_add, ← hword, map_list_sum, List.map_map]
      simp
    simpa [List.map_map] using hw.disjunction x hx' y hy' _ hrest' hword'

/-- The image of an aperiodic set under an additive isomorphism is aperiodic. -/
theorem aperiodic_image {X : Finset G} (σ : G ≃+ H) (h : Aperiodic X) :
    Aperiodic (X.image σ) := by
  intro g hg
  have hsymm : σ.symm g +ᵥ X = X := by
    apply Finset.image_injective σ.injective
    rw [Finset.image_vadd_distrib, σ.apply_symm_apply, hg]
  simpa using congrArg σ (h _ hsymm)

end Transport

/-- **Target normalization.** Multiplying by a unit takes the target `n mod e` to a proper
divisor `b` of `e` divisible by `gcd e d`, when `d ∣ n`. The labels, the omission, the
aperiodicity, the width rows and the total width move with it. -/
theorem exists_normalized_target {e d n : ℕ} [NeZero e] {s a : ℝ} {A : Finset (ZMod e)}
    {w : ZMod e → ℝ} (hd : d ∣ n) (h0 : (0 : ZMod e) ∈ A)
    (hmiss : (n : ZMod e) ∉ (A + A) + (A + A)) (haper : Aperiodic ((A + A) + (A + A)))
    (hw : FourFullWidths s A (n : ZMod e) a w) :
    ∃ (b : ℕ) (A' : Finset (ZMod e)) (w' : ZMod e → ℝ), 0 < b ∧ b < e ∧ b ∣ e ∧
      Nat.gcd e d ∣ b ∧ (0 : ZMod e) ∈ A' ∧ (b : ZMod e) ∉ (A' + A') + (A' + A') ∧
      Aperiodic ((A' + A') + (A' + A')) ∧ FourFullWidths s A' (b : ZMod e) a w' ∧
      ∑ z ∈ A', w' z = ∑ z ∈ A, w z := by
  obtain ⟨b, hbe, u, hu, hnu⟩ := ZMod.eq_unit_mul_divisor (n : ZMod e)
  let v : ZMod e := ↑hu.unit⁻¹
  have hvu : v * u = 1 := by simp [v]
  have huv : u * v = 1 := by simp [v]
  let σ : ZMod e ≃+ ZMod e :=
    { toFun := fun z => v * z
      invFun := fun z => u * z
      left_inv := fun z => by simp only [← mul_assoc, huv, one_mul]
      right_inv := fun z => by simp only [← mul_assoc, hvu, one_mul]
      map_add' := mul_add v }
  have hσb : σ (n : ZMod e) = b := by
    change v * (n : ZMod e) = b
    rw [hnu, ← mul_assoc, hvu, one_mul]
  have himage (X Y : Finset (ZMod e)) : (X + Y).image σ = X.image σ + Y.image σ :=
    Finset.image_add σ
  have hfour : ((A + A) + (A + A)).image σ =
      (A.image σ + A.image σ) + (A.image σ + A.image σ) := by
    simp only [himage]
  have h4 : (0 : ZMod e) ∈ (A + A) + (A + A) := by
    simpa using Finset.add_mem_add (Finset.add_mem_add h0 h0) (Finset.add_mem_add h0 h0)
  have hb0 : (b : ZMod e) ≠ 0 := by
    intro hb
    rw [hb, mul_zero] at hnu
    exact hmiss (hnu ▸ h4)
  have hbpos : 0 < b := Nat.pos_of_ne_zero fun h => hb0 (by simp [h])
  have hblt : b < e := by
    rcases (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne e)) hbe).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [h, ZMod.natCast_self]) hb0
  have hgcd : Nat.gcd e d ∣ b := by
    have hcast : (b : ZMod e) = ((v.val * n : ℕ) : ZMod e) := by
      rw [← hσb, Nat.cast_mul, ZMod.natCast_zmod_val]
      rfl
    have hmod := (ZMod.natCast_eq_natCast_iff' b (v.val * n) e).mp hcast
    rw [Nat.mod_eq_of_lt hblt] at hmod
    rw [hmod]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left e d)).mpr
      (Dvd.dvd.mul_left ((Nat.gcd_dvd_right e d).trans hd) _)
  refine ⟨b, A.image σ, w ∘ σ.symm, hbpos, hblt, hbe, hgcd, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨0, h0, map_zero σ⟩
  · rw [← hfour, ← hσb]
    exact fun h => hmiss ((Function.Injective.mem_finset_image σ.injective).mp h)
  · rw [← hfour]
    exact aperiodic_image σ haper
  · simpa [hσb] using hw.map σ
  · rw [Finset.sum_image fun x _ y _ hxy => σ.injective hxy]
    simp

/-- **A11, fixed-order floor.** Fix an order `e ≤ 63` dividing a padding member of scale at most
`4a`, and frozen occupied labels `A` through `s n` and target `b`. If the fourfold of `A` omits
`b` and is aperiodic, the finite bound `FourFullWidthBound` caps the prefix mass at `B`. -/
theorem fourFull_order_floor {d : ℕ} {s a₀ B : ℝ} (hbound : FourFullWidthBound d s a₀ B)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a y : ℝ} {e : ℕ} [NeZero e]
    {Y : ℕ → ℕ} {A : Finset (ZMod e)} {b : ZMod e} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, d ∣ n) (ha₀ : a₀ ≤ a) (has : a ≤ s) (he : e ≤ 63)
    (hY : IsActualPeriod U S Y y) (hy : y ≤ 4 * a) (heY : ∀ᶠ n in U, e ∣ Y n)
    (hA : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ rowResidues (S n) e ⌊s * n⌋₊ = A)
    (haper : Aperiodic ((A + A) + (A + A))) (hmiss : b ∉ (A + A) + (A + A)) : P s ≤ B := by
  obtain ⟨w, hsum, hw⟩ := fixedOrder_widths hP has hY hy heY hA
  obtain ⟨n, hdn, hbn, hAn⟩ := (hd.and hA).exists
  have h0 : (0 : ZMod e) ∈ A := hAn ▸ zero_mem_rowResidues (S n) e _
  rw [← hbn] at hmiss hw
  obtain ⟨b', A', w', hb, hbe, hbdvd, hgcd, h0', hmiss', haper', hw', hsum'⟩ :=
    exists_normalized_target hdn h0 hmiss haper hw
  have hbnd := hbound he hb hbe hbdvd hgcd h0' hmiss' haper' ha₀ hw'
  rw [hsum', hsum] at hbnd
  have he' : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
  exact le_of_mul_le_mul_left hbnd he'

/-- **A11 at row 0**, in the form `Row0.OrderFloor` of the central range: with the minimum as
padding, a fixed order `e ≤ 63` whose fourfold of prefix labels omits the target and is
aperiodic caps the prefix mass at `1/30`. -/
theorem orderFloor_row0 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {e : ℕ} [NeZero e] {A : Finset (ZMod e)} {b : ZMod e}
    (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 60060 ∣ n) (ha : 1 / 250 ≤ a)
    (has : a ≤ 7 / 30) (he : e ≤ 63)
    (hA : ∀ᶠ n in U, e ∣ leastPositive (S n) ∧ (n : ZMod e) = b ∧
      rowResidues (S n) e ⌊(7 / 30 : ℝ) * n⌋₊ = A)
    (haper : Aperiodic ((A + A) + (A + A))) (hmiss : b ∉ (A + A) + (A + A)) :
    P (7 / 30) ≤ 1 / 30 :=
  fourFull_order_floor fourFullWidthBound_row0 hP hd ha has he
    (leastPositive_actualPeriod hP (by linarith)) (by linarith) (hA.mono fun _ h => h.1)
    (hA.mono fun _ h => h.2) haper hmiss

/-- The iterated sumset of a family is its finite sum. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- Reducing the residues modulo `x` to a divisor `e` gives the residues modulo `e`. -/
private theorem image_cast_rowResidues {S : AddSubmonoid ℕ} {x e : ℕ} (hex : e ∣ x) (E : ℕ) :
    (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod e) = rowResidues S e E := by
  classical
  unfold rowResidues
  rw [Finset.image_image]
  exact Finset.image_congr fun z _ => ZMod.cast_natCast hex z

/-- **The actual stabilizer quotient.** An omitted word with four full slots through `E` and
further slots `T i`, within the budget `n + x` for a positive member `x`, has a stabilizer
quotient of order `e ∣ x` in which the fourfold of the labels through `E` omits the target and
is aperiodic. -/
theorem fourFull_quotient {S : AddSubmonoid ℕ} {n x E h : ℕ} (T : Fin h → ℕ) (hxS : x ∈ S)
    (hx : 0 < x) (hn : n ∉ S) (hbudget : 4 * E + ∑ i, T i + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧
      (n : ZMod e) ∉ (rowResidues S e E + rowResidues S e E) +
        (rowResidues S e E + rowResidues S e E) ∧
      Aperiodic ((rowResidues S e E + rowResidues S e E) +
        (rowResidues S e E + rowResidues S e E)) := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let T' : Fin (4 + h) → ℕ := Fin.append (fun _ : Fin 4 => E) T
  let R := fun i => rowResidues S x (T' i)
  have hT : ∑ i, T' i = 4 * E + ∑ i, T i := by
    simp [T', Fin.sum_univ_add]
  have hmiss := Shared.wordOmission S n x _ T' hn hxS hx (by rw [hT]; exact hbudget)
  obtain ⟨e, hex, he, hpre, haper, -⟩ :=
    Shared.kneserZModQuotient x _ R (by omega) (fun i => ⟨0, zero_mem_rowResidues S x (T' i)⟩)
  let C := rowResidues S e E
  let Q := ∑ i : Fin h, rowResidues S e (T i)
  have hword : sumFinset (fun i => (R i).image (ZMod.cast : ZMod x → ZMod e)) =
      ((C + C) + (C + C)) + Q := by
    rw [sumFinset_eq_sum, Fin.sum_univ_add]
    simp [R, T', C, Q, Fin.append_left, Fin.append_right, image_cast_rowResidues hex,
]
    abel
  have hQ : (0 : ZMod e) ∈ Q := by
    exact Finset.sum_induction _ (fun X : Finset (ZMod e) => (0 : ZMod e) ∈ X)
      (fun X Y hX hY => by simpa using Finset.add_mem_add hX hY) (by simp)
      fun i _ => zero_mem_rowResidues S e (T i)
  refine ⟨e, he, hex, fun h4 => ?_, ?_⟩
  · apply hmiss
    rw [hpre, ZMod.cast_natCast hex, hword]
    exact Finset.mem_add.mpr ⟨_, h4, 0, hQ, add_zero _⟩
  · rw [hword] at haper
    exact Shared.Aperiodic.of_add haper

/-- **A11, order floor along the ultrafilter.** Under strict excess at the cutoff, orders
`e n` dividing a padding of scale at most `4a`, in which the fourfold of the prefix labels
omits the target and is aperiodic, are eventually at least `64`. -/
theorem fourFull_order_floor_eventually {d : ℕ} {s a₀ B : ℝ}
    (hbound : FourFullWidthBound d s a₀ B) {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a y : ℝ} {Y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, d ∣ n) (ha₀ : a₀ ≤ a) (has : a ≤ s) (hY : IsActualPeriod U S Y y)
    (hy : y ≤ 4 * a) (hexcess : B < P s) {e : ℕ → ℕ}
    (he : ∀ᶠ n : ℕ in U, 0 < e n ∧ e n ∣ Y n ∧
      (n : ZMod (e n)) ∉ (rowResidues (S n) (e n) ⌊s * n⌋₊ + rowResidues (S n) (e n) ⌊s * n⌋₊) +
        (rowResidues (S n) (e n) ⌊s * n⌋₊ + rowResidues (S n) (e n) ⌊s * n⌋₊) ∧
      Aperiodic ((rowResidues (S n) (e n) ⌊s * n⌋₊ + rowResidues (S n) (e n) ⌊s * n⌋₊) +
        (rowResidues (S n) (e n) ⌊s * n⌋₊ + rowResidues (S n) (e n) ⌊s * n⌋₊))) :
    ∀ᶠ n in U, 64 ≤ e n := by
  by_contra hfloor
  have hsmall : ∀ᶠ n in U, e n ≤ 63 :=
    (Ultrafilter.eventually_not.mpr hfloor).mono fun n hn => by omega
  obtain ⟨c, hc63, hc⟩ := Shared.boundedEventuallyConst U e 63 hsmall
  have hgood : ∀ᶠ n : ℕ in U, 0 < c ∧ c ∣ Y n ∧
      (n : ZMod c) ∉ (rowResidues (S n) c ⌊s * n⌋₊ + rowResidues (S n) c ⌊s * n⌋₊) +
        (rowResidues (S n) c ⌊s * n⌋₊ + rowResidues (S n) c ⌊s * n⌋₊) ∧
      Aperiodic ((rowResidues (S n) c ⌊s * n⌋₊ + rowResidues (S n) c ⌊s * n⌋₊) +
        (rowResidues (S n) c ⌊s * n⌋₊ + rowResidues (S n) c ⌊s * n⌋₊)) := by
    filter_upwards [he, hc] with n hn hcn
    rw [hcn] at hn
    exact hn
  obtain ⟨n₀, hc0, -⟩ := hgood.exists
  let _ : NeZero c := ⟨hc0.ne'⟩
  obtain ⟨A, b, hA⟩ := exists_frozenLabels U S s c
  obtain ⟨n, ⟨-, -, hmiss, haper⟩, hbn, hAn⟩ := (hgood.and hA).exists
  rw [hbn, hAn] at hmiss
  rw [hAn] at haper
  have hle := fourFull_order_floor hbound hP hd ha₀ has hc63 hY hy (hgood.mono fun _ h => h.2.1)
    hA haper hmiss
  linarith

end Erdos361.A11
